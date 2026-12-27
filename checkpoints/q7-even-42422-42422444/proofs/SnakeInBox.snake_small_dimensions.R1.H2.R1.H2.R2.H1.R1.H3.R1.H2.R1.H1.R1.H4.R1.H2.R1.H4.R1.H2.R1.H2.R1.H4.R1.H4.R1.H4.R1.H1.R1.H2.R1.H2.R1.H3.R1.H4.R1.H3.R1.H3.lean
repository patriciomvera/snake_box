import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s36441 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473779) (lf 90117) (lf 90117)) (node (lf 125906229436579) (lf 1008923970718318620) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311429) (lf 1026920778652483638) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911015) (lf 7231817308207136849932) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 819754091852234763) (lf 1138699) (lf 1138699)) (node (lf 96218878664867) (lf 918826688061177896) (lf 96218878664867) (lf 96218878664867)) (node (lf 936861435992506508) (lf 1144046255204073544) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9372026984762097385646) (lf 7674701299961603538964) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14027071633) (lf 981902375571374166) (lf 14027071633) (lf 14027071633)) (node (lf 132503030849709) (lf 963864886311043116) (lf 132503030849709) (lf 132503030849709)) (node (lf 972894631594852500) (lf 8265123247394833252438) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3293449) (lf 7969741125347505913888) (lf 3293449) (lf 3293449))) (node (node (lf 120409073901723) (lf 94566053412892) (lf 120409073901723) (lf 120409073901723)) (node (lf 1414164371814629418) (lf 9371927873127721943092) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101255839) (lf 7305631303900850290696) (lf 15101255839) (lf 15101255839)) (node (lf 3375425) (lf 7305793455477668479024) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 1144037459110920220) (lf 56628540153895) (lf 56628540153895)) (node (lf 118211393151171) (lf 954865383637680186) (lf 118211393151171) (lf 118211393151171)) (node (lf 16108011748) (lf 7969732107153134878732) (lf 16108011748) (lf 16108011748))) (node (node (lf 112711552835717) (lf 1053941278180196404) (lf 112711552835717) (lf 112711552835717)) (node (lf 24741897609229) (lf 8412670153098246389800) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695947) (lf 8855419052257054507084) (lf 1695947) (lf 1695947)) (node (lf 1666396739890462770) (lf 7969714098252183502870) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7748434236364146507923) (lf 119856096542810) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 8264961099116549947444) (lf 12550840499) (lf 12550840499)) (node (lf 14430134471) (lf 8634085152666482901082) (lf 14430134471) (lf 14430134471)) (node (lf 3277079) (lf 7674737335355692335136) (lf 3277079) (lf 3277079))) (node (node (lf 4228128799) (lf 100060390408220) (lf 4228128799) (lf 4228128799)) (node (lf 1564735) (lf 1053941276905127988) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 6494019600652427411464) (lf 1843297) (lf 1843297)) (node (lf 3195211) (lf 8781541996272953114686) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483134469) (lf 123154631229468) (lf 2483134469) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 774711499716657192) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933703852041) (lf 112158239719496) (lf 48933703852041) (lf 48933703852041)) (node (lf 130857656139978) (lf 7231979437793722482700) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1302673) (lf 1053944576715079738) (lf 1302673) (lf 1302673)) (node (lf 792728653582860428) (lf 1053934679835361320) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132506252353743) (lf 8265105231896812109908) (lf 132506252353743) (lf 132506252353743)) (node (lf 7986798679) (lf 7305793441184017317910) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777044238822162438) (lf 126451891093515) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12148056213) (lf 98964100153396) (lf 12148056213) (lf 12148056213)) (node (lf 66526963769429) (lf 8855491120846208843872) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162407) (lf 7231979450987862016036) (lf 3162407) (lf 3162407))) (node (node (lf 10625756950164884652048) (lf 1035930175722176540) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1144019320927797406) (lf 8043699250522946633782) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15772459235) (lf 7969885227341442498568) (lf 15772459235) (lf 15772459235)) (lf 3539291))) (node (node (node (lf 188423) (lf 963862688562855976) (lf 188423) (lf 188423)) (node (lf 92919941079177) (lf 8855247895680004816936) (lf 92919941079177) (lf 92919941079177)) (node (lf 129207314800843) (lf 1144031961552699464) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203907735787) (lf 6051252713483388846100) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3288473613) (lf 1035940071326973963) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 837764096744439852) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 1008922872817385556) (lf 14295916739) (lf 14295916739)) (node (lf 17114783983) (lf 6493992588950267789338) (lf 17114783983) (lf 17114783983))) (node (node (lf 14563860617) (lf 954855485616750620) (lf 14563860617) (lf 14563860617)) (node (lf 1107989974220161174) (lf 8634031088580233429044) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 794715) (lf 1080992561483350122) (lf 794715) (lf 794715)) (node (lf 3178801) (lf 7674737338654227218470) (lf 3178801) (lf 3178801))) (node (node (lf 15235113123) (lf 1026932871938015260) (lf 15235113123) (lf 15235113123)) (node (lf 14161600707) (lf 8486466144289054965814) (lf 14161600707) (lf 14161600707)) (node (lf 15369789605) (lf 8781316788803793485836) (lf 15369789605) (lf 15369789605)) (lf 3441003)))) (node (node (node (node (lf 155659) (lf 3375481) (lf 155659) (lf 155659)) (node (lf 125906229469349) (lf 1008926169741606940) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026932878448541828) (lf 1053942376416755766) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143526599) (lf 6051252709085342334988) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 614411) (lf 954862086109429812) (lf 614411) (lf 614411)) (node (lf 102816082649251) (lf 1026913080728682536) (lf 102816082649251) (lf 102816082649251)) (node (lf 1695823) (lf 8265096220299510841420) (lf 1695823) (lf 1695823)) (node (lf 202317723713616) (lf 7674737328758622568468) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1543675923) (lf 1035945571368353878) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833297) (lf 1026915281094344748) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106488855) (lf 9371927891819419615318) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244301) (lf 7305703374689027883040) (lf 3244301) (lf 3244301))) (node (node (lf 981886983952621706) (lf 918833285130780700) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819325107) (lf 8855446060660679245876) (lf 12819325107) (lf 12819325107)) (node (lf 17114554583) (lf 6493992579054663139336) (lf 17114554583) (lf 17114554583)) (node (lf 3178821) (lf 7674737344151785357360) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335435) (lf 9060286475) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952419553286) (lf 1144039658134208540) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1035945575395639430) (lf 981886981401952314) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16108011688) (lf 6494019602851450667020) (lf 16108011688) (lf 16108011688))) (node (node (lf 918828891648401546) (lf 1144013270459334708) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1351104630041640972) (lf 8043744278822639026216) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1958095) (lf 8634085144969901506636) (lf 1958095) (lf 1958095)) (node (lf 1859795) (lf 8781415873493153955862) (lf 1859795) (lf 1859795))) (node (node (lf 12147925139) (lf 1035951066443415563) (lf 12147925139) (lf 12147925139)) (node (lf 12282388643) (lf 8855256909476329340980) (lf 12282388643) (lf 12282388643)) (node (lf 14430036119) (lf 1026940569861783642) (lf 14430036119) (lf 14430036119)) (node (lf 3195163) (lf 7969930276531855818784) (lf 3195163) (lf 3195163))) (node (node (lf 10805829787) (lf 981884780365135900) (lf 10805829787) (lf 10805829787)) (node (lf 69823216705591) (lf 837769591081353270) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401054597152) (lf 7674638242969750470664) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211601) (lf 7674737355146901635140) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9463472261) (lf 128652189450268) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 8412490009113151242280) (lf 1384489) (lf 1384489)) (node (lf 58829979623499) (lf 1026937269984591944) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071985919098699946) (lf 7969876222341210996748) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1433739) (lf 102263910498362) (lf 1433739) (lf 1433739)) (node (lf 4228259887) (lf 7822230229749414133804) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353681) (lf 8855401042256591503444) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114783959) (lf 7674737329858134196246) (lf 17114783959) (lf 17114783959))) (node (node (lf 12282159251) (lf 128650914381835) (lf 12282159251) (lf 12282159251)) (node (lf 4228309015) (lf 8265060178308352278580) (lf 4228309015) (lf 4228309015)) (node (lf 14564384981) (lf 9372026976508780085344) (lf 14564384981) (lf 14564384981)) (node (lf 3309863) (lf 6494019617145101828134) (lf 3309863) (lf 3309863))) (node (node (lf 1335331) (lf 112155286896668) (lf 1335331) (lf 1335331)) (node (lf 4228259873) (lf 9371864823832450269238) (lf 4228259873) (lf 4228259873)) (node (lf 15504007363) (lf 5682263784414951669772) (lf 15504007363) (lf 15504007363)) (lf 3375461))) (node (node (node (lf 1237127) (lf 1080956277062172683) (lf 1237127) (lf 1237127)) (node (lf 11342766217) (lf 819747495990444072) (lf 11342766217) (lf 11342766217)) (node (lf 8634058124478226456714) (lf 1053965465221333064) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 140203907735759) (lf 7231844334202947633172) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5435957257) (lf 981901276328181844) (lf 5435957257) (lf 5435957257)) (node (lf 16040452263) (lf 1008900880974020652) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 1026937271326900308) (lf 14430134419) (lf 14430134419)) (node (lf 140204243271870) (lf 7305676349792728727578) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 87970997764232) (lf 1026913080728420380) (lf 87970997764232) (lf 87970997764232)) (node (lf 450613) (lf 8043744285419708792884) (lf 450613) (lf 450613)) (node (lf 794709) (lf 5682227753418909384712) (lf 794709) (lf 794709)) (node (lf 3391797) (lf 7674638261661448142890) (lf 3391797) (lf 3391797))) (node (node (lf 55528357437477) (lf 112158239719452) (lf 55528357437477) (lf 55528357437477)) (node (lf 8338874188302428700867) (lf 9371909859828724056118) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 6272568601973985820684) (lf 1892455) (lf 1892455)) (lf 3244399)))) (node (node (node (node (lf 548883) (lf 3473785) (lf 548883) (lf 548883)) (node (lf 125906229436549) (lf 1080983764853276700) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 102262635036730) (lf 1630279) (lf 1630279)) (node (lf 135805726941351) (lf 7010483400919983849484) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1663115) (lf 981883683873701940) (lf 1663115) (lf 1663115)) (node (lf 6862972516324592599178) (lf 7822338313941447966760) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302214727) (lf 8855392030659290234956) (lf 5302214727) (lf 5302214727)) (node (lf 16175194289) (lf 7010456384819777716246) (lf 16175194289) (lf 16175194289))) (node (node (lf 10403094675) (lf 117657073287254) (lf 10403094675) (lf 10403094675)) (node (lf 8855234388183685070992) (lf 1080958476622889004) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12618104419557713690646) (lf 1026938370838528086) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3244303) (lf 7305766425083811184672) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236557) (lf 1008905279020367900) (lf 18143888236557) (lf 18143888236557)) (node (lf 12550758555) (lf 8634103146174271488052) (lf 12550758555) (lf 12550758555)) (node (lf 17114521807) (lf 6494001586253917896712) (lf 17114521807) (lf 17114521807)) (node (lf 3227975) (lf 8781587024572645507120) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597603) (lf 100064618266652) (lf 1597603) (lf 1597603)) (node (lf 127004935774371) (lf 1144040757645852700) (lf 127004935774371) (lf 127004935774371)) (node (lf 48933166964805) (lf 9371972912422530613306) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630363545429098570) (lf 7969759128750899150860) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 647185) (lf 981884783653765174) (lf 647185) (lf 647185)) (node (lf 97318390292621) (lf 8265123222106065813544) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843418185) (lf 1026932873280389196) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023543) (lf 7674638250666331865110) (lf 2023543) (lf 2023543))) (node (node (lf 14295408773) (lf 1035953265466703883) (lf 14295408773) (lf 14295408773)) (node (lf 6863008549520194945170) (lf 918833285130944564) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1777753) (lf 1053962167626055770) (lf 1777753) (lf 1777753)) (node (lf 3391773) (lf 7305658340891777351716) (lf 3391773) (lf 3391773))) (node (node (lf 10671579287) (lf 1053942375476805660) (lf 10671579287) (lf 10671579287)) (node (lf 140200551866551) (lf 954863182198407222) (lf 140200551866551) (lf 140200551866551)) (node (lf 123709622460577) (lf 7305766411889671651336) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375445) (lf 7969930296323065118788) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000375941) (lf 8053293067) (lf 10000375941) (lf 10000375941)) (node (lf 3288670247) (lf 7527082322370501181480) (lf 3288670247) (lf 3288670247)) (node (lf 99740291233317385788735498) (lf 1144030862041055304) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574823) (lf 6493929535256949604372) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695879) (lf 126450682888203) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 810742498980167724) (lf 7449468971) (lf 7449468971)) (node (lf 1080987069898670224) (lf 8412697198885266473044) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577650871) (lf 6051252716781923729434) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429905047) (lf 139647037456504) (lf 14429905047) (lf 14429905047)) (node (lf 105015642841239) (lf 8855355988668131672116) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 1053967665184194660) (lf 1794139) (lf 1794139)) (node (lf 3244331) (lf 7969786164642314584102) (lf 3244331) (lf 3244331))) (node (node (lf 11208532131) (lf 123151745351708) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 8412670160794827784246) (lf 4765294659) (lf 4765294659)) (node (lf 8634112179769926238370) (lf 6272559594774731063308) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3506533))) (node (node (node (lf 9740061023700435124228) (lf 810742500255236140) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11879653513) (lf 8043600163634562908200) (lf 11879653513) (lf 11879653513)) (node (lf 44535388921869) (lf 1053968763756265544) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411994799) (lf 6494019607249497178132) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 9731940489) (lf 1035944469373550603) (lf 9731940489) (lf 9731940489)) (node (lf 3288719405) (lf 7896161321232462676012) (lf 3288719405) (lf 3288719405)) (node (lf 5704933397) (lf 1035944470581657684) (lf 5704933397) (lf 5704933397)) (node (lf 3318163) (lf 7231979445490303877146) (lf 3318163) (lf 3318163))) (node (node (lf 118757994446984) (lf 810742494416699420) (lf 118757994446984) (lf 118757994446984)) (node (lf 8120623145) (lf 8634040095779488186420) (lf 8120623145) (lf 8120623145)) (node (lf 696349) (lf 6493884492663606050824) (lf 696349) (lf 696349)) (node (lf 3309881) (lf 7674737340853250474026) (lf 3309881) (lf 3309881))) (node (node (lf 88255274414894044227608610) (lf 1008922871206674460) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 55531042054213) (lf 8855419040162426601526) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208364209366475784230) (lf 7453160222693544607756) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3375473)))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 8412526037914533249156) (lf 1035951066443415580) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217785703672605851654) (lf 8043735281518988918842) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175128805) (lf 7969714092754625363980) (lf 16175128805) (lf 16175128805))) (node (node (lf 81000833945388945089052676) (lf 1026919680415924276) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633913991695749628042) (lf 918826691014000680) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027448519) (lf 963882478497087564) (lf 14027448519) (lf 14027448519)) (node (lf 974947) (lf 7010483406417541988374) (lf 974947) (lf 974947))) (node (node (lf 12013723795) (lf 1035947767908483083) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 7527091336166825705524) (lf 3691421747) (lf 3691421747)) (node (lf 16577667287) (lf 9372026971011221946454) (lf 16577667287) (lf 16577667287)) (node (lf 3227925) (lf 7305793446681575456800) (lf 3227925) (lf 3227925))) (node (node (lf 10477894764999764770828) (lf 1080962874132037660) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1532085) (lf 8634112153373526245428) (lf 1532085) (lf 1532085)) (node (lf 1144037465285902494) (lf 7453232278088559411208) (lf 1144037465285902494) (lf 1144037465285902494)) (node (lf 3424585) (lf 7969876249829001691198) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1409359877) (lf 116557561364508) (lf 1409359877) (lf 1409359877)) (node (lf 100617059360931) (lf 131949449314332) (lf 100617059360931) (lf 100617059360931)) (node (lf 48933166964745) (lf 1144016568390189114) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411962059) (lf 7305703363693911605260) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 647215) (lf 100064887242806) (lf 647215) (lf 647215)) (node (lf 11879686309) (lf 8634085125178692206632) (lf 11879686309) (lf 11879686309)) (node (lf 101553901283135817486237712) (lf 1080976068808933452) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147447) (lf 7305766419586253045782) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 125353654681700) (lf 1237015) (lf 1237015)) (node (lf 3557072917) (lf 1008905279020531764) (lf 3557072917) (lf 3557072917)) (node (lf 53332287348809) (lf 8634112177562782056544) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178789) (lf 7969759141945038684196) (lf 3178789) (lf 3178789))) (node (node (lf 1302679) (lf 954865381221548060) (lf 1302679) (lf 1302679)) (node (lf 860289795624386718) (lf 1026920777310076982) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7181475939) (lf 7305793433487435923464) (lf 7181475939) (lf 7181475939)) (node (lf 3424599) (lf 7969930297422576746566) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221666949) (lf 810740301231980584) (lf 13221666949) (lf 13221666949)) (node (lf 26940786647049) (lf 8264952085320225423400) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410282221763) (lf 1035945568885194824) (lf 120410282221763) (lf 120410282221763)) (node (lf 110621361578709332567638062) (lf 7010456383720266088468) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7600842271574581133446) (lf 9329115208) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 8264961094718503436332) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 8412724220483030745172) (lf 6107603027) (lf 6107603027)) (node (lf 210015244697710) (lf 7231844337501482516506) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 10134659209) (lf 810740295393411100) (lf 10134659209) (lf 10134659209)) (node (lf 135802505322647) (lf 8043735278220454035508) (lf 135802505322647) (lf 135802505322647)) (node (lf 14698569883) (lf 1144039658134372452) (lf 14698569883) (lf 14698569883)) (node (lf 3375405) (lf 7674701309857208188966) (lf 3375405) (lf 3375405))) (node (node (lf 11476983971) (lf 954875276826345500) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 954863184614424630) (lf 13624713411) (lf 13624713411)) (node (lf 195719848542244) (lf 7305577262904345001996) (lf 195719848542244) (lf 195719848542244)) (lf 3424615))) (node (node (node (lf 9740205152083120300038) (lf 1080958477897957420) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 58827831877675) (lf 7822257249148155150376) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082829) (lf 1080992560946430024) (lf 114912724082829) (lf 114912724082829)) (node (lf 9372026984762366017742) (lf 7305703368091958116372) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10805715081) (lf 116557293224020) (lf 10805715081) (lf 10805715081)) (node (lf 7583703085) (lf 8486457131592242069548) (lf 7583703085) (lf 7583703085)) (node (lf 117112149942421) (lf 9371999948313946046548) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178761) (lf 7674737332057157451802) (lf 3178761) (lf 3178761))) (node (node (lf 50031738740763) (lf 981879282806915100) (lf 50031738740763) (lf 50031738740763)) (node (lf 991273) (lf 8412697181293080428596) (lf 991273) (lf 991273)) (node (lf 17114603739) (lf 5903651732698609958920) (lf 17114603739) (lf 17114603739)) (node (lf 3473723) (lf 7231979457584931782704) (lf 3473723) (lf 3473723))) (node (node (lf 95119098552483) (lf 1080980466318344220) (lf 95119098552483) (lf 95119098552483)) (node (lf 125907840311491) (lf 8634085132875273601078) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007367) (lf 6051225687487578062860) (lf 15504007367) (lf 15504007367)) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3506547) (lf 155653) (lf 155653)) (node (lf 95119098552453) (lf 1026938369496236060) (lf 95119098552453) (lf 95119098552453)) (node (lf 125908377182341) (lf 9371972910223507357750) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577781959) (lf 7305604284502109274124) (lf 16577781959) (lf 16577781959))) (node (node (lf 106507) (lf 98965106786356) (lf 106507) (lf 106507)) (node (lf 129204361732267) (lf 954855485617012776) (lf 129204361732267) (lf 129204361732267)) (node (lf 114362968260748) (lf 139646433427528) (lf 114362968260748) (lf 114362968260748)) (node (lf 9372022478413690945710) (lf 7969849205141493235732) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14027202705) (lf 981902375839809622) (lf 14027202705) (lf 14027202705)) (node (lf 132503030849705) (lf 8265123224305089069100) (lf 132503030849705) (lf 132503030849705)) (node (lf 117112082825364) (lf 8486484176279750525014) (lf 117112082825364) (lf 117112082825364)) (node (lf 3326217) (lf 6494019613846566944800) (lf 3326217) (lf 3326217))) (node (node (lf 120409073868947) (lf 1144008871808172060) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414164371814629402) (lf 8412724202890844700724) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 17114603727) (lf 7674566185375712411656) (lf 17114603727) (lf 17114603727)) (node (lf 3473729) (lf 7674728336952530599984) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 1035953265466703900) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023044291) (lf 9371900854828492554298) (lf 127008023044291) (lf 127008023044291)) (node (lf 131956832239784) (lf 7305658327697637818380) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 774698310208405636) (lf 98965107179572) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941055082509) (lf 8634031081983163662376) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 981896877006602316) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 6272631657866327261206) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 1144034161180262490) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 8412535051706494795828) (lf 12148170915) (lf 12148170915)) (node (lf 14430134423) (lf 8855446081551400173658) (lf 14430134423) (lf 14430134423)) (node (lf 3293463) (lf 7969885240535582031904) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 918834384642424860) (lf 2080595991) (lf 2080595991)) (node (lf 4228341815) (lf 9371999930721760002100) (lf 4228341815) (lf 4228341815)) (node (lf 6510288977) (lf 7231916385199915925512) (lf 6510288977) (lf 6510288977)) (node (lf 3244363) (lf 7969930293024530235454) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630618117) (lf 125353654517788) (lf 4630618117) (lf 4630618117)) (node (lf 8486322021408760414342) (lf 7527046293573482151976) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12101460473106039095364) (lf 963886874261880904) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 130857656139946) (lf 7969849200743446724620) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1433745) (lf 1080966174479351866) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 1080956277599633448) (lf 1433647) (lf 1433647)) (node (lf 132506252353741) (lf 8412679184486756958292) (lf 132506252353741) (lf 132506252353741)) (node (lf 7986798647) (lf 7453367393773962166294) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256777044239291965446) (lf 126453166309478) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 99517749035156) (lf 7822338320538517733428) (lf 99517749035156) (lf 99517749035156)) (node (lf 66526426865737) (lf 1053965466160939104) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211559) (lf 7969849213937586257956) (lf 3211559) (lf 3211559))) (node (node (lf 15100813471) (lf 1080966172666970140) (lf 15100813471) (lf 15100813471)) (node (lf 9371806279240076607646) (lf 8265060179407863906358) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15369789635) (lf 8781541966586139164680) (lf 15369789635) (lf 15369789635)) (lf 3318163))) (node (node (node (lf 319495) (lf 1026913083346157608) (lf 319495) (lf 319495)) (node (lf 11342766245) (lf 810740299956912168) (lf 11342766245) (lf 11342766245)) (node (lf 129207314768067) (lf 1008926169741606984) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192090831) (lf 6125039689778361270292) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5435957261) (lf 112158239719435) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 9371783753541599313964) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 9371954912317672259668) (lf 14295916691) (lf 14295916691)) (node (lf 140204310388927) (lf 7969732114849716273178) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10805747849) (lf 963862685005709340) (lf 10805747849) (lf 10805747849)) (node (lf 1107986125593821334) (lf 8855392017465150701620) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 745557) (lf 1144042956669255786) (lf 745557) (lf 745557)) (node (lf 3211569) (lf 7010555475006696325162) (lf 3211569) (lf 3211569))) (node (node (lf 8338730055520019054755) (lf 1035940071326973980) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235342531) (lf 8634040096878999814198) (lf 15235342531) (lf 15235342531)) (node (lf 125909316706469) (lf 5682272791614206427148) (lf 125909316706469) (lf 125909316706469)) (lf 3457387)))) (node (node (node (node (lf 286731) (lf 3408249) (lf 286731) (lf 286731)) (node (lf 125905424130181) (lf 1026940568519524380) (lf 125905424130181) (lf 125905424130181)) (node (lf 1026937276495052932) (lf 9371999931821271629878) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407143526567) (lf 6125039685380314759180) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1155211) (lf 954862086377865268) (lf 1155211) (lf 1155211)) (node (lf 129204361715875) (lf 1053934678895558696) (lf 129204361715875) (lf 129204361715875)) (node (lf 5436465227) (lf 8412670172889455689804) (lf 5436465227) (lf 5436465227)) (node (lf 202317723713584) (lf 8781541973183208931348) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1812111379) (lf 1053959969877868630) (lf 1812111379) (lf 1812111379)) (node (lf 132503030800529) (lf 9371972904725949218860) (lf 132503030800529) (lf 132503030800529)) (node (lf 12618104419557713788998) (lf 8412724221582542372950) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3293453) (lf 7969786161343779700768) (lf 3293453) (lf 3293453))) (node (node (lf 981886983751221386) (lf 954862082686615580) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12819325099) (lf 1008905280631341108) (lf 12819325099) (lf 12819325099)) (node (lf 14698602655) (lf 7305649318299359805448) (lf 14698602655) (lf 14698602655)) (node (lf 3227973) (lf 7969885249331675054128) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597579) (lf 126452897726475) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 1053968763756265500) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575865442438) (lf 8412724206189379584058) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16107995304) (lf 7010528436916257636364) (lf 16107995304) (lf 16107995304))) (node (node (lf 918828891447050372) (lf 100064886849590) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1351106279510409228) (lf 8634040089182418419752) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1712209) (lf 8855446073854818779212) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 7010555464011580047382) (lf 1859763) (lf 1859763))) (node (node (lf 14295408787) (lf 123154362990688) (lf 14295408787) (lf 14295408787)) (node (lf 12282388627) (lf 819754096281436212) (lf 12282388627) (lf 12282388627)) (node (lf 16577650839) (lf 8634112174264247173210) (lf 16577650839) (lf 16577650839)) (node (lf 3244315) (lf 8781587015776552484896) (lf 3244315) (lf 3244315))) (node (node (lf 10805829783) (lf 1008906378532012060) (lf 10805829783) (lf 10805829783)) (node (lf 96114251522628260181950494) (lf 7822257256844736544822) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101272273) (lf 7969786148149640167432) (lf 15101272273) (lf 15101272273)) (node (lf 3244369) (lf 7969885260326791331908) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000343173) (lf 131950724382748) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663461) (lf 774711502937882664) (lf 26940786663461) (lf 26940786663461)) (node (lf 99739700883462732043010058) (lf 1053958868151468104) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 7674737324360576057356) (lf 1957999) (lf 1957999))) (node (node (lf 1695883) (lf 1144016569262653498) (lf 1695883) (lf 1695883)) (node (lf 7449485359) (lf 8043591158634331406380) (lf 7449485359) (lf 7449485359)) (node (lf 1080987069898670284) (lf 963886876543598676) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 17114783927) (lf 8781541974282720559126) (lf 17114783927) (lf 17114783927))) (node (node (lf 14429642899) (lf 128652189565034) (lf 14429642899) (lf 14429642899)) (node (lf 3691307031) (lf 8412634130898297126964) (lf 3691307031) (lf 3691307031)) (node (lf 15101272279) (lf 1144037459111116896) (lf 15101272279) (lf 15101272279)) (node (lf 3326247) (lf 7010555472807673069606) (lf 3326247) (lf 3326247))) (node (node (lf 2617548835) (lf 116553870278684) (lf 2617548835) (lf 2617548835)) (node (lf 401441) (lf 7896161326730020814902) (lf 401441) (lf 401441)) (node (lf 15504007331) (lf 5903624713299868942348) (lf 15504007331) (lf 15504007331)) (lf 3391845))) (node (node (node (lf 1368199) (lf 92368037412904) (lf 1368199) (lf 1368199)) (node (lf 97318121808009) (lf 7527091329569755938856) (lf 97318121808009) (lf 97318121808009)) (node (lf 8634058124478159274122) (lf 123153356161096) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203907735727) (lf 7305631310497920057364) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3288604689) (lf 1008922873824018516) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 94566053642284) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 9371972926716181774420) (lf 14698569923) (lf 14698569923)) (node (lf 3187075) (lf 7453250302382673575962) (lf 3187075) (lf 3187075))) (node (node (lf 972865490509791368) (lf 1053934678895296540) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 3691421737) (lf 8265105214304626065460) (lf 3691421737) (lf 3691421737)) (node (lf 794701) (lf 5903588682303826657288) (lf 794701) (lf 794701)) (node (lf 3424565) (lf 7969786166841337839658) (lf 3424565) (lf 3424565))) (node (node (lf 55528894308389) (lf 1144026463994478620) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 8265123229802647207990) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 6493929530858903093260) (lf 61029808136231) (lf 61029808136231)) (lf 3285391)))) (node (node (node (node (lf 548899) (lf 3506553) (lf 548899) (lf 548899)) (node (lf 6641602578041397330052) (lf 119854821228572) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56630151028807) (lf 1144016568389795898) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143297191) (lf 7231844329804901122060) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155085) (lf 981883684142137396) (lf 1155085) (lf 1155085)) (node (lf 8633859947400709554314) (lf 7896125290236420390952) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731147) (lf 954875279242330188) (lf 7449731147) (lf 7449731147)) (node (lf 132507191877809) (lf 7674539171474529533974) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013707411) (lf 1144031962425442390) (lf 12013707411) (lf 12013707411)) (node (lf 1080961229026328720) (lf 1144008871808794668) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564384979) (lf 1035945570093285462) (lf 14564384979) (lf 14564384979)) (node (lf 3260687) (lf 7674701306558673305632) (lf 3260687) (lf 3260687))) (node (node (lf 2214830107) (lf 1026919677798285340) (lf 2214830107) (lf 2214830107)) (node (lf 105015911276699) (lf 8855464075059188760628) (lf 105015911276699) (lf 105015911276699)) (node (lf 17114521759) (lf 7010510420318724866056) (lf 17114521759) (lf 17114521759)) (node (lf 3260743) (lf 8781623053369664536624) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7158066364012550996100) (lf 100064886702108) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059377319) (lf 1080992560946429980) (lf 100617059377319) (lf 100617059377319)) (node (lf 40136939708425) (lf 1035930176930496570) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630363545429098538) (lf 8781415867995595816972) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 253963) (lf 1008906381418037302) (lf 253963) (lf 253963)) (node (lf 11611234469) (lf 981877085797302312) (lf 11611234469) (lf 11611234469)) (node (lf 62128917192777) (lf 9371972922318135263308) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523817079) (lf 7969786155846221561878) (lf 8523817079) (lf 8523817079))) (node (node (lf 14295670933) (lf 1080989264223535204) (lf 14295670933) (lf 14295670933)) (node (lf 1482805) (lf 954862082686779444) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 1080983765390327898) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178785) (lf 7969741127546529169444) (lf 3178785) (lf 3178785))) (node (node (lf 12819095707) (lf 1080963973643681820) (lf 12819095707) (lf 12819095707)) (node (lf 140200551866543) (lf 963870381587365942) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709555343520) (lf 7674701293364533772296) (lf 123709555343520) (lf 123709555343520)) (node (lf 3391829) (lf 8781587035567761784900) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074117765) (lf 9329115164) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663433) (lf 7822230227550390878248) (lf 26940786663433) (lf 26940786663433)) (node (lf 113813212455107) (lf 981902372551442504) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826438324327) (lf 6051225691885624573972) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433759) (lf 128652189450312) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 9371756731943835041836) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069898653840) (lf 8855419056655101018196) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1144050110474928310) (lf 6125039693076896153626) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 118209782145171) (lf 139646433427467) (lf 118209782145171) (lf 118209782145171)) (node (lf 100617327796375) (lf 918833288083767348) (lf 100617327796375) (lf 100617327796375)) (node (lf 6107521051) (lf 9371999957110039068772) (lf 6107521051) (lf 6107521051)) (node (lf 3260715) (lf 8781442903887011250214) (lf 3260715) (lf 3260715))) (node (node (lf 11476967587) (lf 125351037042716) (lf 11476967587) (lf 11476967587)) (node (lf 5033730115) (lf 8486457137089800208438) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 6493920523659648335884) (lf 1876069) (lf 1876069)) (lf 3539301))) (node (node (node (lf 9740205138888510980100) (lf 94567328710700) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 792726454291169416) (lf 8412535045109425029160) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 42336231399437) (lf 1080990361923141704) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773485263) (lf 7305676346494193844244) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10805715085) (lf 1035944471856726100) (lf 10805715085) (lf 10805715085)) (node (lf 7583703087) (lf 8043735273822407524396) (lf 7583703087) (lf 7583703087)) (node (lf 5704818709) (lf 9371981933915436531796) (lf 5704818709) (lf 5704818709)) (node (lf 3350935) (lf 7969849208440028119066) (lf 3350935) (lf 3350935))) (node (node (lf 118757994430600) (lf 819749693805658140) (lf 118757994430600) (lf 118757994430600)) (node (lf 434217) (lf 963869284357554228) (lf 434217) (lf 434217)) (node (lf 630813) (lf 5682263782215928414216) (lf 630813) (lf 630813)) (node (lf 3359035) (lf 8781541985277836836906) (lf 3359035) (lf 3359035))) (node (node (lf 88255274378863047984037892) (lf 1026937269984591900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042086981) (lf 981884782378696758) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208400238163494748198) (lf 7674521151578461880332) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3408241)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 1053965465221333020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 8265096210403906191418) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15504023721) (lf 8781370831999322030092) (lf 15504023721) (lf 15504023721))) (node (node (lf 81000834017446539126980612) (lf 1035926877187244043) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 7896161319033439420456) (lf 1417261) (lf 1417261)) (node (lf 1712335) (lf 8412697194487219961932) (lf 1712335) (lf 1712335)) (node (lf 974899) (lf 7231844335302459260950) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 1035947770391609434) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 7822239241346715402292) (lf 3959857203) (lf 3959857203)) (node (lf 14564384919) (lf 1144031961552978006) (lf 14564384919) (lf 14564384919)) (node (lf 3162391) (lf 7674728328156437577760) (lf 3162391) (lf 3162391))) (node (node (lf 1302559) (lf 98964099989532) (lf 1302559) (lf 1302559)) (node (lf 1532077) (lf 8855473082258443518004) (lf 1532077) (lf 1532077)) (node (lf 1144037465285836958) (lf 7674593206973476683784) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3457353) (lf 8781532989073698357310) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483101701) (lf 117657073008668) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298467) (lf 1144046255204073500) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852101) (lf 954875276826345544) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411962027) (lf 7674638245168773726220) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 81605370723245044590002182) (lf 1144014370239397942) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 1008898683561574440) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901350691461298454544) (lf 9372026965513663807564) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523800679) (lf 7674701301061115166742) (lf 8523800679) (lf 8523800679))) (node (node (lf 47830836371475) (lf 1053968763756265483) (lf 47830836371475) (lf 47830836371475)) (node (lf 1387137825643986964) (lf 1026919677798449204) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526963769431) (lf 8855473106447699329120) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195173) (lf 7010555471708161441828) (lf 3195173) (lf 3195173))) (node (node (lf 1564831) (lf 981886979388424220) (lf 1564831) (lf 1564831)) (node (lf 1144019321196298414) (lf 100063611781174) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 6778806307) (lf 7674728314962298044424) (lf 6778806307) (lf 6778806307)) (node (lf 3490135) (lf 8781587036667273412678) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221798021) (lf 819747494782369803) (lf 13221798021) (lf 13221798021)) (node (lf 2751766537) (lf 8412526037910170271784) (lf 2751766537) (lf 2751766537)) (node (lf 129206375243971) (lf 1053959967663112264) (lf 129206375243971) (lf 129206375243971)) (node (lf 110621361578709332299202606) (lf 7231817312605183361044) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1187857) (lf 954875280517398604) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 819749698234925100) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 8486511196778003169364) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884563640382) (lf 7305631313796454940698) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14563860629) (lf 819747494782369820) (lf 14563860629) (lf 14563860629)) (node (lf 135801968320663) (lf 8265096207105371308084) (lf 135801968320663) (lf 135801968320663)) (node (lf 14698504347) (lf 1053968764695822438) (lf 14698504347) (lf 14698504347)) (node (lf 3391789) (lf 8781505954281794551846) (lf 3391789) (lf 3391789))) (node (node (lf 12013854883) (lf 963882476215304220) (lf 12013854883) (lf 12013854883)) (node (lf 14161584323) (lf 9371900852629469298742) (lf 14161584323) (lf 14161584323)) (node (lf 1603336999258325028) (lf 7453151215494289850380) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457383))) (node (node (node (lf 11342520453) (lf 94566053412875) (lf 11342520453) (lf 11342520453)) (node (lf 90067113590792198824411146) (lf 7896044225443127574568) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 128650914381896) (lf 112713566560397) (lf 112713566560397)) (node (lf 9372026984762366017710) (lf 7674638249566820237332) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11879456905) (lf 116556286296075) (lf 11879456905) (lf 11879456905)) (node (lf 7583703081) (lf 8634031084182186917932) (lf 7583703081) (lf 7583703081)) (node (lf 119311307415701) (lf 1080980466855444564) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211529) (lf 7969930273233320935450) (lf 3211529) (lf 3211529))) (node (node (lf 85231410240267290920763402) (lf 1026915279751708700) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1405189058061565992) (lf 8634058110177997701172) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 15101288607) (lf 7969687068957837836296) (lf 15101288607) (lf 15101288607)) (node (lf 3522875) (lf 7305766433879904206896) (lf 3522875) (lf 3522875))) (node (node (lf 99517145063587) (lf 116556286296092) (lf 99517145063587) (lf 99517145063587)) (node (lf 125908377182403) (lf 8855446061760190873654) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007335) (lf 6125012663782550487052) (lf 15504007335) (lf 15504007335)) (lf 3539313))))) (node (node (node (node (node (lf 286725) (lf 3539315) (lf 286725) (lf 286725)) (node (lf 125905692598437) (lf 1080981565829988380) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026937276964839618) (lf 1035927977907241014) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16577781927) (lf 7453178237092054122508) (lf 16577781927) (lf 16577781927))) (node (node (lf 221195) (lf 98965375221812) (lf 221195) (lf 221195)) (node (lf 102815948431523) (lf 963862685005971496) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713499443340) (lf 7896161338824648720460) (lf 112713499443340) (lf 112713499443340)) (node (lf 1974385) (lf 8781505944386189901844) (lf 1974385) (lf 1974385))) (node (node (lf 7674638256168252833928) (lf 1008923973604081750) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318390276241) (lf 981879284820557868) (lf 97318390276241) (lf 97318390276241)) (node (lf 118761551593620) (lf 8855419057754612645974) (lf 118761551593620) (lf 118761551593620)) (node (lf 3178765) (lf 8781415878990712094752) (lf 3178765) (lf 3178765))) (node (node (lf 837756402512576650) (lf 819754091852234780) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1414164371814563866) (lf 8486511179185817124916) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 17114603679) (lf 6125057697579801018376) (lf 17114603679) (lf 17114603679)) (node (lf 3522881) (lf 7969876242132420296752) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 1080989262411497500) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 963883583311200390) (lf 963872582892437562) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131956832239784) (lf 7453232280287582666764) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 918813498284261508) (lf 98964099989515) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1351106279510458404) (lf 954855488033030184) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1695943) (lf 9371927886321861476428) (lf 1695943) (lf 1695943)) (node (lf 2023635) (lf 6493992586751244533782) (lf 2023635) (lf 2023635))) (node (node (lf 46732801122309) (lf 1144034161448697946) (lf 46732801122309) (lf 46732801122309)) (node (lf 12148170899) (lf 8486322028001467220020) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 1008926171352268890) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326231) (lf 8781541979780278698016) (lf 3326231) (lf 3326231))) (node (node (lf 4228112411) (lf 954863182198259740) (lf 4228112411) (lf 4228112411)) (node (lf 8523341883) (lf 1080962874669400116) (lf 8523341883) (lf 8523341883)) (node (lf 6510223393) (lf 7305703361494888349704) (lf 6510223393) (lf 6510223393)) (node (lf 3342667) (lf 8781587032269226901566) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483200005) (lf 126450682527755) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707362447494) (lf 7822194198753371848744) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 12101460469257547055112) (lf 981901273039798344) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 130857655943338) (lf 8781505939988143390732) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1695889) (lf 102263642062906) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 1144006672785539112) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556881) (lf 8486466160781729382484) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986667575) (lf 7674728322658879438870) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546408279781031942) (lf 1144040757645852683) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 7896125296833490157620) (lf 1499191) (lf 1499191)) (node (lf 66526963769417) (lf 9371999954911015813216) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227943) (lf 8781505953182282924068) (lf 3227943) (lf 3227943))) (node (node (lf 15100813457) (lf 102262634922012) (lf 15100813457) (lf 15100813457)) (node (lf 516145) (lf 8412634131997808754742) (lf 516145) (lf 516145)) (node (lf 15369789603) (lf 7969930263337716285448) (lf 15369789603) (lf 15369789603)) (lf 3514795))) (node (node (node (lf 581639) (lf 1035920282600914984) (lf 581639) (lf 581639)) (node (lf 97318121824393) (lf 9371756729744811786280) (lf 97318121824393) (lf 97318121824393)) (node (lf 8043708269824413548682) (lf 119854821228616) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507192090799) (lf 6272613642368306118676) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 2214731785) (lf 112159515148364) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 954857684640268332) (lf 16040452267) (lf 16040452267)) (node (lf 14698602707) (lf 8486529211176512684116) (lf 14698602707) (lf 14698602707)) (node (lf 17114783935) (lf 7969741122048971030554) (lf 17114783935) (lf 17114783935))) (node (node (lf 14563844233) (lf 981877083783626780) (lf 14563844233) (lf 14563844233)) (node (lf 1107989974220062870) (lf 954862085102796852) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 745549) (lf 1144046255204139120) (lf 745549) (lf 745549)) (node (lf 3309873) (lf 7231916403891613597738) (lf 3309873) (lf 3309873))) (node (node (lf 1351717) (lf 1053954470104891420) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 8855401025763917086774) (lf 14161633475) (lf 14161633475)) (node (lf 15369543845) (lf 5903633720499123699724) (lf 15369543845) (lf 15369543845)) (lf 3539307)))) (node (node (node (node (lf 548875) (lf 3424633) (lf 548875) (lf 548875)) (node (lf 125906229502117) (lf 1035947767908483100) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 1080963974181027894) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 127008828350631) (lf 6272613637970259607564) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1269899) (lf 963869285364187188) (lf 1269899) (lf 1269899)) (node (lf 129205167055019) (lf 92367030386728) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436465223) (lf 8486457149184428113996) (lf 5436465223) (lf 5436465223)) (node (lf 202317723467824) (lf 7674755343157132083220) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1812127763) (lf 117656804851798) (lf 1812127763) (lf 1812127763)) (node (lf 797232803100295312) (lf 1035922480349102124) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12618104419557713788950) (lf 8486511197877514797142) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3162383) (lf 8781442900588476366880) (lf 3162383) (lf 3162383))) (node (node (lf 8043618172539877081226) (lf 963869282075574300) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325083) (lf 9371954894725486215220) (lf 12819325083) (lf 12819325083)) (node (lf 17114554575) (lf 7969732104954111623176) (lf 17114554575) (lf 17114554575)) (node (lf 3162439) (lf 8781541988576371720240) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335443) (lf 92368305192988) (lf 1335443) (lf 1335443)) (node (lf 96218610196643) (lf 1080990361923141660) (lf 96218610196643) (lf 96218610196643)) (node (lf 8486466157489704943750) (lf 1008908579166224442) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 7305676342096147333132) (lf 1925227) (lf 1925227))) (node (node (lf 253969) (lf 954863185621057590) (lf 253969) (lf 253969)) (node (lf 97318390292645) (lf 963862687287787560) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843434569) (lf 1008918474770874444) (lf 62127843434569) (lf 62127843434569)) (node (lf 1728691) (lf 7231916392896497319958) (lf 1728691) (lf 1728691))) (node (node (lf 117110136283283) (lf 123153356161035) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824099) (lf 9371765743541136310324) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 1035947769116541018) (lf 135804116066455) (lf 135804116066455)) (node (lf 3277083) (lf 8781623044573571514400) (lf 3277083) (lf 3277083))) (node (node (lf 12819112095) (lf 1026920777309929500) (lf 12819112095) (lf 12819112095)) (node (lf 105015911309487) (lf 8633913996089433210934) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101272225) (lf 8781442887394336833544) (lf 15101272225) (lf 15101272225)) (node (lf 3293521) (lf 8781541999571487998020) (lf 3293521) (lf 3293521)))) (node (node (node (lf 11074084997) (lf 8053293063) (lf 11074084997) (lf 11074084997)) (node (lf 2751782949) (lf 6715425583125804515368) (lf 2751782949) (lf 2751782949)) (node (lf 99740291179273090748661770) (lf 1080980466318344264) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929895) (lf 8781541968785162420236) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1302663) (lf 112159514787912) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 8486313016404165951532) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322190992) (lf 9371909876321398472788) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16577781975) (lf 7674755344256643710998) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282224791) (lf 131949449314315) (lf 12282224791) (lf 12282224791)) (node (lf 34638307581975) (lf 8486421107193269551156) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272277) (lf 1035953266674679908) (lf 15101272277) (lf 15101272277)) (node (lf 3162411) (lf 7305703377987562766374) (lf 3162411) (lf 3162411))) (node (node (lf 2885984291) (lf 117653516124188) (lf 2885984291) (lf 2885984291)) (node (lf 175926021586976) (lf 8043735279319965663286) (lf 175926021586976) (lf 175926021586976)) (node (lf 15772442819) (lf 6051198665889813790732) (lf 15772442819) (lf 15772442819)) (lf 3424613))) (node (node (node (lf 1630343) (lf 92367030124555) (lf 1630343) (lf 1630343)) (node (lf 11879653541) (lf 7822239234749645635624) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 1144037459110920264) (lf 1679437) (lf 1679437)) (node (lf 140203773485287) (lf 7674566191972782178324) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 5436088337) (lf 1008922874092453972) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715651750) (lf 8043699245025388494892) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569875) (lf 8634112170965712289876) (lf 14698569875) (lf 14698569875)) (node (lf 3195139) (lf 7305703371390492999706) (lf 3195139) (lf 3195139))) (node (node (lf 118757994446996) (lf 92367030124572) (lf 118757994446996) (lf 118757994446996)) (node (lf 450601) (lf 8412679166894570913844) (lf 450601) (lf 450601)) (node (lf 794653) (lf 6051162634893771505672) (lf 794653) (lf 794653)) (node (lf 3473717) (lf 7231979454286396899370) (lf 3473717) (lf 3473717))) (node (node (lf 55528894341157) (lf 963886874261880860) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412161093) (lf 8412697182392592056374) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400242012121219142) (lf 7231799293808627335180) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3309935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113757855906) (lf 1144034160575987740) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 56630687899719) (lf 918836586618650682) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805189808295) (lf 7305631306099873546252) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 42334217805837) (lf 1008905281637974068) (lf 42334217805837) (lf 42334217805837)) (node (lf 8633913991695816810634) (lf 8265060171711282511912) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449731143) (lf 9371900864724097204300) (lf 7449731143) (lf 7449731143)) (node (lf 16174948529) (lf 7969687076654419230742) (lf 16174948529) (lf 16174948529))) (node (node (lf 14161191059) (lf 1008926172627337306) (lf 14161191059) (lf 14161191059)) (node (lf 1080961229026295952) (lf 6863008549512073887796) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 119311441748167) (lf 9371981935014948159574) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293455) (lf 7969849211738563002400) (lf 3293455) (lf 3293455))) (node (node (lf 15944730714125) (lf 1035926877187244060) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911211163) (lf 1026919679140855860) (lf 105015911211163) (lf 105015911211163)) (node (lf 1144037465285902542) (lf 7231871349203642138632) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 3293511) (lf 7305793463174249873470) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1089541) (lf 9328721948) (lf 1089541) (lf 1089541)) (node (lf 127005338443943) (lf 128650914381852) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933703852103) (lf 1053944575440011322) (lf 48933703852103) (lf 48933703852103)) (node (lf 1630363545428901930) (lf 7010555458514021908492) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 385055) (lf 1080963975456096310) (lf 385055) (lf 385055)) (node (lf 95119232770189) (lf 9371927866530652176424) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843385361) (lf 1035940072535146572) (lf 62127843385361) (lf 62127843385361)) (node (lf 8121147495) (lf 8781442895090918227990) (lf 8121147495) (lf 8121147495))) (node (node (lf 117110136283269) (lf 125353386246244) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557187621) (lf 963869282075738164) (lf 3557187621) (lf 3557187621)) (node (lf 48934106603593) (lf 1144034160576233562) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211553) (lf 6494019616045590200356) (lf 3211553) (lf 3211553))) (node (node (lf 1302683) (lf 100063611633692) (lf 1302683) (lf 1302683)) (node (lf 140200551833775) (lf 981884780365283382) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859683) (lf 7969849198544423469064) (lf 1859683) (lf 1859683)) (node (lf 3490133) (lf 7674755370644922777670) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221601413) (lf 139647305891868) (lf 13221601413) (lf 13221601413)) (node (lf 2751782921) (lf 7896017203845363302440) (lf 2751782921) (lf 2751782921)) (node (lf 120410416455883) (lf 1008923970718318664) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438324303) (lf 6125012668180596998164) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1695903) (lf 131948912115719) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 6863008545114027376684) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 981901275053113428) (lf 1728595) (lf 1728595)) (node (lf 206716307161176) (lf 6272613645666841002010) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7896026205551422750854) (lf 139647305891960) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642742935) (lf 9371864822732938641460) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558295504352788506) (lf 1080989262948466788) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309867) (lf 7231979452087373643814) (lf 3309867) (lf 3309867))) (node (node (lf 12013838499) (lf 131948912115740) (lf 12013838499) (lf 12013838499)) (node (lf 5033746499) (lf 8634031089679745056822) (lf 5033746499) (lf 5033746499)) (node (lf 55531981545509) (lf 7010429357724455305228) (lf 55531981545509) (lf 55531981545509)) (lf 3359079))) (node (node (node (lf 79791760605864921497911300) (lf 963864887586111532) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 819747499211669544) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 126451891093576) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773485231) (lf 8781415872393642328084) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11879456909) (lf 1080980468130512980) (lf 11879456909) (lf 11879456909)) (node (lf 3288703017) (lf 8265096202707324796972) (lf 3288703017) (lf 3288703017)) (node (lf 12544182333624451366932) (lf 8855491114249139077204) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3482023) (lf 8781505947684724785178) (lf 3482023) (lf 3482023))) (node (node (lf 1269787) (lf 837764092583575580) (lf 1269787) (lf 1269787)) (node (lf 991285) (lf 9371909858729212428340) (lf 991285) (lf 991285)) (node (lf 15101288663) (lf 5903624711100845686792) (lf 15101288663) (lf 15101288663)) (node (lf 3391803) (lf 7674755355251759988778) (lf 3391803) (lf 3391803))) (node (node (lf 88255274414891845003001860) (lf 1035944469373550620) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 9371927874227233570870) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13208400242012120989734) (lf 7969669056758351577100) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3441009)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855876) (lf 1080987063388209180) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217821735768226848774) (lf 8486457139288823463994) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175128745) (lf 6493992581253686394892) (lf 16175128745) (lf 16175128745))) (node (node (lf 112709673787525) (lf 1035926879670681652) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055131685) (lf 8043735271623384268840) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 8486484170782192386124) (lf 16040730831) (lf 16040730831)) (node (lf 811091) (lf 7305631311597431685142) (lf 811091) (lf 811091))) (node (node (lf 12013756563) (lf 119855828107354) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 7896026217641687826484) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415303) (lf 8412724223781565628506) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211543) (lf 7969876233336327274528) (lf 3211543) (lf 3211543))) (node (node (lf 2214846491) (lf 1144013269854748700) (lf 2214846491) (lf 2214846491)) (node (lf 1482925) (lf 1035926878395613236) (lf 1482925) (lf 1482925)) (node (lf 1144037465017401502) (lf 7969741112153366380552) (lf 1144037465017401502) (lf 1144037465017401502)) (node (lf 3490121) (lf 7674737351848366751806) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4630585349) (lf 119856096296988) (lf 4630585349) (lf 4630585349)) (node (lf 127005875364007) (lf 139646433427484) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 981896874993221704) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411765419) (lf 7969786150348663422988) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187979) (lf 102263910105146) (lf 1187979) (lf 1187979)) (node (lf 11879686285) (lf 1026913082071089192) (lf 11879686285) (lf 11879686285)) (node (lf 123709085573325) (lf 1144026463994839116) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523800663) (lf 7969849206241004863510) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256632915856606773254) (lf 1080990361923141643) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12148170917) (lf 1053941275965325364) (lf 12148170917) (lf 12148170917)) (node (lf 66526426882121) (lf 1035951067651424352) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227941) (lf 7305703376888051138596) (lf 3227941) (lf 3227941))) (node (node (lf 1318945) (lf 1008908577555300380) (lf 1318945) (lf 1318945)) (node (lf 1144019321196298398) (lf 1144014369366540342) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7181492323) (lf 7969876220142187741192) (lf 7181492323) (lf 7181492323)) (node (lf 3391835) (lf 8781587038866296668234) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7231862348606289805445) (lf 837761898996252712) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288670217) (lf 8486313014205142695976) (lf 3288670217) (lf 3288670217)) (node (lf 129207314784459) (lf 1080981565829988424) (lf 129207314784459) (lf 129207314784459)) (node (lf 110621361574202983892762670) (lf 7305604288900155785236) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1140957193) (lf 981896878281670732) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 9371765739143089799212) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 8634085149367948017748) (lf 14430150867) (lf 14430150867)) (node (lf 210015244697662) (lf 7674566195271317061658) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 10805764233) (lf 92363808899100) (lf 10805764233) (lf 10805764233)) (node (lf 855784546461073558) (lf 8412670159695316156468) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 120410684874907) (lf 1080990362460094566) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457325) (lf 7305793449980110340134) (lf 3457325) (lf 3457325))) (node (node (lf 15235080355) (lf 981896874993221660) (lf 15235080355) (lf 15235080355)) (node (lf 15235326147) (lf 8043744286519220420662) (lf 15235326147) (lf 15235326147)) (node (lf 195719848296484) (lf 7674512144379207122956) (lf 195719848296484) (lf 195719848296484)) (lf 3359083))) (node (node (node (lf 11342585993) (lf 94567329103916) (lf 11342585993) (lf 11342585993)) (node (lf 90068884478223274941366282) (lf 837761897721184296) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724033677) (lf 1144042956669141064) (lf 114912724033677) (lf 114912724033677)) (node (lf 8855513644349823500462) (lf 8781442893991406600212) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14026940553) (lf 116557561659476) (lf 14026940553) (lf 14026940553)) (node (lf 91882494582086001678942224) (lf 954857687056285740) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 118761551708356) (lf 9372026969911710318676) (lf 118761551708356) (lf 118761551708356)) (node (lf 3227913) (lf 6493992592248802672672) (lf 3227913) (lf 3227913))) (node (node (lf 85232590957989897410068490) (lf 1035922479140667420) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1531963) (lf 8855419039062914973748) (lf 1531963) (lf 1531963)) (node (lf 15101255887) (lf 6051252706886319079432) (lf 15101255887) (lf 15101255887)) (node (lf 3277119) (lf 7969849220534656024624) (lf 3277119) (lf 3277119))) (node (node (lf 125905424130211) (lf 1144030862041055260) (lf 125905424130211) (lf 125905424130211)) (node (lf 125908377247941) (lf 1008906380142968886) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577847527) (lf 6272586616372495335436) (lf 16577847527) (lf 16577847527)) (lf 3359091))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 548869) (lf 548869)) (node (lf 99517145063557) (lf 117655797940252) (lf 99517145063557) (lf 99517145063557)) (node (lf 954875284410613892) (lf 9371981917422762115126) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15503777959) (lf 7969687071156861091852) (lf 15503777959) (lf 15503777959))) (node (node (lf 352267) (lf 918833289358835764) (lf 352267) (lf 352267)) (node (lf 129204227498147) (lf 981877083783888936) (lf 129204227498147) (lf 129204227498147)) (node (lf 114362968211596) (lf 8043735291414593568844) (lf 114362968211596) (lf 114362968211596)) (node (lf 62129856716849) (lf 7305793440084505690132) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1204243) (lf 1035945568885194763) (lf 1204243) (lf 1204243)) (node (lf 132503030833321) (lf 1008900882584829996) (lf 132503030833321) (lf 132503030833321)) (node (lf 1761367) (lf 981902374564741206) (lf 1761367) (lf 1761367)) (node (lf 3195149) (lf 7231916398394055458848) (lf 3195149) (lf 3195149))) (node (node (lf 981871590588432522) (lf 98960878764060) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1414162721943142426) (lf 8634085131775761973300) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14698602703) (lf 6272631650169745866760) (lf 14698602703) (lf 14698602703)) (node (lf 3547567) (lf 8781532981377116962864) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3539327) (lf 1204363) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 125352379449372) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035941177349128326) (lf 8265123232001670463546) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15436906664) (lf 7969741114352389636108) (lf 15436906664) (lf 15436906664))) (node (node (lf 7527046280383705464964) (lf 98965375615028) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1351106279510458380) (lf 9371900844932887904296) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040714439) (lf 8412724216084984234060) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 6494019608349008805910) (lf 2023603) (lf 2023603))) (node (node (lf 10182836931262867980292) (lf 1026943869671735392) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12550856883) (lf 8633895980591412068404) (lf 12550856883) (lf 12550856883)) (node (lf 16577650887) (lf 9371954915616207143002) (lf 16577650887) (lf 16577650887)) (node (lf 3162395) (lf 7969903254934091546656) (lf 3162395) (lf 3162395))) (node (node (lf 4228112407) (lf 963870381587218460) (lf 4228112407) (lf 4228112407)) (node (lf 8523341879) (lf 1144013269855305780) (lf 8523341879) (lf 8523341879)) (node (lf 53332287299617) (lf 7453277314084833198088) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178833) (lf 8781623061066245931070) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630814725) (lf 126453166161948) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 7895981175048344272936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 1008922871206674504) (lf 1663051) (lf 1663051)) (node (lf 129207784521898) (lf 7305793435686459179020) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1302667) (lf 102262634921995) (lf 1302667) (lf 1302667)) (node (lf 3288719399) (lf 6715425585324827770924) (lf 3288719399) (lf 3288719399)) (node (lf 132505178579089) (lf 8634040113371674230868) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114783975) (lf 8781532967083465801750) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671546515) (lf 1080992562758418538) (lf 10671546515) (lf 10671546515)) (node (lf 4228309031) (lf 8043699249423435006004) (lf 4228309031) (lf 4228309031)) (node (lf 123709622509781) (lf 1080987063925211232) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260711) (lf 8781541981979301953572) (lf 3260711) (lf 3260711))) (node (node (lf 123156108132496) (lf 1144016568389681180) (lf 123156108132496) (lf 123156108132496)) (node (lf 516129) (lf 918834387595395126) (lf 516129) (lf 516129)) (node (lf 15772475619) (lf 5534689831825006821388) (lf 15772475619) (lf 15772475619)) (lf 3539297))) (node (node (node (lf 1122439) (lf 1053934681110429736) (lf 1122439) (lf 1122439)) (node (lf 11879653543) (lf 6863008542915004121128) (lf 11879653543) (lf 11879653543)) (node (lf 8634004080183119200394) (lf 1026943867054456904) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203907735783) (lf 7010483405318030360596) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3288473609) (lf 963886877818667092) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 963864884029227052) (lf 12819226791) (lf 12819226791)) (node (lf 14430134467) (lf 8855464092651374805076) (lf 14430134467) (lf 14430134467)) (node (lf 17114718399) (lf 6494019610548032061466) (lf 17114718399) (lf 17114718399))) (node (node (lf 14563942537) (lf 1008898681950502940) (lf 14563942537) (lf 14563942537)) (node (lf 9076653868811560468630) (lf 9371900851529957670964) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 745501) (lf 5460866824533992112136) (lf 745501) (lf 745501)) (node (lf 3375413) (lf 7305703380186586021930) (lf 3375413) (lf 3375413))) (node (node (lf 29140078370853) (lf 1080976068271767580) (lf 29140078370853) (lf 29140078370853)) (node (lf 15235375299) (lf 963870383869182006) (lf 15235375299) (lf 15235375299)) (node (lf 125909249589412) (lf 6051207673089068548108) (lf 125909249589412) (lf 125909249589412)) (lf 3162479)))) (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 125905692565637) (lf 1053962166686400540) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026937276964839556) (lf 1144014369366933558) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 135805726941383) (lf 6493974566855176880140) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1400971) (lf 963869285632622644) (lf 1400971) (lf 1400971)) (node (lf 129205167022243) (lf 1144006672785145896) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449747535) (lf 8634031101774372962380) (lf 7449747535) (lf 7449747535)) (node (lf 16175194321) (lf 5903651740395191353366) (lf 16175194321) (lf 16175194321))) (node (node (lf 10134659219) (lf 117655797940235) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026328744) (lf 1053936878858616876) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 103367511405016791359471638) (lf 1008923972329013334) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211535) (lf 7231979448788838760480) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236565) (lf 981883680853491740) (lf 18143888236565) (lf 18143888236565)) (node (lf 12550824107) (lf 8486529193584326639668) (lf 12550824107) (lf 12550824107)) (node (lf 17114554527) (lf 6272640657369000624136) (lf 17114554527) (lf 17114554527)) (node (lf 3211591) (lf 7969930285327948841008) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597587) (lf 98965106622492) (lf 1597587) (lf 1597587)) (node (lf 100616656707747) (lf 126451891093532) (lf 100616656707747) (lf 100616656707747)) (node (lf 44535120453701) (lf 1026922977675739194) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076604459) (lf 7453250294686092181516) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385041) (lf 963870385144250422) (lf 385041) (lf 385041)) (node (lf 11879686315) (lf 9371909852132142661672) (lf 11879686315) (lf 11879686315)) (node (lf 53331750395977) (lf 8855464088253328293964) (lf 53331750395977) (lf 53331750395977)) (node (lf 135255098540210) (lf 7305703369191469744150) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 12147925125) (lf 123154631426144) (lf 12147925125) (lf 12147925125)) (node (lf 12550824083) (lf 837768494790950964) (lf 12550824083) (lf 12550824083)) (node (lf 9076770979996205891734) (lf 9371981937213971415130) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293467) (lf 6494001601647080685604) (lf 3293467) (lf 3293467))) (node (node (lf 1319071) (lf 1035927976698888220) (lf 1319071) (lf 1319071)) (node (lf 105015911309471) (lf 837769594302578742) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101206689) (lf 7231979435594699227144) (lf 15101206689) (lf 15101206689)) (node (lf 3342673) (lf 7969903274725300846660) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221568645) (lf 9060679708) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 810740296735686696) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385855918090) (lf 116556286296136) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826572574827) (lf 5682272796012252938260) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1433735) (lf 119856096297032) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 8633886968994110799916) (lf 4228243499) (lf 4228243499)) (node (lf 1080978823360118928) (lf 8265123246295321624660) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16577781943) (lf 8781587010278994346006) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429708439) (lf 131950724448368) (lf 14429708439) (lf 14429708439)) (node (lf 105015642841255) (lf 8633995059783214399540) (lf 105015642841255) (lf 105015642841255)) (node (lf 123159866687700) (lf 9371981942711529554020) (lf 123159866687700) (lf 123159866687700)) (node (lf 3195179) (lf 7453277330577507614758) (lf 3195179) (lf 3195179))) (node (node (lf 2886000675) (lf 119852807815196) (lf 2886000675) (lf 2886000675)) (node (lf 1597507) (lf 8265096208204882935862) (lf 1597507) (lf 1597507)) (node (lf 15772442787) (lf 6124985642184786214924) (lf 15772442787) (lf 15772442787)) (lf 3457381))) (node (node (node (lf 1122313) (lf 92368305848360) (lf 1122313) (lf 1122313)) (node (lf 11342749833) (lf 7896026211044618059816) (lf 11342749833) (lf 11342749833)) (node (lf 44535388921925) (lf 125352379449416) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411994831) (lf 7969714097152671875092) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5436219409) (lf 1026937272601968724) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 918828890037256236) (lf 1450033) (lf 1450033)) (node (lf 8043744303020015894674) (lf 8855473099850629562452) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3252619) (lf 7969786158045244817434) (lf 3252619) (lf 3252619))) (node (node (lf 118757323341960) (lf 1144006672784883740) (lf 118757323341960) (lf 118757323341960)) (node (lf 991287) (lf 8486466143189543338036) (lf 991287) (lf 991287)) (node (lf 696397) (lf 6272523563778688778248) (lf 696397) (lf 696397)) (node (lf 3522869) (lf 8781505956480817807402) (lf 3522869) (lf 3522869))) (node (node (lf 88253503491431971867082756) (lf 981901273039798300) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55530505183301) (lf 8634058111277509328950) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400242012121219110) (lf 7305586270103599759372) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342703)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 8412490009117514285188) (lf 1026943867054456860) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98530627489893313900199942) (lf 9371864826031473524794) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 7674566187574735667212) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 80999653353768227677749252) (lf 1008905281906409524) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633913990596238000266) (lf 8412634124301227360296) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027448523) (lf 8043744298613848326220) (lf 14027448523) (lf 14027448523)) (node (lf 132507124760752) (lf 6493974572352735019030) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10403111059) (lf 1026940571136852058) (lf 10403111059) (lf 10403111059)) (node (lf 1080961228892078224) (lf 819754093060210740) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14564384967) (lf 1053959968602800214) (lf 14564384967) (lf 14564384967)) (node (lf 3326223) (lf 8781505950983259668512) (lf 3326223) (lf 3326223))) (node (node (lf 18143888187405) (lf 1053941275965161500) (lf 18143888187405) (lf 18143888187405)) (node (lf 855786745484361882) (lf 9371972909123995729972) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1008926177661403294) (lf 7305658325498614562824) (lf 1008926177661403294) (lf 1008926177661403294)) (node (lf 3342663) (lf 7674728344649111994430) (lf 3342663) (lf 3342663)))) (node (node (node (lf 872488965) (lf 112159514787868) (lf 872488965) (lf 872488965)) (node (lf 127005875314855) (lf 1144042956669141020) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120453641) (lf 1080966173204283450) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630361895557480490) (lf 7231916387398939181068) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 647199) (lf 100064618807350) (lf 647199) (lf 647199)) (node (lf 11611234445) (lf 8412724196293774934056) (lf 11611234445) (lf 11611234445)) (node (lf 101553310987325458780586000) (lf 1053954471044661324) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147479) (lf 7231979443291280621590) (lf 8121147479) (lf 8121147479))) (node (node (lf 954862087049461892) (lf 125352379449355) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3557187605) (lf 981883680853655604) (lf 3557187605) (lf 3557187605)) (node (lf 66526426882133) (lf 1026943868396666976) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244321) (lf 7010528450110397169700) (lf 3244321) (lf 3244321))) (node (node (lf 12819095703) (lf 1144014369366392860) (lf 12819095703) (lf 12819095703)) (node (lf 140200551833759) (lf 1008906378532159542) (lf 140200551833759) (lf 140200551833759)) (node (lf 6913040483) (lf 8781505937789120135176) (lf 6913040483) (lf 6913040483)) (node (lf 3359063) (lf 8781560015069509140550) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074183301) (lf 774711504212951080) (lf 11074183301) (lf 11074183301)) (node (lf 3288670245) (lf 8043591156435308150824) (lf 3288670245) (lf 3288670245)) (node (lf 129206509478091) (lf 1026938369496236104) (lf 129206509478091) (lf 129206509478091)) (node (lf 110620845065368920025317422) (lf 6272586620770541846548) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695919) (lf 9060679752) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 7822239236948668891180) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 9371927890719907987540) (lf 5839167571) (lf 5839167571)) (node (lf 2089087) (lf 7010483408616565243930) (lf 2089087) (lf 2089087))) (node (node (lf 10805764245) (lf 774711497837576220) (lf 10805764245) (lf 10805764245)) (node (lf 135802505322663) (lf 7896161325630509187124) (lf 135802505322663) (lf 135802505322663)) (node (lf 14698569931) (lf 9372026978707803340900) (lf 14698569931) (lf 14698569931)) (node (lf 3326251) (lf 7305766428382346068006) (lf 3326251) (lf 3326251))) (node (node (lf 15235063971) (lf 8053653532) (lf 15235063971) (lf 15235063971)) (node (lf 13356277955) (lf 8855392018564662329398) (lf 13356277955) (lf 13356277955)) (node (lf 195719848542276) (lf 7231790286609372577804) (lf 195719848542276) (lf 195719848542276)) (lf 3408231))) (node (node (node (lf 9740205152082650513412) (lf 1035922479140667403) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 32438747504683) (lf 9371765736944066543656) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724082885) (lf 1144040757645852744) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773452463) (lf 7231916391796985692180) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14026940557) (lf 116556286296071) (lf 14026940557) (lf 14026940557)) (node (lf 62125695672361) (lf 8412670155297269645356) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311307530437) (lf 1053958869091172436) (lf 119311307530437) (lf 119311307530437)) (node (lf 3383707) (lf 7453376403172240179226) (lf 3383707) (lf 3383707))) (node (node (lf 50031738724379) (lf 918828887084204060) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120606761) (lf 8265123228703135580212) (lf 8120606761) (lf 8120606761)) (node (lf 15101288655) (lf 7010438362724686807048) (lf 15101288655) (lf 15101288655)) (node (lf 3440955) (lf 8781623050071129653290) (lf 3440955) (lf 3440955))) (node (node (lf 88255274414894044227608580) (lf 1053958868151468060) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 117111747289283) (lf 8412724203990356328502) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040911075) (lf 8781325796003048243212) (lf 16040911075) (lf 16040911075)) (lf 3457393)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 123153356161052) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 8855392020763685584954) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175112361) (lf 7010501415318493364236) (lf 16175112361) (lf 16175112361))) (node (node (lf 112711552868493) (lf 1053941277911760948) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131661) (lf 8265096200508301541416) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 8634058123372137234508) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 7674566193072293806102) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 119854821228555) (lf 14161240211) (lf 14161240211)) (node (lf 12282405043) (lf 8043600170231632674868) (lf 12282405043) (lf 12282405043)) (node (lf 119311441649815) (lf 8486511200076538052698) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227927) (lf 8781532972581023940640) (lf 3227927) (lf 3227927))) (node (node (lf 2214846487) (lf 837769590141796380) (lf 2214846487) (lf 2214846487)) (node (lf 12483723436) (lf 8855491096656953032756) (lf 12483723436) (lf 12483723436)) (node (lf 1144034166482518174) (lf 8781397851398063046664) (lf 1144034166482518174) (lf 1144034166482518174)) (node (lf 3162443) (lf 7969885257028256448574) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409392645) (lf 123154362794012) (lf 1409392645) (lf 1409392645)) (node (lf 6715398561535624495238) (lf 6641602578033813061672) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933166948361) (lf 1080976068271767624) (lf 48933166948361) (lf 48933166948361)) (node (lf 129207851638955) (lf 8781442889593360089100) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187975) (lf 1035930175722176523) (lf 1187975) (lf 1187975)) (node (lf 11611185293) (lf 1035920281325846568) (lf 11611185293) (lf 11611185293)) (node (lf 132505178595533) (lf 8043744303011894837332) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523800631) (lf 8781505945485701529622) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256777031044682629126) (lf 126452897874022) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12148170901) (lf 1080962874132201524) (lf 12148170901) (lf 12148170901)) (node (lf 53332287332425) (lf 9371981940512506298464) (lf 53332287332425) (lf 53332287332425)) (node (lf 3309861) (lf 7969786163542802956324) (lf 3309861) (lf 3309861))) (node (node (lf 6509830173) (lf 1026922976333217820) (lf 6509830173) (lf 6509830173)) (node (lf 1144019321196232862) (lf 7822338321638029361206) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15504023779) (lf 7674737322161552801800) (lf 15504023779) (lf 15504023779)) (lf 3473755))) (node (node (node (lf 73735) (lf 92368305455144) (lf 73735) (lf 73735)) (node (lf 97318121824421) (lf 8633886966795087544360) (lf 97318121824421) (lf 97318121824421)) (node (lf 129206509461699) (lf 117655797940296) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507192090855) (lf 7969687075554907602964) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 2214731789) (lf 1008918476045942860) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 7822257251347178405932) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 8855446078252865290324) (lf 14698586323) (lf 14698586323)) (node (lf 210015244632126) (lf 7969714100451206758426) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 14563942551) (lf 918826688060915740) (lf 14563942551) (lf 14563942551)) (node (lf 1107989974220161190) (lf 8486457135990288580660) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 120410617757850) (lf 1144040757646000230) (lf 120410617757850) (lf 120410617757850)) (node (lf 3522861) (lf 7674728331454972461094) (lf 3522861) (lf 3522861))) (node (node (lf 12013887651) (lf 1008918473160097820) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 8265105215404137693238) (lf 13624729795) (lf 13624729795)) (node (lf 15369789637) (lf 7969660049559096819724) (lf 15369789637) (lf 15369789637)) (lf 3391851))) (node (node (node (lf 756683911430455428) (lf 819754097288069172) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90068884532267569981440010) (lf 9371783751342576058408) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114362968260804) (lf 131949449314376) (lf 114362968260804) (lf 114362968260804)) (node (lf 9372026984762365821102) (lf 7231979442191768993812) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 11879587985) (lf 1144030862913814612) (lf 11879587985) (lf 11879587985)) (node (lf 97318524526761) (lf 9371900847131911159852) (lf 97318524526761) (lf 97318524526761)) (node (lf 118761551708308) (lf 1144030862041350228) (lf 118761551708308) (lf 118761551708308)) (node (lf 3260681) (lf 7010510433512864399392) (lf 3260681) (lf 3260681))) (node (node (lf 120407194820755) (lf 1080958476085461020) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638576050203) (lf 981883682867068980) (lf 34638576050203) (lf 34638576050203)) (node (lf 17114603735) (lf 7231844327605877866504) (lf 17114603735) (lf 17114603735)) (node (lf 3350935) (lf 8781505959779352690736) (lf 3350935) (lf 3350935))) (node (node (lf 125905692565667) (lf 981902372551442460) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289221) (lf 9371954895824997842998) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 7010456379322219577356) (lf 16040911047) (lf 16040911047)) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p36441 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10960368424a0070f7c801511781fa3fc27e2c06b1f8944562e680328ebb1fe43ae511381e6022c15f80a2a15b0694031834d21594446010802f084d443e2d884d0885b01b4216510d835e167a882c2532209442e2cd859d221313942af51078202133a882c0e70e91369e1288da6a2070d2c3a44da784aa369a3d2c77f0f491c9e40a8726a203127424150ff821204f287ec02f081943ee04681b521d101fe033807e9fe701347f94acb95960dd458250f98356036287bc1590a5d43d60a48120a1e7074410b474f8e9e09fa7eec08f1fb9437617286828e27018c86e40bb8e2602ea878c10321df126406c50e98206288e24d80d8933f288c04d471f874e267a388c27100fd1c3602f80bb00be1c343888815100e1be438f807121d204f2876c687097143ae2d6852ea1d309241a2823ea1cf021c84a50e58f1a1be2378c05f01121bc486550c387aa430a3f5c7eb017541261669048a1c7040c86f50e18f1e1e8640b87a0a1bf023c16c80d888d3024423450dd868e08aa86dc30901b141b605d906d027d1e4605d870d0e22205440386f90f2201cc003841688d7024423550d980d60b6c06c50d78b4212ea86ac34d0e91434e1a69094a1a3193463e50cf806e026a865c48b00be0f5486550cd80be432e21b8418a18f431c05d50c98f4e12e2863c7110dfa01d238bc7170175431602f813ea18718bc22850c18e1a02ea825d04b04491ffe40c87ff0d41299e1d28a66a17f1a5418a507980be093c01d8070a0d7039412982c70e91416634283148e93017c83587c30e92088c007800520b141ae02f87010e4641e23f5d06b04511df63f5877ca17b1a5418850bb85360c323aac7c30ea942e60db835e8f17201c3c547978efe1e5a85bc6910629288e51180baa16b074c109470f8e1e02ea859c1d1042542c6060830ca15f1bf438450ad821a04f213dc37f04f541060359040a1570b741df50a9810e09ea853c81f0eeb20643ba508d811603d415d908ca14b0b6c11f504185b641023dec8190f792036407880c8e2b1c5405d48258f761f1441247b390321eca851c23306bd1e0611b835e8ee71e043b950a18d7a1b7284fc0f320c9206e40e881b2059427624e80d8a13712a42cd474181e21d02822c0c1018e411282ec27d0e9f02ec82e874e8e9b20543a650998b5614ba84bc1cf0bd608aa3a2c8070e891bf640386fca12b018405d906d0289424e40e8772a0ef1d3c83b82fc8e0f205c38346f78dee206c36e50919f9e1f22847c5d920a71a8482987c8a11b014c051507d810e018c0e7907d04fa1d0c845c8170e9d41ae8358744a0cf018c83e4a238e1a2054382497d81c20a8c17e47418116012405146f392fa26540f68a228de31e5c05d86f30e2d1bae3a087490dd61bc437c879520cd422638880baa0cf419c03a5087817610643889085900e1e42841c7490f861e52840c76505f941fe250859ea0fb073c112507b821a41a2377c06101ce097405d870d0e221bac37786f90e3e41e6038800302793fc60268ff0a0ef205c3b15075812241ce24b80d8a0e341b405d5069a0d202ea837c8070e3d41b638f906b900e1c42834c713200e04f23b2c6f10ec9419e0038418a0cb022c822471b902a1c6a831c06100760394823c0710176411c37c472d8fd61cb282ad0550e8141860d1813ca0bf20543a04729902e1ca23c6c8150f19417640b870ea0b71ccc0e04189811a0622390c7210fd61d1a82cc13d00e2415e38d9055902a1be2829c81d0ff90876047821ca00302448004045867201140f750518de21d22827c2e706c5413640f87df90321f7a825c74901761bc438a421d85c60a5210ac215003a0872824c1cf0445411e40a870ca08b0144051504380d60b9c820c1d1047d1fde411868b0deb1bd43fb503f8d661b6c81ecfd10da940ee00f8031042540e60278fe6a06f12ac23f418d811a06321dec4a50b3d0eee1de80d3077540d633386e8a067076c0ee86aea06305441b1502f8d6a1b52816c6b30db91da640c8768a057117424150298202071a813c6c1082a142a812c1bb077e035c2ce502383aa00ca3c0c6f70f0140860298216a03f1afc36e501d81fe0c323dbc81d0f6d406e80c86ae8ed7203c3b55019805a00bc2e8501785c60a4280ac2e10525404e1fe847ea023117423f44d38db21a2440d881d0fe1132e26580c509a5403e00d802f080d40360e982b30521402e294852102413fae1ef8feaa013024424f83df08d51d863a088150ec1401e3f58720a00b109c301c5f90c061aba0ebc0cb01a200ca0eac1d503ae1aba801c06d093e1092800c4a108d53ffe25480d89ffb04542774ffb835e165a7fcc0bf019a071a7fbc5af093613427fac0d3038d3fce03380fb04d601fa7f8c06704de01fa7f7c0ff06253fb616f86809fd7024424f84649fc702441ec8fe29fd312642ccc06d07ae109a2cac59901aa16527f3c06701fa01fa7f2c1af0b5e126c2cd4fe388ee125c2324fe1893210927efc211040200ca7eec2e505293f6e0ec82909fb3202c3e5c8190f953f5e35686a5046e0d8a7eac6ad0d4a06c40d983609fa7184c7e24fd190123f3e40e881a9f9b047c0c34fcb89c2138c0194fc985f21a327e3c31d07460e027e2c1d905c2091a7e1cfc3176615145ef4fc38a7614f45db4fc185f20a927dfc4b1096632b2221c4150885) (ReplayFast.packedGroup 6 0x137c1fe8502a38f08241a151c5863e436a8e1c6d106c1470626e8500a37f192c36c51bd89ba13fa8ddc75d128a46c635986d4a35b0c7c1a148778ae22112398c45d0abd0a9e2a684fc833321142b68929033246b448c875d128a1acc46886d50a7a15d44834199908a048c0428083010e202c40487310eb61dd47e78199113621dc8d882a6a36b0ff42f351b18eba251435983c90db9466e26185b2a1b71b440a883608c6b193c31a493d8b821902415c2e3077d1f061f585d68f7f17142e180328ebb22fc494875d0af224623aec82b127a46c43e0877b0f7e1d740418087236a226e042808707360e7444d482ba33622fc49485830b0a46c43df875d1056020404180870aca2384261869705de0c04153887686030c0486d519ba3621efc3f1919aa37319ac06c51b1917e46c449451b7898615cc47051b590ee46ce17c82a6a363021404485790afe246448384db0aa946be48c91ad8ace21128d5c573108946a63af82a8a34f0fac23f48bf8ada211244dc8bf1136469618d8386a347074c149519d8112021c8ce51a1901a1f828cfc49b099203628cdc089010e192c330919aa33b16e431b519b8c6a24ea8ccc0630f2a42148289089001608928cbc08b01e603628cac7db0ff9464e02a80a487570dfc1d5519188d211ac8c7c3d9090d1c660808718a31b1c1c3c7518b81d203740738e3aa31310648728074a2f706a48bd5187835e04045114097807e018406f8097100e461638d8704812f065c04b51838b8e19028c0c03d086610648bfd0e500e51a4e16f8693093a19f28bec1b1022e06128bdc5591f9945e636486e8a17b09b485e5177869204f28bac691062545ce08e83210309454e07d804f22a545c62f28408a2df055428d8172a2db038c0218475013541de14e81cd20ed445601b81910131183e2e791148c13182430786aea2d71744357516985ba0c4a1f0c3e307c21aba3a7c087059e0dfc3a75167a11609fa8b2c2552091458e8418406a2c31264213515f89ba13f28aec1cb20f24154111515b894e109a85fc103217d456603481b701b1455e00c807ea2ab198432250c3859a073c043806321121c543a287552185454e138807ea2a30d1c82450f980d243e28a7c1bb0771453616e81bb21d13ffe0dd8ffea2971a0433f91498b8e191a8a3c5a7096d07be01f81eea28b198c06c51438efe1d2a8a0c10f02a91cd60e080990e0e1cd289fc04d00fd07be15081eea27b420c205511d8952447289dc3d708493ffe1758ffea267129489951398b82191a38cc5af038d049e04b81270e321c2289bc34b20c244d63908228a26714a4215511d8dce4472898c5e10d5d44be18d83808c4b1a14312512d88ea0262895c529084944a624c84cca24f0f5c28b8424a24b00c4204511f8f8a1c5c37c8797223d448e2208078a243075410b511f80ea001c20b505b8f8a416a864c7c521911a863bd86a0a23b0bac340511b87ae10b2861c223218609fa88cc6e70b3d444e0ea821aa1ff1bf403a50f1894e1662867c0f3014543361e88418a0ef0b1483b827ca18b1b9c17583c09003412439090608e4f1eec40040f181e201fa0bdc10d033a1c24382906f0e4e04f40bd90c3868a43061be83b8a12f1bf403c508387ba0f6c357507d80e2415c830506b8dfa01c20f7c1cd067209f40f7873d0ea1418e828870100e1412e08084cc86cb014c889435d86ba1a9c1b25005a1061062386c06b0e19267e041899e903b018c82547eb80c61faa40cc06d20091bc624886f08dd701943754817833e418a13dc08704f5205604490c2901f019484b4807833e43fa388c06d0e21201603690f09007067c86247f9833e41aa3f7c48d21991fb604190ce8fcf0b3483e407580be01d2038c05f00e101de02f807680e7017c039407980be01e20bdc08502f5088e03182228137020c04d427d810e09f20bec08502f9106e032841a8833019420c40978106025a226c0890899105e0328416883f019420f441d80ca1072113c063044d08ae031822a844b018c112422980c608a20a2c061028904fe030813e828301840a0414380c2050a09ec0610279112e044844a889f022422740998106026213fc08704fd114604484508fb3203c3ec47b9901e1ee23ccc80f0f311f3640787cc8eb720643ad473190321cc239ec8070e791c6640387188f8b2054860479f902a1f9a3c3c8150f3d1e163c387848ef71e1c3bd476f8f0e1dba3afc7870ebd1eee3e287ba8f6b1f143da479d8f8a1e723f1c7f90fc51f6e3fc87da8f371fe43cd47cf8ff21f3a376c81d0dd91f7640e87dc8fab20743ea477f8efe1fba3d7c77f0f5d1f0e3e187ec8ee31f0c3b8473f8f861cfa00ac81700291cee40b873a8d432014350480190061a823fec8010d411bb63fe86a0802b1bb400a504980c64122830c10d00c24182852c06b214940560479014a02f023c80b500d811e40327f0c06d1fc13fde0808ff688cb024423240ab811602aa053c08b014d3f4e0358fd2847f01ac11f44678122119a123c06b048d090e0358242848301ac120424580d6091214cc08f05310a4604782908527023c1494295811e0a527edc08f1fb50a5e0478296884f01b4213415580d20552052c08b0149028e04580a28153022c0544fcd811a3f320c3c08d030d06160468184831702340c5442980da10a2215c06d0855)) (q (ReplayFast.packedGroup 6 0xb4c1a387ea92f73cc412992c292b3039403849578942156c2cd41eb8b9a116c32041e792ae079c4b881eb12f5079e0f381e91325255e4ab896903da256233dc1b7078119e633c80d70cf54b6635186a904ce40cc96bc2db04810ac615892d580aa028a93cc5eb24f14b4e384873d03e51cd601f8734a557072c95552d18b5615442cb52cf8ab6061a966c19f01d641b2965c34512814b2627786aea58f065c0c78e06a58b0b541668f72a587093c79e52c1857a0c3295fc19701be026295ec6d106cd4aee0668021071a061239ac1970e69360e35485029b0313742814d7f9afe360c2178d80a5730d343fc52b78546026a95ac2791f8d4ace32885eca563039c12982c70f8a41b437c800300e14abe0e7881ca0cf0b34833515d849e4572909c6d124251d8e39d8762a55b004420f4413858e072c151899f0136104c384874504494aae1259282a5533c6421b8f1aa54f1e4c84290072112002409f52a58d521a8c29752a3837e213a950c62b0c5216fc2f3529f8f421d0a94ec5b70bad4a6e16990d4a533372c0cf8dc6a407003420f4e039c063b6c0ca8e149c07065c0c78e02a05b1c6c09e4d798d661b626bac45d0c8135ce1d2902c9ad7068c9014d699ad235d46b381911ae535a66b48d6b032a35e26b4c197031e35a294bc1ed0bb94626009800523114a5626b9026a3030f448c04f319e6209647a652938496093c6d5529180da01a426e852ea51f08ac3908144a51b1e14413421984324a2e1ce82168e4f1b043939026a513007411f52878dfe1e4c21b8417000e01ca942d05702854a0e163881c8dd71bac11252818d521ab40f1527f85320e6c149527d87a210c420b527b839649e616a8224a1ff43fc3d5478b8f161e8a93bc1d7084d49d62e38648a4e7031406186e70d0549c61ec8464a4df16241e1526d8d961ba2935c559031949a6819823ea4cf068c0868144a4cb139c931c3e70d5d3fae2ad8feaa4c30b34115525f80b2102292ec1a7028934162bf8d04a4b7128c31c83e708cd496692c85630ace27e292cccd30ae22842682c6b724b215e468252598d6e159c502525784760d7a92ad1910905494e035824100520362928c4dd249f1b44357524d87e2492e2dc85d6a4930fbc2eb5247835a4772922c631209a1b6245fc5c1227222fc320524388ba1212920c5c10506190a43bc64f0b7221dc318523f8c9a16f431850fd803643f291ec54d0eb948ee02a80aaa29302440479148a4731f343fa4f538c5e3d4a91bc7b70a1948d6497856911f940d63639034a4671584420523189621a22917d22f1be611bc6f6522f88e211cc762522d9f9e1b6a6f1c5730ace23723e7ce0d1bfe0dfc6f1476d8f9e1db2915c547237948a673081911b99378e045808d1bc637fa71ac2a1053a38d279dce1f053e3cea741c0910116130c2414e658b72176272bc2791c1b023c72b8e0d032206547324e0d9cae022c0478dd1031e3832727c091011a137c2af4de39d060d347278e8f032e378a913c4dd244b152427f521d806e01c22fbc5f70d5d3a0e045808d1da639540cb8dfa916322c47418ed59242159c42947798fc61de2741c027018e48840aa4e578116023c0468dfd1daa065c72b48bb87460e9445d4e118122023c8aa4dff811602347088dfe9ccf3a0c0ca8e429c23487473381951c2137fe6ff8ed69163009c0638155244222c41b785671065488e268848291630dbc458522181220234884521f8122022c2414e598cc21a5a6ffce59032e37fa90ec18f0322375290dc1951c31486617081d90481485e82b813ca42b0b6c0e8825f0481142e34c869d0a15484e0a884dd09fa14bc908c4a50b31483e0ef81e10d5d483604382c50e29482e0e882630481438624883d5083e438422852098b5a1672903c49307aa17ac20f52058bd61072901c10d20d9480678781911de147fe0d98395030947f635d86daa3f703fc8fcc1ad01b147de07f91f5835e03628f9c4a7085547c634a8499099d47be16c82ad23db074c148481b903620228f5c4e70a4e0f8c35751e98b72176a8f3c47108de375a8f2c68b23c71bd4408517fa2fe105a8f0c10101e637723abc77f0ead38162248e04a3bf184c12351dd811e0b8c06c51db8c8640228ecc109021a3722836c06120d9475e02d8032a3ab15fc1dd51d38b92474636786aea37f031406186e70cfd46ee16281cd053a09f28dbc0d7018a46be12091ab803a01fa847c1b1022e0552838c5171fa31294215489b893e226a4a2c19f20e2050a4a0c1b3072a0b8c1dc4317872a405a053c0f5014d0c3e18b80c3061d24ee13c864f1edd24c67e886dc925316dc2ec49198faa1f22483c5b7211d23c6088818491c3193c36d419983322502468c4df09f922fe172900c91370f7c21348778bae21163e687e0881f1a7c2ed4405880a007c20747bd80aa11ec1ec84068aab0fc42eb4199833221dc47885550a6213fc26e88d10a7a241a3aec4df09fd15562aa880b237515568d589310fbe15548ce893a8aab46bc48c88bf12521ef43ba81990eba251435988450ae615c48db88e111e2404422e855507fe120c27f889b0a62028c36a80f510121a5c7e791be923346ac3104555810a022426a84df0aaa24628d5c1992356238442285670ae224648e488f0a39f137c28151cd874a0e128e5c6b30b8211748df8640a393) (q (ReplayFast.packedGroup 6 0x2fdc2b08beca8333f6436a5409864e49423b5c23b0c2d176e3b587cd067650242ed525f89be497aa0bc56d109d50561b9861f12d9504e0988032a8230da456d540f8d9a1abaa06c23706cd502e11885cb03c5497e27e875d07b2497aa04c3eb0246140aa03cb8b280b15b44cd4cad995a27a42b58a1e995b15cc2b68cac994f329c2b5856d13c1329e6538573142d500e36792e0a80350045a48573132150062b5856d13114ffe5a5857313254ef626f805b00ae140a826c56716b1333e32993bd209a47f2579caf30ac22bd24f8cccf0ac2159c4f84ccf999e15b44f753fd99aa159c4fd53fb864e0e5a8d0d1a127794fe62b08b58a7ef4ef482693eca7eb13649f9c4d71a0d4fbe2b893eea7e3158450753ef8ac615a450453e7892e4f9a9f6c6530d761b629dcc23727714fae1b98ab2a7d3158c2b48b7694af0de452b4a6586f229929f3c4c308d14f9600e90a4a7c715a44d553e186ea26d29efc7d510114f7640887db0bd94f6e2de865326914f662b68ce0a7af15b45ad53d58a8a2cca9e9c56d19c54f4619393cf8d9e0d8a9e6c61d272d4f2e2b48990a7930c2c18180d8991715cc64553c78ae62d0a9e2c56f13c14f0e2b78988a78312ac3258696a77f014c055526387ca498a9dbc031003e4eda9dec5bd0ca618c29ddc4a301b14ee6367930aa76f0f9c1ec85e70c3e084a644c4070bcd277e4ef8c8913b215ac4f84c898ada15cc64449df8ade15a42b889dea73f27ec2b98c92a6f74dec9cf8b64a6f70dd49bd53b58eda0cea997d32f27670dd49cd53b186d22ff29cec37527394ebe9cb899aa75b0f9c2e84bc786d22f1a9d5c37315314ea61bc8a50a6a3125c9a84c5b8a6e150c62d53a7864e474a9d2c3df093e119a9d1cfa31f3e10bc7cc53a186d20dd45ec539f86d22f629cec37315754e6e1b489b4a7330da45f94a6394c60db4595539786e625b29cac2eb0d2d4e4e1f2811f03ae11aa9c8c477092e13f427084df08d54e3e36486aea71b0314235538b8d2e0c1c3135389a34248fa9c3c46b092e121a9a7c12b21e94cf61ba933c88270384209531da69e4c729c2c1b3077d4e0e1b98ac294a70de4529538189ce00ca9bfc5e7040a18a29bec6bf074e1b6a9bdc36f16354de61b78b1ea6ef0f9c235537589561a229b9c6c70b7e185a9b5c4a305ca4daa9b8c6cb06bd4dbe3638616a6db1b3c1af536b853200c42354c6d8a82150c6364c698a82150c63453698ca240fa0d8c1b1022e061a590c36f16414996932846aa6cb1aec32886d899eb4d9467a5367875e0d829b2c65119d931ce327865318e54d8e1698f3a9a77193c3298d3a99df193c3298ceea6c3193c3298b9a988714ec2a28c42a6bf3ff4357535d80660cbc9adc4e90d5d21162dc884524994d6602d840aa6af0da45f3535581de43229a9c37306ea2b029a8c4a30d2d4bee97d8170a69f0dd41b488b6908b211431b534d8c9a33ca9a5c2af0d2d4d2620a85eca68f1f8431b4c79874a30ba5bad1b10daa1adc5ba4c7198e231e29a2c4250c2d4d0e09c850ca683193c81f533f8a6a31ea99ec36918014cee3f188230db52c8e1b78b22a673100499bc20f0bcd4cd61ba8d58a6670de453053318ca247f24a2c061128946868d0902ea65f266c996c36f13094cae0ec82e105314ca606180c1053200b40c253278a7e15042998c5e901b203436a532586de2c9a991c35d0da52ca6594836f17494c860d481c6a63f0b9433f531d91460dbc43f4b2d86de2cb297fc53f0a822d0258bcb1706de2d028b8c05b22e145be0dc916e8e9f06943a752b388664bfa39ac0df0e694a1e35d92b2a20703a49434f3b84aa440a71ace351e75484e2a4921287570b3c1d55105858e4412378c0e90de14ade02092b6a40b1254902512d81c644b28f8c10323e147ee16e91faa41306bc90450bd820642f28bbc1a722ed09ee167827a902b124440a480f85a2203a820c26120814b9e02d92e6a5b7122c96d4957836a255a967c1b5259d0ac607a82b0a57f00fc95f51df85d2477a98dc3a7203d43160dd90c4a63303dc0524719835e1c62403c061100d1c4607d87108fdb03743f6526b836a49aa96cc5fb25b103c602480f09fb70b847ed531780a6086a98ac61d084d4c4e2f586eaa35346740f691a8a34b021404391a4a62312a4987c2e501b1449e2529126a61b07b415451a9a3521f92985c32706bd4c2635b86d4a60f0b6c12247918f220004006917ea58303d4960530583a2090a981c34b25e946268c48226a603039c37552ff87a200f412a834b00ee1be43c6905f083202e4114403986960954084803925fe04f405a80ad20c7418c11452ff80720954391900720a21bfc11480af00e142ce3568362a0830134859425f84be410297ec3d108354bee8a08172a5f303dc05452f789460b9431e867c8dd7462437552f58396093411152f3895206ec373859aa4c3073c93052f180ae04da4eec5630ae215bc4ee52c786ea2672733ce671de5486e963921b1dbd434636086b70d7a357a63bcc7121a231da638c6510c9e31c21dec52107794bbe2ee92390d1549ae08f926aa5db02e405b822325d71c840a152e983960b4c11152e784da0ab42f292e583a6085a971c1b511e14b86357908325bf172c019503d8d6640f436c52dd87ae3f8296dc3d308de112a961c5ff22b540560ec90149e63) (ReplayFast.packedGroup 6 0xdb456d4c898bce01646444e2b9c6a3d8c71582a31e6d38c604895289913549c6444e219c423dac71e82a11e7d3886710829d054638c2710ce21053e3ce256ac3a7074a2b52a9fc49b0b3954f605e80c9061954ee16c8294a49f13949275539a76e119aa97c0d72a5d54de16c82df0c8554d616c8290a8e70304a3950b181a642c2a99d4f32a630b74186552f818a0c32896c043225954b60e98296aa57133434b552987b200caa93c3d90bcd549600e80311911548e317827caa430f94232551f8a9a1412a86c6a90bcd5146a2885452a1951c6a4c94ef28e1527e060949eaa3b2afc1b98b9ca9634344a58551b82a2520c8e1951985ce0902687cd0f0abd545e1758682aa2b1edc94a5513894a109aa88cc390746303aa4cc31f249d3e0e22c847e94ef0de41b78a769b5336a47c184331f114fcea32855e99ab52649f98cd4aa1f0e9460a550d97622edc2a08bbaaa171b3ca6f86aeaa13539c357550794d20dbc5464ba9874a2ea2a82c3731519540e1ba8a4eaa030f5c93b4a7f94ee0e8c53f4a67874e299aa7fd16f02d153f65b98373155953ee2b48a5386ea294aa7cc3a5184153de1b194f582361abaa79c0c301820efaa78c5130a320752a77c6d126b553b61ba8a3ea9d7191c332829095cb2ba42a08ae4a9d315342d954e786460c9401949318d6646c41d08930a9bf0ca4a6f54b980d6033ca5c54e5a04e1a5aa71c1b902e153860a58168a04f030c06286829a93352481354df865600caa6ec49b0999536e1748240a9b31b6436f86bb074a30ca958c063256129561ba8a54a9af0d8ca6b835e870b0e9436e90a70709535e17181b7077d4e7661a8653186529669ce8a5894cb29941ba83731589533e36884e906561aba97fc4db204d338e1ba92fe98db533c6368ce2a9ab05441ae54d38d5a0d7aa68d2ff06ea0da49ead3d517b1533e6418cff0a7e352aa66cc291f8e2fcaa60d37d29821b6aa65cc070da953261e283c71e15531e1d283808f2301943c854c5954a0dcc5b254c3874e53061d28baea97f044c08a86ae8d7f1acc35f54bd835a0efa532ca65174d2e2e0dc835c94b32e2c1bc8a58a977073c3a75223874a4cc2257c4af244552e603480cd296f0efc1ae4d158d6a3452531ca4d14c5488e1f6853f1f61298e9118a62949b0dd452654b58c9e134a663c3f118fd2bc6241919108a64002573caf10a8614dc5734af195e214f45724c5b98b6312c29e8cc698a752d42a1853718a552d665f853d1889346635986b71a3118de13a8636a96713042cf54b18d76344a31bc4470c6d4d4e9a98ba0a95f0f5c21454ad8b7218c2a55c36f06ea2c9aa54c3b124d9529e1ba8b6297e30dbc5f851e58c9e47948d8549b86de2f5a1f9c3f329355296255868ca69319349a454a3962207b45d254a187e24bbaa3cd47905551afe35e86bf17cd527e062859ea93b414c494549b87e23102a4cc4d909b6332aa4bc4c5097a0362810c1d320412c8e1ba8b22a92b116401953b583da4ed48f454938d9a1abc96fc5c925bd5246a15803296d72dac29e8b38a91f0fdc281482580b6102401882168a1b2094286548d82720d7291bd2371011522e0fd8207006529c61b78a70a9130dbc5364b2d86ea2cb2a43c37516cd52165d38369181d520e3689030a903139c8e94b8386ea2e0a5aec37516b951eea3d8fc0a7634ec45c5537986ea4de25e3cbc716a54e669cc8b7ea45b1b547ec8e649a931edc4044d3fa45a1fc269dcd3b1a7e3522946d28d079951fe2b48af2a6774cec2dc8632a8fb07b4154947b9cca51e63af87d2a7f315a49fc54778946498c2354faf806213ba724c3e1085911c61f68fb11f5e11c47245475818a16723c1c6f50f0551ce06a84cca8e3139c7ef4bfb86de2fea535c37914d551be36386e8a8db139c9c75037888e40da234c4a108d151ae27386aea34f111c8d34c598d763162a34c2f90d15519e3ea87f09a7f193469f4b438ad615a45a154658942119a95ec1512579518e00e8031080d47462df91d0949b0dbc1bc8a4ca8bf17140fe85e699c7338c2a28c50a7ab2ff429f8bbaa5ff4bfc5a08b8b0a7e2d9297fd45f25fe4f52a2fcb390a862d6aa28cbcf0a862eda993c37524470da4a284d0f89421672670c08b012202f406592229983019c0348170988733049938c4328bd0a2601181e305120362660ccc128c6343a660ccc119c214f462354638a6e150c62a546180d2019c0b74d0f98d614d4687545f999614e46274c078d661ae435a8c06a8bb14ec59a545b8b7a1934319545989ba4e3aa2bc0c50b2d0cbe196832f006551562e281e2a8a712cc7e4545186e629d29c3d3870909513e16c8292a89b1ab435283b106c1512e1ec8466a8930cb42e286aea0f7018483d54478d66511632884d2a8871b3c3c054418b8a16fc93b543f89aa13f2a1ec6510d1150ee1ba93b0a87307541095239a52e48e47e452e18d8e4b82a1bc033065a4b82a1ac415250d50ce2b6856b13c92b3e1cd8acea7e315b49f84b87932e15b45c34ca9995215cc50d5431860609caa17c239075a0d72a16c5bd1a991a7e34f833aa8571b3ca14c5cb0d5d509e07a8696a84b014407a80a29a4b508c6928567143d508e2b0856d14251dae35486a50ed529561bc8a54a8432de42b08b82a83f0dbc7e1541da83a26442b38b76a83b15842b6898ea837)))) (q (q (ReplayFast.packedGroup 6 0x39862b289209cbb024404792749ca748a47294e099c123b440ca8e609c1706547054e0390de0dcc4534d6f9c0639726b6cd6f2cb235b414e8d70acb30a7c1508d889c57022c0478e2aacaf032406383b8acab249c2b08916a2af02f48ab5653811e02341d893fa9b3f024404786469b1f363c3178d9e9b0f13742a3852e838306440e048c389f6102a43cc879128e09e44614d6f9ade361c1518da0a92b137c28181312c2a04aca4a4d8387fa360c8da54298d8e50a260dc6b7283126e660d89bd0ad226e260dc56d0ae2306ab28c02f09d65756aea855ea8335064925564f93f615a450f4c198ada15a44f949bb9376159c2b189b8937726ec2b88c18ac9b5934613856d137559362b385611379592e50a856d1a4d168e2d184d2ac930fdc22c8484ac8f023c0489138a66f100c99b56458b8a07fc8da53f1a7e2286c2b38d20ac87486496c8642a15f185c80186408fdb42bc3f65641888e52b2b1fc4570c8158f61b48bbaac77156c7fd56398396093c113447988f203dc24b84cea0a7414c2eb563786ea2ccab1ac6f900e11e263c68788ac6711f48c95631848e09cab17c375111d58b6264962a950b150c542562b838a16cab14c6cf06cd0e1e18d8279070d589e47090911cc958962e38642ac47171c3368642ac4306ec2cb52698c2e49a41a786aea8f709e4a3d561f8a2e400a934c2e724d158761f2855708d5586ea5f80328f030c7c3c0561987624ee2b0bc4df09fe5856971855ea24b0074892561387fa13f2ab9d573006531a62548c68ac2312a42509182ac1f537ca01534f89be0c9c0c1934eac1b1374b05c6d102a214ba286c6bd0a1a1b723c5c3d3089a1e2c1fa5609a49a150ca0c5607a456151cb02c05909f9580e1d4831d070158060a8816eabd712a4af555ff86160904a93c5c72a4d57f6261847eabf7197c8c155f9868e57da6fdc197031e37eaafbc2d3045157d622c83e8a9a71a94a6955f384c207441aa82e7047d4c4e24a9312abe312a433e4e6f85ca0a62731c499085538067008195031e384a700ce01032e3b6272ece5d1bb1395672a8dce95cf2b9c43e4e5f9bbe397c0c88e6e9cbb39ac0c88e5c9cab39540c88e62abdf375c6e78dd9092a072c1e8843120094b4e31788d2a56f010415192d3256d576e01d95daabdb00ec03955eb85d619fa881c253220557a60158408827f043409f55e78ce20a2c32155e5a41e0a42af1c4a124e157863008240abbf0f7420455dda41e405a748c1a11d21576e12c8070abb3046c0aa544b892e512aae8c01b2ba1575e18e8382abab06d40c255d3891e125472555d1805e1022ae7c031005e0cc484155cd935215944d155cb839608927abc34b1ead57260ec82e1047d571e07d95c585b60c52ae1c49f07be10b2ae0d199083256fe00680131039451e21a9146ab7b0f64a3255bb85d2091258cc36f06ea2c62adcc15102e156de24584b8ab6b016c10d5551863e5544a8d43e78d52157c1f39464ab67128423255b1a83217728cad1950bd956be7e584fcab5b121c2688457090956ae9a886630c8156a63ed8822a6634cc48488928ab4f016c7185301858e4c02ad2cc0506d22e72839c1a9011a040483950ed81de43b2863c05f218d568e8198242ab43023c04582c110ad567e3038598ab3b084c1cc9016a2cb0d2c8b2559b891a142493e4a2381fa019c0dd8a22ab33023c17080d8ab2f12441ea841683c30a5414881e10c814afe08b92cea30b4afc8c28806a63f18f498f4ff98b82190a498c93106ea3fe2a0bc6610c853fe641f856d105d3306073807490ff3fe443f8531198121fe43f8931a82e20fa43fc06b00d20dd41b7887f0d960d7449888a8ab2b12540e59004ab270c6c1c155918c5a19f2ac6c5eb20793d5e1a48f56a7df1aac35183629fb3033c066806b00d20c7c1cc835d06c61b2c1df492b92523f6481748eb87d6563244ac1690266153a41fc83f00d2019c7fc8168907f24ac1ba8895026620fc2b888eaa7cf360c2f35191a7ce46421d5c1a5075544161a5910493e34fbc4f8536b8c7a4daa95bc0e1256d104e0328412a0d30184834517585be45d2953c061254d563e1a392e8a00b17ac8029278a2ff10f401e8072a2071d1c37f8071000a0892401d103086e401c4018011000645fa6b5c0851ad556363e585dcab171b1c33b86e8ab1301f406c558782024272ac2c54d09fd560e4d885670af22fba8dcc2f9079919a633491b898d30b7c8fb4c4b98b615d46348c4b0a8a337240dc81b2361560606180c50cfd55fe3218fdb0c2d55f60458091090955ee04680910abd55e644d916108fd55de9c28360aaeb054ca89852eaae7537ca775571811a0244063910aaadf05241b1556d8d4a1a9c090556b9c62157aa64d4c92ad33df41e58f14aacf158c2b788dca87750ec5905565a70a0d72ab1c6ab0d460d82ab0c5c503fa557e11781e2aabb05341df54b18d6652c2308c6110d5d556e0dd83bea8a352f40b453d5a8a24f52aacc4df09c60632a92c5c52a49555e1939482a8d71b44a354d15a1a23452528c37906ea15ac528550386f2540a9d5d3ab16a555569f58b7eaaa7084caa8c1d12905553ea7d8a58aa9b0c7c8e9554b84f24732aa4c6652a6e1a5aaa3c6650c85551613c82a4aa8754bc9a85541882a346aa94c3fb09c2140aa93c65f0c854d6e366935a9e73) (ReplayFast.packedGroup 6 0x59fcb5452adad22374c0778259007601d438087650df21e3495685e92d425aa62548de0ad4f057c6ef56a19ba6096407782cb2cea1a1c90c82fd053a3742956d0cb1bb6128c33d8de0a35746ac06280310c0e109a93ec1d104c20902008c257255a373cb508011058602bc05a80b9058a0b2416581431ba237546f0900703b21bfcaed8d6724fa377421a9597083a376c2f4863d0946091ca8b83b126555a863c98797200e1c0cb3281410286372c00180ad00e25a846b34011a55a373cb538d6701ce10e4aed86f90e3605040a18011016e105ab53d6a7091a10d40778417001a2514b508dcaad4f377493e84951bc20ba4b3c92ed878a375293ed27d1bae09a481c52ad858e0d2c95681cb25ea378497687470e96417c80387970df2499cb328141028637246e58011000602b40d3808d082e01c46ea96911ace0bacb52ca231bb95a8eb508dcf01f2059cab88ddf1bae0b1c128834b2d46373488b8ddd2b361e4c3ca900720a205040078222ad470d2c0e592f525da1d2c3cb927cad430bbc2378de101f2019c174860104d2486412082452416059c6e88029065237341608ddf02ba0a746e382570a12291cb4fcfff21b511beb47815d1b8e5a7c6e992ad1b9e09a4b47815d1b8e5a7c6e992ad1b9e059c6ef849501f255c46eb843124fa1e4c84290070f5611bc1a283491baa0b9c944446f80ce05040a191d90336069c0468dd505ce288c06c8ddd094211bc87652ad85961254b4285eb069608a43a3874b200e1e5c9568140ad3f5a3c24a91531bae059c6ef843124fa1e4c3ca9085200e41443d5969f1b9e0b542f5834b0456003c0a0569fa2a6375c13880f92d3e0d149f2569f81f2499c0a18dc9033602b404690d90942126cae38ddb1bba1a14adb569da1b25a6e6e795112bdd5a3e95f85092d1d5a660748074ad2f0b246ea5695868a0502b49c1d104315a4621b84351ace5a3e0b38ddeace30a7412582fc8cf710dc3f790cb2ce219ec6ed5289a51201fa9f2c26527ca01fa3abc2d104fa1d5c32b568d89425872b45c14d06c1599e8018dd884d74abc6e8808f2cce359c1e58dd305ba03ecb458dc9010a1fac40e834b0396371c6e6915904d60ab4a97568b81f60b749578dd100ce02340d980d912820d143f580892d1312846ed52af810e4abab33c0632d125a1c0438085068a37444a08dc88ab3016c0cd81a1033e06746ea8dc71b92126c2d5851b00d2023408b859d0b2e423c372855906a20754b3356898f8a207437c800512b15a1e11487eb20be0004b1a56858496094c6e68d672d075a0488b8ddcad0359fc6b38ff101f259bab3fc0ef05aa094cb3ec4372625512e23b944aacf7092c14e87e6acf312442468ddb1bba0244511567388ee375a95fc15d1b8d459e2ad9008a2870d141e047ad8f861eb2882d1051b8d435686a8dc68fd34afc6e447a988da1ea46ea81a5034e372495f8dc68f53128405680b503361b9c88e9517077e1a14316863d06fa12e46e891670f5119ee246867b0fd21e7c84287a7083243b41e7801307a211b48a18dd68cf70b2c34380ef091a195c32d862d0dae59cc20c90850f5612ec2d089571b9206940d18dd51b8e0b9c1aa867aace7066c1e790010ab637240d281a31baa371c17383550781450e250809105961a1c24695e328ca156c3168dc922e206940ce81a31b9a37546e58dc72ce6373c2f5824b0cae450c112567380d2066c34380ef05ce0d5406c80f91ace0974b3990772b923742b38c00d05961a1c077848d00ca1c5c86487af2ce159de13090f2aceb374cb39c2cb01de092421b93131b9e1a1c24682631b9a00ec03a87030f5e43b4b38c56b097559be1e58dcaacd305d4b348d6702c205746ef8dcb086259b66eb91532cd70f2c6e95669836e01bc21c8433086e377c6eb8ddd02be146c24d85ab22de16742cb801b005e046408d86e50d5e177c20484770abd599e8418032aa233fcc99ac24d1b9917f62f583d1092a107a2fbc5fd0bed371647884fe9b7b0364334849b0d2d326e64d8dbd086e3ec264dc42f08663712571c567193529e699a8b968a3b2a9c1d28a788a2b147428a86ae95ab2b5456e83a315c5470e290852720653a96a61951098070dbc6014de79bce0a8414e8dea9bcf379c14f8ea49d1b537c8e1447388de3a342398ddc88df11d42378ddaa1ff03a487f95b6accb067c2848142acc712342d384350975598600f8426acbf04248344a5b86ea296ab2ec051026d596e23795b70c5e1ea43d0844cacb3016409b55b788de56daab8c04f00fd559e1ec840aa81f41b49538011082d49d62b4856d12c1486e76880d89cbf04740c24ba9874e2ea272bcbdb0746308a62cc6bd18b138be1c694f2991b15c42b98c8c90b30dd442c491589ba503a443c375110d222e1ba888a906f154448a8565106d22d61b788b490e30dd44384e0d86ea2212476cde31079239e47385370a822412473c8e70a7623b246dc23729a9215e6cf86a92af520b641688571cae49d243cc84b10f23832460c2790122022c047808d012a38bc6fe844902ee2302420d21b1cbd20e641c85710ae615b446d8e8311d920e641c856f0ad220dc7418840922b15b42b38de31d06245293ac8672c8e218a46fc3fd2af9237693a88df0ac2237293ac5650ad62452474d56711d2159446d52298d52191a768c0cb2ae1)) (q (ReplayFast.packedGroup 6 0x37547f891c11baa087c07c81672ae201fc6ef8dd702ba007cb638dc706ba4b0c1a681a71bc229a421d8ddd26063f82923cff12d1e4afa636c46f1bc2491c6e784a918d94afeb5192bea6ab4bd46e6524781f2491c134807ea48f09a400e82e70482181c3008dd908de378289ad135028547062528c6ca153226c6ed4ff184e20f146e94c6d81f23fc46e681cb043e019c0d692471ba20b348e0824904e2374c1609355053a088c3a187472116401c854837d18da37642378de105d60364b47808d2cae21d46e481512d9531b603380f9248e37447f88dcd238209c46e982cd0396092410f81ad26aa088c3a1908b237618b4b388de10c5e376c8018507113617a40ae8dc718da459c6e451c180ce03e49238dd1059a06b47f88dcd0396087c0b3957100fe05746ef8dd70032007c01a8dc701b247ec1a5824d05d6374c16082231bc20a743a195ef14821cec21281f323820fc4522567185d64b0c253802b01b14d566e7834b257d476e1bf817c81df3784343848f01de17a416180d70a0e5b646e38061034e4a3c6e782e10c1a374490687c30cae18bc6ed935523b54a3e0d38061069a4a3c84490950e8a003c115528f8012002c94747618d0e03bc16182e705c6373c6e896812d0a373483387612ce15b66211912aa6ab09d429f85070a52371c2f4855b1b925b5c6e991d9010e0b0c9aa8ddd259a1c646e556d785860b6c16e8dcf1baa073c1a68c6ca6ab03bc6b54c6d84561c849334c4b8d0e4d5229fcde1092a124c6ec8ddb0a2e377cb128517201246f42ba858918da19546258c7b1a8614fc67b56d59b8e068c6e485e90a0e073cb6b8dd505ba374c1758de10d9a035c06780c90a5e108cb6a91671bb618bcb3d8dcd03aa00cc08e8818adaf0b0c0d3834d25d608aab6ac2750ce25892ae5c5e91bbe0b0c027805b1ace373407484412bda1be482f96d51ba20b846e7824f2b955b566e685e904ea57fc6e782db046a374c160829d04b22902b69c19f03425b466e383551ba953d61aa8155023253d2affc1cd059a093c1125055a0aa01d286bc0fb1ace00ec07f8dcb0206377406d80c3033e57fc6e790d709161234b678ddb1bb2090412395c304920d14283928500e1435e06d80fb1ace03fc6e595ff1b9e067c01d8087018a030c86b8dd92da209041238249068a01c440b86f9059e1c6c6ea8143069e0d5c2838e48a1af03fc6e580fb1ace067c043805f0206377406d80c5018210dc40195ed0a0e1be438186fd0f8a1ebcb3382d11baa378488e86e70d0a435c2ce56d18062031421356cf891612346ed8dd92386570aaffc19f059a3cea860c2c5053a4304854527385ce00b408e92730d5e53bc3668246a4e7041c017802d011a141c173806b0c16091c1a296cf02821c943cb915b1bb23ffc88e92732bfe18e46e98ddb0796565c6e5969123c15b3e0d9834f05ce07641ca82990c76493ca77818cad9b1c6cb66834506aa050c6e356cd8c023f12b65d2671b8d4ca60369328ad933cec6e75329ad920e5493584a5037647741ca808f23fe4ca44a0801b005e171ca8556c9aa2600bc8ff4a8188762a02981c50705aa5b2488b93031b995b263a390070696050a99ac24901fa44fc99a56c7809a4cd2b62c2491fe201fc6e6801f2d8609346e756c38c0e46dc21356c18bd21a4434056bf80ce03ec06c56bd886e10e46ee96b98b56377ab59c5e52d254b6e0818ddd01b603140608dd723ce45fc21e86f90e061e1c3d792db096e15442d08596ad63068416487c4a507374c12e81bd00de04140b980db12b2576c01a80051b9a15642f292831b9e07441318218a1cb439403c56af873639bab33c087059e4222058c14d00d20d1424496b71ace02c46ef96b32cce376424884952d5e376c6f08dcf01220ba406c566782a21224215806902a25adc05881732d6237746b385ff1bc2124c6ed80912cce461c11e8dce81635adc6b380b1017212240a883452d723774246848b091e37646ed8de12276570c6eb85e90c2645fc6e786f904aa417c11456b9ad6e359c05880b9091205440a6806920c6376424884951bb637842d596b9012216742cb8dcf0d96155c1a982e90d5e036492d86390c16131caf85063868a44ec73184251bae17a436783e1007a0d4c6e7825520c5599e0a896672d7312ac0a683452d723754b36806902be4784b578ddea1c70b1c1668dd321c63742b5dc49d0dce16ac2ce56b982a205340348489092212546ed8de101221b9c7ff859d0b565acab5bc15102ba5adc6ee966d1baa0d441ac96b91bb21254b3c82eb1bc15ae61f08fe0ad6f0544b5856b382a25acc0b980fd2d623772b5ad0031bb55ace8f096b1891a122c2478dd91bb637842ff95c2ad5f02c405c84890872124424a8ddb1bc2024406c82e505be37446e981cf04a65ab6111905500f159b61e38dcaa3af420c8eb55b780d6576c0388dcd006a074401e80332106375a8a3d66d228d4b5e0cf81611b8d451eb3580ed07aa122c03380fb22a6479c96b81a1033e06746ea8dc71b9205840468ddf1ffe451c6f087ab210a565c20c85070bd6423c1aa8dcea5af454c6eb80fb04e203b41ea80650916022496b8419210a1eac84495b70586416296bc4ab088e454c24091e701f609c42f48ff100fe2a046e6801d049a4b5c6e7566d885e59b2b55c1611bbd4ab66e992ad1b9e) (q (ReplayFast.packedGroup 6 0x4cac16b96daa23312a416982c30042009c01680e701b2446414c8dd1058a374c30096978cfa0c2c1205119804e0b0c01080e701b20b4c017801b005a0cbc88c8611048e19f4120868306160ec4b4b8dd28c23182c3085119805e009c010801b065e0b4c07384ed023e13a488c96dd873640541cb42d39b9e0b4c1668dd51ba20e2c6e780e705a637541668dd105aa3784373882aadb70e2c6ea56cba38600c421456c78c5e3742b40c3290ed650aaafbc48f092a124c6ee8dd91bb6024440255ef81d245fc6eb908300e610dc2208dd91bbe4b6430385150851578624782d721114b5e03180e904aa0d1c82487452cce06840d38dcb1b8e057c891d1231bbd42f616c90bc9983094c6604711894e039c16f96bf00321c42923cdcf1bb2072c93c8747200e1d1424a82d500c611bc6e593351bba03a4af08ddf02c24b5c6e390890696491aaf0c0e91b9e37640e592790e961ebc2378dcb2bde598c34391531ba5427616f909caa471d2c82f87970df2106400380768e9f49ac934431185a2548a13ec0e901ce17a49b18d67086e1d3c6e782db04ce485490c925304820c446e68dd1095212840e4829b007637846ed82d10c5e09f43a886fd04b601d23a7d3631ace17a424680e900ca039c2f58de109520b7c33e911d0c5a3754af090df01b2374404681cf0e9e3722af0c2d300d2371c0d38f3aa6c7039c23782711b96455c8a38ddb09424364b5f8dcf05be17ac6f05335893603f499a8ddf0b56134434a9354a66b03f424d83931bb2019c07391171b9a4ca46e9827122a6455c6eb80d921b20f4421882df1b9e378499a9594a54f4a9c20b43938726007c38893559ba64ca6237966e8727544c1c9926f8c0e373a511c0e705860b2c9b14393894a10942948dc70a42141ca8985e908de372c03380e7144637749aa80e90bf217fc40c8de105aa35ac94793291b92375412496c7011a0e4c08e807f2a160634061926ea6c75afc6e95329aa2617a425284250a0e14a46e3819f25d6375407492af1ad637449948dc8a6ab288c6ee848f26a94bae1a692eb2bed288e25284250a52288c9aad2c31bc14c0e8289260944711bc6e58dc7033e4c0a0d6c441087a377c8938dd681cf06ec6ea966d01ce37740748a231b9e066c23781ab035a359c6e393631ba903a607480ed2bc14ba612a86eaa15b3fcc6e640e781ce359c5118dcf25d2374c16390aca5d3034cb4050adadb606d46e481bb1baa288c6e7834d215a1c845118dcf01ce359c88b935481cf5b740738dc7035659b20d4c3c91b95039e5118dcf069a0b4c0cd80e70352372c0728f3a81cf288c6e7872320a209545118dcf069a066c069929b25d241240738dcd1ba2374c85ec2ad217950a637c8078944750a438d8a231baa5b2cb3656df81aa030426856cb835631b40d440eb81d6039caf0cdcb08de359a511ca23036e5b2c6e354298df25784a148d66abc3288c13382631ba63734830c0e72bb506a60d581a920c2371aa14ca2308de09948ecd66b1b9546ae2158dd8944706e4a1491d92bc237846e38a2301a646acb5dc60704815786af080c1003a01fca14d6bb2852371a944c03b1b99476606080d32511288e6ec834508de372c8ec8ddd14463fc46ea51d981da4764b6ec1bb1ba95b6e0dc8dc6abc3034caf056d9a852372ab65c2692d9545de37c871b22ed5b2ea1496bb835e372a8ecc19b05ae12540da8dc923b202148345061a0c23722b52c2ad062158d6a778424a85306f497bc13902d1207689d8dd68de320743e280052c6900560ec8dd1010e07446e682311b8e4bdc17381bb039217a403796a51bc2125437894291bb600546ee91e10206372c6e98259102d50a6062823b03b2076c17381bb0b965aeca1483c0ad77190cb0e46f19b9a371c0e480290046007406c849b094237746ed8015027701fc6b3401587aa019401d90cb0de21e3c09d8014ad4b18040ec8dd103a2373428380310052008cb518dd90a12377c2548fff0dce06ec86b92092d76041297bc1d91ba207446e6802900460b446f092f71ffd5a8e253842ca5ef0b446f082c51ba6180486b51af88de372c1aa83c71ba9004612484ab04d2099c13186011ace374c6e6803b235e376421b848d2d321be43a6878d0e361e1c00892ad2cdd00466e982e90cfa18b48dd8dd11f8a4bdc1a28ddb07aa565c22885510022371cb47c35525d900462838dd300d600448308ddf1b9206d4acc85970b5a04128d7c03b0c0212ac2538599235e375c316843d2d321be43a687872376374497b8ddb08e6122c1e9844ca35f0ba4253867c84d709a4b6142279fe2375424682271b9e0b9c2f4826b04d246ba135c46f2d1e372a113c46f1b96019c11385eb1bc2451c6ed826b2d1f03ecb35426b81223ffa113c1cb08de372c076819f00ce089c3a39007027a09ac1e591d905aa374c0468de101f63ffab40c271217d288e1739157144559c67f88dd50492093412b91571b9e374c17380fb27ca01fc00e82410bd25a94ae3d1531bae0f441a282e72cf203ec2378dcb22ae067c0339147085e376c20c8793200e04f48ec95c7061a06d42508300a57f1d1c3a290072112491e004813c9fe311bcb364c6d8692371a008c509002111be07c8ff11bb211bc6368de11baa491c6e9827123830b7c85b4ff181f23fc46e782692d86007c03f4ff1a382) (ReplayFast.packedGroup 6 0x47ec1738de11ace374c6e782530782376498984392d4d0f06294860308590996017855304ca44ac6ec43ab8a523f82132c3c11bc2402c013802101ce154c06c80db075637541328dcf022e372405785eb092a1df46e5819d0fd51df606d846f23c21b8eb4893131acd0f0680580270042039c2a980d901b60eac6ea82651b9e018c08b8dc9010a046c08c80af005e446492d862d2976376c8ed86e30efa1abc31d83c11ba20d140a981cf20921d0c3a2908b0f42422413f817920b11b8e07383ab0dc637528edc0e70232046c1d58dd524b652ec6ed85e90c12476c6ec54bb8c721b8c357525ba232154c1d58dd5023604642fb9516a3b7402c013802101ce154c06c80db075637541328dcf022e372405784910fd606746e5846f23c25a443758d668fd702143f595c1068a59a288cc3ab0dce375282cc62d0b8e1144b5183d51bb1402e2a9811b023200bc80588191bb1402e01380e70aa609946e7900b1bc25a146e996bf0e59402e08c811b0aa609946e785f70756375437386810d2209446e946e38dc60d641e0455384ca373c2a984a51bb2402cb54472d84aa359a2a9c5530cab12946ec4553893637741328dcf0caa154c6e896a9039e49e42f5874b0f2e1cb41ea96888cab03a432a500bad0a374c12a95111acd154e24482651b9e045c6e480af0aa606746e584a9094a126c2378de11bb237746b385eb2d224ba22a9c489018a0eac6ea82651b9e018c08b8dc9010a02bc38a908920a21f0c84284a91bc2154c24f84971bb237742f5872d002649e412496851ba6402c31690590cad402e016838b05311cb624484190fde10d4b558d668aa7045c6e48085015e12241328dcf00c612a46f09089210a0eac6ea8ddb094a37642f583d508320524b3443ab875612a41d5811b023217dc013802101ce0364805872d07561d1c08b8dc9034a09946e7811b0232041c017802d0efa154c6ed925b24fe40046e8855123b5154e01783ab20fa37643a381171b92021405781a504ca373c03181190236009c01080e701b21df438b87a520161cb4083802d07aa446493f8dd106fe154c0be511980c6039c31684510aa252ec357863b223152ee370852b0b3d496e031862d0c7a4466a5d8dd08efb039c83e8dd9091a37743be84911bb51df63be84c70992519492d86610d5e14ac2ce507d8a525a8a805c3ab0e8e045c6e481a504ca373c03180850236046405780bb201612342458dd91bb614a430495c2a0170eac08b8dc9034a021405782651b9e018c3a380bb004e0084073848901b237748f090e91b960f246e9477d8cfa1a0431c87538dc21aba3a3c021004e039c06d80e901b212746ee43ab8042009c07383ab0e27036c07480d90cab126c6ee43ab9bc2045c6e481a504ca373c0318085015e0eac32a87152112414484287470a0e14a46ec85eb083e004c389474784ca373c03181171b92021405781a50caa1c54828802f085237642f583471e624bd4b4282551b9a374c7f98d668cab046408b8495092637646ed900b2b850eae6f082651b9e018c08b802f0bd2195436686c70d9e0eac3a3848f092a37747f08dd88e8f18b42f48de11b92069404280af0e2a02ec3e1872d0cba58440d2810701ce167c2a883a502f90eae08b8dc904ca373c08c80af005a49fc6e88347075519566f081171b9206941328dcf00c6021408d8119015e041c017802d0d5e171c93f8dd1039e0dfc32a827f0c5e376c3a380bb0e5a05f42a890008e8f046408b802f091e12546ee8dd920163f8232ac085015e041c3a9908b0e5a1c3c0be8495092615446ec90091bb50eae0d283a100c6021413a837f24c20e5c5d687470e8a1df48448655075509960a482648c2b09a46b3860d84ce59d2132c11b023200b412382651bb20b3e30686150d5d099608d8119005a091c3088de1047e09941348d6709363774167967484cb00b411f94ef004e008407380d901b6046c08c802d048e18446f0849500ca08fc12481171b9202140578265208e00ec169c2631b990996013802101ce03640ce8dcb23c247dcb3a40af858609946f0802d05a602bc3008246815f09946f082d30c020cac1a282651bc2446416980af058600b4120824904ce374c16282c91ba2375431d835506ae1abc6e3811f1b9241f4a77c2691acd41f683e803b24163732132d11905a60b0c016864b0596374c13291831447099c12042658596374c16982c3005a0994167c267047d099688c82d11ba218fc1658dd305ae37541678dd905a602e405a80af0586041c016834506560d541ab86af1b8e13b408f8dc904ca17a411b8a231ace4cd4ae38ddc9447460409e8dd7200e3f8c97386ff1bba373421b95ec84cb090490a824904ca37346b3803b20f90b3e88c82d3059e376c8ef8de105ae288c6ea51df805e00b48ef86130c720caca774a23804e0b0c01080e7059e376c24f80d922320b4c017801b005a0b441658a231ba2374c31f91fb2c6a091c11f8615060a0a449ae94f502d158d61678ddb093e44641688dd10c7e00bc1959634859f446416984472db60cac1678dd506aa5b846f082cb1ba64b6432056e19b8e00bc30996a309d249cc09042cf86564464169802f05ae0b3c6f08dd10c2618eca77d4ef2d4543be010802701fa43bab6dc44722320b4c161802d048e477c8c1511985a644646f082d11ba2))))) (q (q (q (ReplayFast.packedGroup 6 0x37841e180bb1b92047c08e81411bb200b437286af0bf6183630682408e1f12a437392088e1b1284b1d46158282376421b80bb1b9200bc07380890002376c03984a10ab61194381859708da1ebc2d084b68897018483487170e1a0d143cb8007048e17a43f743c38e2602ec6e481411bb2018c6e38061015e041c0178021004e00b40738ddd230e126c6e580d9033e03f46b383c30a0e14246ef85ab0b2e15442ad8ddb01120f54387870d0f4200f401d844b1bae37342369170878702ec6e481411bb2018c6e380af020e41b43c880890866376c6eb855b1fc50f06057810720d904ee05d8dc9005e00b404380891ba204ec6ed43938c7a39ba0bec5eb2d0a045a09dc4a30c7a0a640c1846a822f4664adf841e81770e4c6ea80270c2a374c08b802101ce0f0406c813b1bc202ec6e78063028237646e386e702fa1234b3c91e11ace372c8a187f882fb04ec6f083931baa1b9c01386151ba6045c01080e701d60f0406c80631b8e068c042817500c202bc083802f00361c3c3948747068a0f0c1be832f02fa04842a884e9293d1d1e30a8dd301d620621c9c6151ba602ec6e780631b8e0d341c946158276378405d8dcf00c6371c0d180af004e039c16f874707825afc79d8d66878304ecb544393822e03ac05d8dcf103205046ec80631b8e008401380e70912123406c8ddd01fa47846b392b91b95045e075813b1bc202ec6e7806302ea55b46e381a3028237640578107005e039c06b82eb05ca37546e8834d06fe045c40c817d092212342a88ddb1bba11ac33a859f213613a484c413b8176373c0318dc7034602140a08dd9015e17ac24a813b0726374c07583c118da359c1a687eb1ba90e4e09d80d70282376405d8dcf0bd6018c6e381a3020e039c16c82dd1ba23754b6b837f069a141c284880f18da377c3a180e90e523774968817c82771c4c0318dc70176373c1a58c6c817700b409d80bb01d6374c16d8a2281773cc40318dc701760b9c1c98dd4817702ec6f0808500c6371c0d180af02ea04ec79881411bb2041c01680e7048e09041a2832b0c2a42540908ddd0a0e14242768ddf0936402e2d58596817702140318dc7034602bc030813b1e6202ec8038107005a0ba4123834502793cc60a08dd90042009c0738495091a37846ee82e92b0e43a48ec413b82ea05046ec80630042009c01680e702760b9c3898f31047e0d14195812109da13a440c8489092a03646f08feb8dce527a798cf311ba604ec173871300c6371c0d180850282376403080af0c023784134849504c6359c3e28dcd0df2576a798c02d1e62099c8524f31810a018c6e381a3015e04ec1738713028237647988ddd091a041c1a290689e6304ec1738267217d1c4e010802701ce1c4a09dc06302ea55b4016813b01d6374c13390a506560d8209dcdd50c02378409d8c6d8282376424a881980c6371c04281a3100b041c05790688727068c0428061015e041c05d9007027604f20a0c14100c6371c1c982648fd70b741718dd31ba203ac12992ae8727181c1c9477d80c6371c010802701ce1df21c9c02f0726109a3bed14d0206375486c834d1b9d1cbe3428687223a37822a9c03d01d243fc25c8ddb08da3faa1d5c3951ba10e4e0a0834500c6371c01680d7048e09961a58dce828312940318dc7015e00bc00d80e7084a109c28385e904ca37740a08d6708de43bc07e8dcb00fe067c1248235226a373a0a0c3931ba603ac01784270bd210940578141200e440c937439384ca37740178427084a008401380e70756040c84e90df0a7d099601784270bd2109405780e90a2e377c1c98d670aa605042208dd30e46401c13290510dfe373c03980050455154e01784250a2e377c05781410e46401c82884410dfe1cac2a98dce8e5703ac8bf8721ab3e375a132c027005a039c1d582db21b22014afb82651bb9154e1298cc1000a088a0a0c0631b8e041c28381408757018c6e38107005e0eac16d82dd05b2373c6ea8dd1084a109c28385e924ba1c8493043ab80c6371c0578107005e008401380e701b2036c07f8dcb033e41a40428dc9023a047c40c4265891637846ed861323be5a5a09dc06318d90466123842d068a141c93341178e5e1d543958745039e0d3413d82f50445018e017813b1bc20464031907d1bb1018e132813b1bc20b7c6e982e91b9e09441758dd505ca37448a88265027637841748dcf00c6045c6e482eb1baa0b946e8837f039e0b7c6e980eb0aa6035c04280af020e00bc3a1874521161ca4844827f02fa124431683aa823304ec6f0811b023217da09dc2650276374c16e82d905b637546e88dcf0efa1d0c3f585e9068e49823f5c77d0e86099409d8dd305b6373c16e8dd505b237443f58dd9068e203a3f5c26501ae44423bec1171b92099409d8dd305ba375416c8dd106fe0b6c6e781cf0aa6035c0578107005e422c394827f02fa18b431783ab8aa211ac6ed413b84ca04ec6e782e725d904ee13280c300360eac124825302750f0607585eb25565a0c6e643ab805e0f0424784951bba0eac6ec43c180c603ac2a98265022e3724042811b023202bc017871520a20f046ea8553022e3724042826501ae00bc8958dd90bd63cc21e0c0d705c637440e79279078237622a9c26501ae030c08b8dc902360464057802f0042009c056819d034a372c6ea8fff08de) (ReplayFast.packedGroup 6 0x50c0d38dd480eb41c46ef844101d200c41e783d707be375c6ed848b00ea092490c94db1ba23784343965a80eb0f5c6eb803d07be376c8388ddf08821294074807521fe1a1c6f082e9089518fe31f8267260d18fe90a8dcd007603fc6e581031bba017c06d80c32da6096c03882670dfa090490c96cf1ba2599c86b96d08c73018c07385070a12371c1aa81548c2b094c07590968c2317fc6f0460d9bae00f422082530e5e43fc85445fd9b8e069c86a444b8e061ebc37c8787091616646eb91e7007a43fc1e990ed089a1a14ac88de0878717042f343c180760b2c075931300ea373c37c806b0e9a039c16591bb26263744acc8dce831b0ba43009252828b47848ec407780ee374c255814523c259ba0a2cdd30d1e1274073818d0786518406c808f1ba20f046e78601028a19f21e0c2511bbe0f0c075868f093a112c82f86f90796372c23783c08897419c82485e9068e0d2c33e8dd51b8e05148ac43c385d64bb21e0cd6700f210fc21c8dd71bb20f5c961418d8d1e12742688dd30b6259ba057d1051acd01de347849d020606342f493350c0217fc6b38dcf1bb2133c26896b904aa10e40578dd708ee376c24883d50832548c3cb90670e06374403b90bd251102be01e83d101ce095495980771b8e1be4034878d015e02b420c418d893a040c347818d0b5613420ccc26724a50636a30868f0d26039c0578145ac8e188209dc2db0276376412085e901ce18046f095f7230203a40a0d0bf1bb904ee16d96ba823f47fc6e440bb831a3722057c103213902b60318029003200ac0488ddb092237642ff927680c7039c0138021005e018c6e381411bb202ec6e4811d023e02b42448495092212346f08ddb1bba156c23584650c721abc3708fe512ae372ca4b82e905be0bac6e78dd31baa4cd495c8d66815b02ec6e480631b8e02bc0838021004e039c0cc80ad028a378409d84a901b20f046ee91e121f6372c9668dd2878302b40a28de102761c4c0cc80631b8e02bc08383c10786372a1e0c44b015a1c4c0a08dd908de5a446b390e5028237641e08dcf2d22009c01081451bc231a46e9844b08de359c98085e900c6371c0578061033202b4389813b223e12a405d8dc9005e565c20b8ddb0026156c3d48464889705146f083c11b9e0084013844b1b9611bc6348d6704a6374a225c0ad028a378409d87130332018c6e380af020e0f0e0cf906c828b02b43898199017637240a08dd900c6371c05781070042009c07381451ba643ec6ee83c31b96067c4018d672d7e12846ed808920d90f0e1e18249015a008405d8dc9028a374c87d8ddd03320f046e780af028237642f5802708de47dc07f96911ace1284a978315240a093c6ed86850f2a37343e182ad2d8e195a1e1c0ad004202ec6e481451ba643ec6ee81411bb20f046e785eb0e2606640318dc7015e045c0cf8dcb08de1b8a0a2c1411bb20f046e785eb015a1c4c0cc80631b8e02bc01080272d0a045c0cf8dcb08de461c6b3967f1bb902b60cc83c11b9e05046ec80631b8e02bc1e180ad089637842f5928f1baa0b741718dd31ba25a143b090671bba1d2c3cb92070bfa376c7f18dd6815b035c0cc83c11b9e05046ec80631b8e041c05680e901d637746e9877d05be0b640a28de11ba21c8c2f59302889706641e08dcf00c6371c057810705d60b946ea8dd1034e0d3487343c383320f046e780bb1b92018c6e380af020e156c6ed80890786112c6f082eb1baa069c869444b878602ec6e4855b1bb615440cc83c11b9e05046ec80631b8e02bc2f5928f21c2375431782e31ba10f0e06b819900c6371c08380ad01d203ac6ee8dd30efa0b7c16c81451bc2374438e87a1089506661e08dcf028237640318dc701ce141c2848ddf033203a407587131bba374c06b85ab0efa0b7c16c85971bc237442f59261253e112a0ccc1411bb2018c6e385091bbe141c1e08dcf017637240578021004e06640cf81a71b963754237870f1ace37841e191871bba5a4412a9312878716b406193208333018c6e383c11b9e0d2c0318dc70a0e02bc08383c30332378409d906883330f0c0318dc7015e041c83481411bb20f046e785eb0c9602ec6e4802f0042009c0738087011206646e88ddb0942156c23580d9293e18fc9b743c38782373c05d8dc90282376401780e701ae0f0c04380891ba2376c172855b08d637842cf863f0bd64dbc0cc43c380c620146e343c187860b6c6e982e71baa0f040d4444b817637240a08dd90aa2156c40a8dda87830f0c1708dd1010e02bc16d8dd301d6018c6e3806105ce37540d387170f4a0ba46f080d7017637240a08dd90782141c2848ddf0b5a1c347fd8ddb0aa220521e0c3c305b6374c07580631b8e0b9c6ea81a705c2374404383c0878702ec6e4811f023a018c6e380af020e0084013802d01ce1c4c22583c31bc2184409d84a9048e03641a29095034e375437392730e8e527a1e1c44b07861c4c0a08dd900c6371c083802d0c2a359c21b860d0bd210743c98797200e1c0c3949695047d1ca60a08dd9086e092403c460d8c2a359c0a08dd9005a1832225c44b1ace185605d8dc9023e00bc00d8021004e00b4134823f048217eca85444b828237640318dc70a12377c28383c30e2602ec6e480af020e00b407386150896067c0d38dcb1baa16b438787290b2a1d1e0c183be8e53)) (q (ReplayFast.packedGroup 6 0x3ec6b3827d006a001c01e803b0fde375c6e687950bca07443b2821705360bf20a0c0fb1ace1be43c6867a802304646ec80e905de03ec6b380e72416373401d825904fa1c043b296a100225aa492940118232376407482ef2416373407d8d6704b200ec13e87010eca5a846f080eb00221a140c681411ba106361628242828301ac07482ef01f6359c07395992cd64ab46e5411981f6359c303807481d3374c0c680e91b9e0b6c303811881d303ec6b3825504f637746e9818d00da050407d8d6701ce03a46e682d51ba2419c3a1905f21161be416c82ad1bb6024406c82df05ba37846ea848f25ad0ab60748dcd05aa37446e9814120ce1d0c845905f0df20b64156827b1bba063403680fb1ace039c223848b25ae375416e80d910ca17e42ff86491bc218bc43342d9839e0ab46e9818d01ae127c2538ddb1bc242ec18842d5855a09ec6ee8dd3031a01b407d8d6701ce437c38b92e7093e1a146eb8ddb007a10f487f40e984f637746e9818d00da050407d8d6701ce03a2156c27b1bba374c0c6806d028203ec6b380e7049209b41338dcd1b9e03a607486f920be57fc93d8dd11bc2129c86f40e981f6359c074907884f7374c0c6806d028203ec6b380e700ee1a5424c8de121be374416882ad1b9e073c13d824904da08946e6905f00761be44ac8ff71b9509ee073818d09320ab46e7806d21be37440e7869500ee37840a08315061e0b7414d8dd505aa1d0c845831104f6376c6e4889b2c4a459a16ac0fb0dc6359a156c26705b6181c929418d831a1a541568dcf04ce5712156c18d0d2a11cc6ec80fb1ace0ab46ed82cd1bae10cc6ec8473031a1a541568ddb059a375c1e880771bc2189416a42cd88ee133a156cdd9031a01dc6f084950d2a11cc0a080fb1ace0f5415680e51b960b3420c878f05aa422c1248315061e0b6414d8dd1039e0c4216ac495200a56540e78dcd217a3742166c0fb1ace10e426885b11bbd0ab60c680771bc20b546ec84950d2a11cc0a080fb1ace189437596bd09a106362398dd9028203ec6b380e71bba03a421b848d059a376c86590850f5606346e8808f21b2373c15686850d2212e46f091e705aa1c34973824f1b99063613a82cd1bb6376407d8d671bba10dc23980e70e26373c13392d9031a436432492d31bc11c4e0a080fb1ace432c3ca90510dc7095483342cd9bb2377424680fb1ace10dc07484730282039c04890d91b9e1c4c15682cd1ba10ab60a080fb1ace039c16c90df06260c5403482ad0492371c6e6834b0dc50b3616692e88e2f0b64b52471388e6039c04890d91b9e37746ec80fb1ace1a446f082d504aa1c3607d8d6701d259f2312c0fb0e5911ce0a08dd908e654bc14d814108e6122406b91c1062a378434282af057237446e681cd0eae18bcb44447381ae034406580fb1ace039c124826d04ce37346e7803b0952378493d905f0df209f48748ddc84fb10dcb4c41418282373c2398dd90bd6378403b869104fa3772239c5e908e637748f88fe911361212239c4a50c490f4e255843d08e643fc1e996990c9a1be43c3844c8c4b03ec6b3862504da373401d81411b9e09242f480e70b32375c21e96990df2417cac78dd505ba1c32312c1411b9e17a48e08de10bd6376444d86251bba47c47f484848c4b189416c82af0619189607491c11bc205046e785eb1bb217a444d8ddb01f6359c6e886252422375a312c62f0956124c01e843d08e60f4c3c5965b0ba61892388c1f30e7e1c02386c06d01b200ac213414184ce0b6c0a085e904ce48646e880e70e22378416d92530e1a376407d8d6725b210dc25086471bb618bc07d8d67242a3734133825b15151c4613382db216d1c3616d81188dc758e401d90548d2740cc120446fa9ea3752225c5291b8d090e14e82fc844f01fc8db966081f711bc6e580fb04e259aa006c48d033e10d42848227001a503a113c435048503ee9aa846f1b96455c99a8ddd01d2112c6e3819f00c203ec3498de1091e3fcc03f8dcd003e05b41138dd92d86373c1a582d5257e4bd2113d3351bba112c6e38411044e59c49234693a66a37742378dcb01ce1c443868dd9228e376a225c6930dc6039c9948dd304e2454c07d915708961c346f0851b094214a46ef969d2159112e371846f1b96376c8a38dd90a3e112c6ef470d89460b7cb5f46e380c6039c0aa870d1bba11bc3718dd91b96451c6ed87132652374c8d78dcf22a6375c07d809101d25adc9b184a105c25444b5f82c323311c4e6e5819d0fd11c36371806301ce05540b08ddf08de372cb3580771bc2445c6e69153235e5a6a371c1611bbe400c2258693a66a3772225cddb09564ca46e9827122a603ec6eb848123ce5b14540442d830a3722121c19f0a124a9a113c1611b8e090c842822726a90b86246842f2199089e246915301f63fcc9f28dd71b9a0d1421783d12ce2089c20c424382c2371c134846f1b96451c6ed809100ca039c17093291ba65afc07d93e5236e17a47f895c71ba906666ec8dcf09523784b3f93291acd046613396cb2d7501d607384a500ea0b6c31f819880eb41c46ef8441094a017c6e98075085a141c29491c31b8e1cac37c87030dfa1c6c3d7824304920b841238119068a37240a180b7034e375439785530e410b8607482e705c20ba46ea8dd11bc2069c04395e08487090c120834505ce) (q (ReplayFast.packedGroup 6 0x42246ea930b034a10b2057c0ad1ba60b1c07d8d6704a600446ec806301ce05540588345000e036c8c086eb04525a1c6eb843720be02cc8f086f92506372a056c0111bb2018c073815501620d1400380db01f6359c0818ddd086e00d46ea83551b9e095403c86f920be462400380c5018617ac6f086e72d8100d600380ff2cd9004603180e702aa02c400380c501f6359c008815f227600d408292db2d6900d603180e702aa001c06d80c5017e03ec6b3810320c6374c7f08e6321c60b242e486cf08de373a008c00701f600448f081728023001c07d8011006a374a008c0111bc203ec25580e7000e03141778105038a167437392ec8023377c0568dd305960042056c0fb000e00d607f8172802303ec6b384410956018c07381550162001c06d80c505de1a1c08281c504ba01e437c879f0b3a1b5c36583c50cb637542f483511c91001e0038dd9094a001c6ec80fb1ace00446e780af006a371c0d38dd501ce01b48ee8dd101d61be482f9164806b02ec01a8ddd015a001c6ec806d01d200446e782c701f6359c129806301ce05541a280eb0df2417c82482230452374400285e9011e570c88d80d91bb6375c17283d31bc103ae05d80351bba001c6ec80fb1ace03a40088dcf04a601dc40e40bb806a37740038dd900da03ec6b380e90022373c12980eb01ce02ec6ea91dd1ba204642f4906720be1be40cc851f2245066607d8d6701d200446e78253006a377407380071bb201b405d8dd523ba374408c85e920ce417c37c80771bae02bc6e381a31b920234290851701b2572cb6a41198176375401a8ddd000e376407d8d6701d200446e785171bbe166430640ef8a52376205dc0af000e37640d3844a815f00d46ee80ad000e376403680e90022373c16380fb1ace094c07580e7015e374405d8dd7007a10f403b90c70df20224005905f1bb6088c24f91dd068e375205dc0071bb20f5c0578dd1011e00d46ee80071bb201b407480e70176109c8ee80d9084a375417280ee8177001c32a40af806a377405680071bb203a40088dcf058e03ec6b3825301d6017c0738087039e4abc90690890bd21d543e186fd00ee375c1eb889b22b6109c6ed8de101ae18bc343827f0cb20e948618dd480ef00f421e9698806b01dc0038dd901f6359c07480111b9e094c07580bb0bd23fa46eb803d006a41ac3d14035800e376424c80bb0bd2109c1e78e63006a376c6f080e700da046405791dd1ba218bc056844d08da44a429485af253105f60cf8dca817700d46ed8de1000e376424c80e700da046405791dd1ba218bc0088dcf039e02b407482c701f6359c129806320ce1d0c3a5908b0f421dfc13f865706fa1a14267846d089e15440bc80ba823300d46ed8089023203a40088dcf058e03ac01a8ddb011203ec6b3805f015a001c6ec82530bd23fa46eb803d208d046605680e90022373c16380fb1ace094c075805f0de102be6ea849901ce069c0d08dc71b9644cc2948ff70b5e40d42ce4035800e376444d85e90022001c6ec80e9006a37540568dcf058e03ac8018507251e112a01ac0071bb2126403680fb1ace03a40088dcf04a6039c8ee8dd1113617a401a90671bae417c01e86f9198210fcb0f8dde815b001c6ec80ad015e378424990a8815f039c0038dd900da02b46f084931bb6122407480111b9e0b1c07580fb1ace094c05785fd1baa477429f9002815b03a40088dcf058e03ac07d8d6704a602bc2fe8dd5000e376403680ad1ffd02be0038dd900c6039c058852902a9001e03180e7000e02dc057817d0a0e02c40aa40078022373c08c8ddd028203a416380fb1ace094c075806301ce1bac21c8ddf000e0d140cc8dc70a3605520ccc00700220992003c0111b9e04646ee814101f6359c0748253058e08a482f86f90e961dfc3cb819901d601dc6f086eb0866375c21c8ddf22ba01c46e680070ab2107c6e5850709363fdc90486850dae196a0ccc0111b9e04646ee814101d20b1c07d8d6704a603ac03180e7015e05f42838155068a5a1a0a0c5eb028105f60be84910332376a0bec1191bba03a40088dcf058e03ac0be8140833304646ee849b01f6359c0cc84332d7a59cc26641998232377407480111b9e0b1c07d8d6704a603ac989814180ee3782057c0e90022373c07d80ae8233104407480111b9e0b1c07d8d6704a603ac073967f033210dc2468de10232374404782e501b201a46e3824310520502121c1a704f6375208cc0111b9e03ec6b380e904a60b1c24680eb086e1bac2f4967f1bc210440cc81cf02323754175824304f6371c8ac808d012237246ed83d50dce545c30a862d0ea21e8c13f817908a109ee17580e70346372404692bb01b1090e0088dcf010e123407d8d67086e03a4163825301d6050602f8140823300446e781cf023105063e29428823303ec6b3843701d200446e782c704a603acb568011068e373a008c01105ce37541e280e8806b0b34a93944a802301ac07480fb1ace039c0088ddd20ea376c08c8dd904ba00d208cc0111bba01ac073849901b200ac3039160806b00446ee806b01d2039c223849b2b3203646e880771bc218bc01a80771bc2126c07480fb1ace1344b5e83c105a6217a01ac0771ba203ac34290770c8a37341318866802303a417780fb1ace04646ec80110bd218046f0967505961a1c0a0825d01d6) (ReplayFast.packedGroup 6 0x111c66740b3863607b41c38279261a065419d40b189ba584a056c64d0d1101e613c960280ef1f2c2dc8e65066a1ffa03ad24307ee01ce01985cf051e018e22e864680bf028c06180f720220a4a01ed64f0ae24f6201ac47f002b1214009c0f70145004635586a306bd002e17591f8800f19e434084a30c8d000e22b91828003002c6e380fb25ee000405c800701f6359c07f8dd3058e0b246e78dd50026004412c80031b99004e000800701fe374c1648dd5058a37441658de1058e373c05a80131bb2005437c96cd0a0e18e43878dde802b01dc003401380020b246ea82c51ba20b2c6f082c71b9e02d400380db018a02f407d8d6700c6184c7e9834f06ae392428395b72d9a1be2000c00b1b8e001c06d80fb1ace000405b80150026478200ac00b1b8e03ecb6c4013ad92004c6ec80fb1ace123c6f0861300e9004e0058dc7000e03ec24691e12db1000e00380c303a2092412086cf017e02f407d8d6700c60d3c8eb825d1bae04ec6e94001800e02fc05e80fb1ace018c00080131b9e000c1248011069e0d5c12e825b1ba637340e880af0276375a008c2490016371c00380db018603ec6b3823f048a410c6e682591ba6040c07f86071bba372c6ec80151005000e0058dc7000605f400180790e021d9437c878d0e9a002c6e381a31b9200040098dcf007a00446e9800700c6478401a834f06ae017c6ec80731b9a02b48ff8dd0815b001c06d91bb031a18b43428687237e3782039c00723c2002c6e380c3017e02f407d8d6700c607440578dd7087a0b841e8959b0bd2105c6ef82410a0e59d43878de080bf001c8f0800b1b8e068c6e480fb1ace01d48bd82ce806b001c00180790df21d340058dc70346372400080131b9e00f40088dd30186039c4a08dd1006a37341319042806b073486040038002004c6e7803d0016371c00380db01f6359c02f9047000600ec8348dcd068a00d201ec063010e021408f8dd08027002c6e38625002637340e5803d0df2417c1a58222807b004c6e680fb1ace00ec312800701b601c2009c0131ba61894000800b1b8e001c06180fb1ace039c01e80730346067c6e48dcb23c201e437c870320be1ebc0568dd92cfe378486286e7068a0efc82483aa815b001c0058dc7033e372c8f081a31b92189400080c5017e02f407d8d6700c645ec05680b11bae154c34386110e5d02c602d83d7006607240ea82250a4e17a488d40ad800e002c6e3819f1b96478407d81ad1acd01e6003800b1b8e067c6e58077a3c2036c07d8d6722fe01e46eb9691088237648938dde80e7004c6e986250016371c00380db018a03ec6b3805f0f8a422482392b10df21d14002850700f2089420a85e9235500f60058dc7000e036c07d8d67010e02140598dd11b924b2c3a440138016371c00380db01f6359c07f8dcb033e3cea008c00b1b8e001c07f8dcb033e040c6ee80db018a03ec6b3805f0f8a411c37c8003007a01e48368dd7086e141c89d8dd88003002c6e3800701b6031407d8d6700be37540d380011ba6040c6ee80111b9e0d348ae80131b9900460058dc701f6359c00380011ba603fc6e580111baa036c12f8dcd007601cc40b8071001245da039c0fb1ace097c6e6803b000e18fc0058dc7020637740d380db00be092485295c903b6374430296670dfa57ba000c01101f6359c000825904a601dc6e681d11b9d000600380db01f6359c0058dc71baa069c000929b1b9d000600880fb1ace000401d8dcd006b074400380c3015900060058dc71baa069c07d8d6700be001c06d9047002237540058dc7010e00040048dd1006a37340e9807722ee01ca03bc007018603ec6b3824904a608fc6e74073800e036c07d80711acd00d66ea80fb1ace00240058dc7034e001c06d8349016100466ea80111b9e00d40398dd700c6021c6e881d90112376c00380bf2b4e373400483450016371c0d380db01f6359c03b8dd3016304f482b95da80ef002c00380fb01fe05a2039c035001200041a2800b1b8e069c00380db01f6359c03b8dd30206377421e921700e501de01a80090016371c0d3800700ee47840d44077868a002c6e3902d01f6359c37c825d00ed00d60058dc7034e03ec6b38345006a1bbc6e940af83a2475a009c0130f8a422483486f90e8a000c007917f00e608ac6eb84370bd216646ec4013800e040c6ee800b1b8e036c07d8d67010e00246e8813d25ce401c6eb86ff22fd0046005821f06b9002e0058151000e004407f80fb00c645ba008c00b01de374c0088dcf058e03ec6b382530016141c05786f90f1a417c05880bb02820894009841a8177002c28380af0df21e340588dd30022373c16380fb1ace001c06d82532626378482f8ddd091a105c0098223068a0d1c8628dd48163002c07d8d670872146c6ef40af81f6359c6e980111b9e094c00380db00f210dc0a240118016001c061815100223764292852d2066181c1234011801605446e9800701b6030c07d8d6700221be4aed8dcd03a202b6131823e80231e3400581510016141c00380c301f6018c291852b22de40cc8f09691048e12342f4841c8017018c0738155015a374c005968f1b9d002e0568dd30022376403180e702aa02c41a2800701b6031407d8d6700be087c12982c7015e17ac0a08de11bba041421b81c500f2185437c905f0446167400586e70d96)))) (q (q (ReplayFast.packedGroup 6 0x92c2094747865653da3a2c6b31a291d0e2d0947e8e7f170ca20472f865250aa2aec55d272500e67408ebb00723d62396d00325ba120a253c6410c8e129c987472ba6f24e620e0c0572045037e06f81c085b70b6c8fb413f834604fa394c55b20011c3e35290b281d703ac64d8439086a10c46dd40eb81d61c3c21f843b1b7d1c3e7d484411b7103ae0758faa8e0704cc91346ff829205a2375c4d5268603ea371c79705c10ef61de8b868d3f08ec0f143bd877a2e8234dc5b50bad1666aec914109fd0ef637f854d132e0ef4098875d0e550ef62cc8b710d361534375836f164e19540d7870317461b8c5cf889f1142055c3ae84ff221a3f2c1de80d709525a041178b9929a61a7c56783be8b330dbc59386550a9a1c0c44f88a10afa137416685992c191bae1b78b270caa1c0c5d186e3173e2cf429e881b207a0e84328835d046e2e6234dc54d0dd604ac098872902e206e41b78b272b720dbc593870317461b8c5cf889f114216cc24d859f09be2344a25869b0abe500c38792e28e57159c5bd47298dd604c42a6872b0e524c92395cfe70b651ca639486eb02b215343818b3d1746227c450872b0a7a2dc436884dd0a5e0b342ccc59909f91cae40d83a12992099c1ae47298a9a126c2d946eb8a9a1c0c5d186e3173e227c450875d2456141427f817302da2dc41ed84e3009e06e4aec80330b3e0ef4254876b17321944375903c8e4348dc36a471786be0d840d8c1b12db91c0e2bc87028e27400c23f470f97321a7c567470d8366062237fcb610ae2265a37ec055219d1b8e37184c3169e15cc4cb46e3967a1b8c5d0853d0dfd1b8e37e86971742227c45086e310161f2c32a861f060e18745c88b3d173216dc9248b4f0bae0fac1f895fd090e2d84250961d0a0641149e446fd8dfa1bfe3868b708dfb192c5d086ff207a1bf45d1470d8aea1c0e5bd8567132d1bfe3758ba08dfb227c45085790afe1614333866b16f62dc45cc84db01762e8429886e31a922cf2378c5b70bd91bbe04f8af08dd714f459e46e3a3622e8c2bf930916e103ae0758fb88dbf137c9de91208d3f0be432887f726c91a6e356832706520614ab546998b6640e40b5467b880a196620580550905195e2ec876d0a5919569a9837506f2297a31fcb2906d20dd460646398c7235743298d608c73193c3288d5a8c4b2cb4a4246159abe35943268d628c2711641fc84848c23163406c460d8cda460a305d6af058118162db93652b524a1a2fec6470c820b9434045f99a7e1a222acc08720b9154e02c88c28897112c6f38de88aa30fac4f483fd2496289a29fc28f03c514b618d833a8a530d841b182e70d251486173824689131944244451f863e51c228dc32721b5145e0a8903b0326537caa9450b83da1f2c3b4869f0bb112e603186a90e61127e1f58c1a89330e94850448b8c1e191a244c7f70dbd11ce26f845d2c2a140a237c45d2c29017e2e080630786490c0e98053056a017a228c6012b75113e360850b0be506a625081a8889b48bc761444b8126379c75182a31d4d10b61f0842488370b9c8a7441980b244f220bc05522791046848924a87a706dc17383b88783125c23243ab817a031c0e3438784f2516a08ac11527010e0e29e841527ba40ba1bfc13309fe1ab427084e329160d0a1bec6330ef20e021abc31f2a9a52421a8c5492c1a13741679482869b4b8c88443478222061a18ac05126310bf6079805101490b661f0842885ab0dd45c642d389da13ac7ef42cd8d9a08dc81894d502a2555c35686ab0a5e53cc25281bb08460364a8582dd00f6064c13942c9a8764ec2156c3a31f8e1dcc1e6429397760da45a0427f80620a4414b82e503d509ee22e915484cb173c031425f805a006c10b4245a8f21762121c6610dd108ae0a6832726cd08a63329144844b0ffc28141cf863e04bc1a141ad89ba46f4b0684fd026204ac21194df25c104ee1bc81ad027615fc35b86b917ba1ac43748585120624042c183b501b22aa41ba8b69038a01f44ff81cf0ae232fa0e7c54d026605ca0d6c6b70d6a1ae435986b11246349c6848bf51a5e24940d68b8102a2152c1bb8ab5046e3f5c297948306ba15f421194df00f6064c0b891fb04e506b635986b51a5e1ae45fa86b71a12050411e831f21b60e642c083be8327015c026816e828b0e641df4141863e520a09dc6b30276349c359814106ea2e020a0c6b30d6a34bc35c8bf5124a1adc6848923063e05442a581412906071411d860b02da51ac0948144831b0e64a794145825e00ca0a0c31f2d3d04ee32581410cce04ec0c6814503260be4581839d0359064e35c8beb0762309c1d0869b0d161fcc3fd87750f0a0e0c1e68193141105160a281410cce04ec0c68d210c961a640e782250d161fcc3ef86330732309c13c839d160508961ce82f91605073e0a0818d039d076e160839b26d6120a0e7cb770d6e340435c8beb06ee236c55841ad86ea2dda0d4c3d908d5066617c91b90f061a2a0c6c57f0dce1ae435b8bdd0d620dd41bc8b690f022aa20a0c6b51a3e1ad435b814082fb15c44e741458d6e1ad43368d1f028315fc681413b9a0a348a08fc09100d60ba49dd4119812212848fa40fb8d4a1ab41b040ef882a17d2075cc9b087a3702074c5c70b821882073c93d2bbe190205dc5832c5a0362057c06b015d02de0ba837f0abe) (q (ReplayFast.packedGroup 6 0x1be1ce899b145e0da41b983c7136a25b46928023140e275c20a8a1f0a7206f41ce899b109e214c1cd89c509be32b44018a2712b20fac2d28a3508ba1cc4b0a817522fa05a4ac9806f0eee1e6422245a58a72492c3e885a50f3a110a4acc4df109e214c468850308e652540ad9615146a0ca41178447199e0d8c3658a3c90070e6c4014957850e173c0f1480387fa5914a4a4049945e0fac1fe929d144d008e4018049004634923dec2b7057e179c3de86469283137439788da9247159c63148db89ba489c2a4876d0f160f5c27e48679752304a401c04900460e743fbc37528391fbe07c913e8e6f0064af440498092008c1ce873706d21fba39bc36f00930e7402480230e6d1d8658f856713091cde39585670921149e16e835c894f022c16042dd877e0b749ca407185d60efa024c0710a6201248af876d07ae15f4213804909ba1b443b685810afe0e6c915812b00e214c48af83d725221d44397803301920efc3b6857d0a4e457a052ca130ac627ea024c39b00e214c42c0839d009202921efcdff10a50b6e1cd90ab11b502963b0832b0e6d01261cd80710a6216042bf857d038a0b6c39b815102de1b441cd86ad0a5e012401580c9077e09ac1ae404982a21b44356852f0d5605bc38c839b094e0364024801f07be0f5c05247ef96fe159c4cd476b805e007c09b476182a205b4adc804b026d1cde86d948305ce15fc1df471faa264a92089c671230501c61cd854b0b0215fc0388113094f0544368806b00da033c29783bf0d5a4af2089c5810a96044c2d9857f0afa0714038839b0e3e0b6c0a886d102de1cdc253852f0e9703ec173870e894f03240a8839b0092007c1ef83d707c60296253847f00fe1fbc05282ff04de0b02024c15107360d240c980492a2608f41ae876b11b51cde0a886d1038a0efc06c80fb29aa00ac13590ea8e3f0544368854b0ea2457c948876d07ae0d241df8527ab3e53521a4c0c929be149a16dc39b29720e7416d876b077e20ac17394830656597497882c085b705441ce956329aa533c3b081372cba4bc400c82db058101c6011839d07361cac038834902ee4cba248d3e113090d263fb8b1506ea2eba071c85f0e3d01c62a5839b0b02475401181891de601c415c80e280e3152c1cd80230b0206248ea8ef300e2381c15e80e3878a3bba038c54b073616048ea802303123bcc771839d02263bec53182490e5616cc28380e30082158c9bd922b02c6055c6bd8e9500e20d240d39284838307e41018032822716bc2be85810382152c011839d092205b40b88067009603f409b8027005e044c06c8527073a0b3a293c6d1209e3a32248c39d00460544167d37b0ac61caa0e0c54b00460e741cd84dd2456457c09585810e960b3c03481510a5622c4ae7878b0382483c16090e905fe298a167c54b22be16bc91592e30b0204ac2bf84dd0a0e05c481c824909223a5476f819f0e6e149c7f485e9059e3b94433834b1de6248c89a47378eda0eec1e38ef28923152c8af922b0afe16bc0b890390e96160409584dd092238646fa87370eda0eec1e38e428e6f092428385271fd217a41678e2710ce44dc4918e428923152c8af9039049248ac0338fe30b5e1604095857f09ba168428384910a4e3fa42f482cf0e6e200c1ae82cd124b03241df4737827e1c8c83790510e6e037c78095f9226e3c54491c2c3077d0b3e81982cf046e0cc2248c54b22be40e42d7857f09ba16842838d870eda1a9c1dd8803027e1c9483787970e6e037c7938f151e4612441ea841f0c4a530cac682691e01200e1dd8ebd078e3a82304c0dd2439124624884931e463cb43048fe8804715d40118922869b26d43978a2e80470e6c1ce8375004620a4a008b5b0f020d34590402386ea200c884839b073a20a4a00856d13161e041a6802290070e6c0ba92e3124624941cd839d128215b42b88375073a50044018b5a928325044c889bd1ae6429c3d249418ad20dd44c585490eb924964918589073a4b1c2b682d4924732b4401803c920330b42b689c491b720ac16048c38ad615cc50e48a194b249d41b983792809227e1d195d690cf069c9754865a7a627f2011c39d26f6008c531485f874a0e8c4db48298ae24f2a40ece5f2036061240cd3831749205e1ba8b4a902b2af41b98b94901f0dd49d443e78bce0f0c1f347f786d20dbc59747ef90564cac1ae434d89ca489c3f7876d069a1cbc44d4587a1ba0b02011c58707361e04272957b073a15243f784fd0aea008c0fc87f69007161c1cd878109ca55ec1ce880314c6152491387ef03f213f42ba834d00461fde23d85890b161fdc16081d90502562413948038b0e0e6c3c0839d10061fba402c26726560b02401c4e50e5e109c3b647ffaba257523fccb19178d1fde17f830524351fbe272957b0a92489c2ba878b10fe4a423f5d19305811fa67e2824705d23fe23d7c76f0a591ea659d837518dd1e961d295928f471e2c27f47a1875242823cfc3a9203d1e4635c86b317d11e3635f86c5181d1e2e09594128f0f0524b0740df833a037a006c0ed00191e0e07696628f031164b28413b8b4204ea1e9c35507a51dfe15a90208efb0134b3b47798dce57aa3b9c5cb2bcd1db62a4960c8ed70b74a5e476589464c7a3b0c06b2b311d5e36b94b08ea31374b03474b81ee58ca3a4cd7929b10a2619682888827) (ReplayFast.packedGroup 6 0x169c06f4ac3801a3e3255acab50a120f247c44ab59d7614247ce4a8b95860be452544bb891e1a1c25d41af835e16ca540c4f91ff9297e97896590bcd288e30d85c126fd287e03e81c50209284e2648696941331fc1ba8b3e937b10546b745eb86ea2e1208bc5eb092a045a4cbc5cf050e190a0d2c1a50346067c0d38ed6834b265c0ce81a51d31265e7488e8e830f061c1cb48c39a76350243bcfdb043a0d7a135c8c313ce15b4655422784d209ac3038031044e030c120485f811e4c42071c0e310be271a40ec5cd0b9e1e2a2a0c5430a822ba211fc07f018608fa401c0670096586a3fec69701fa53723d1c5730ade272a3b3c1ed26611bb69cf85710ade27a2093c48f1895042e0858195024d185608184d08aab18e430a424585ea07a412240b7a4d64b8c27f406f89064b5423f404993ae15545178767144e02dc03789e9009227ec37685b9146a57ec22e82828ddb1d9c513804913f60fc40118a0709ae0e744cd839b138a0c6c01e85631426414c35e88028aab1d9c5138023140e01244fd84d7073a266c1cd89c506361b042db86ed0f9215544eb4767873a266ca0a80b6888b1a447fc40b78046281c02480b70d7a28f422289fb0ac615e450944458092593a05bc049007a01244fd80b70507158c50940b79472275c0118a07009227ec26b839d13360e6c4e2831b016e289c1f8887720a616dc517806f13d216d42dc8a3508ba018c6ba82b70c9619b42418a3d095617e205bc06f13d201241ce899b109e214c05b85b5050628d43d1939685074ce41cd87810f7a11740318483050e0a0c019949709da05fc39840b78046281c02489fb1472275c03789e909ae0e744cd839b138a0c6c37687fd0fe21f6c05b8a350b821ef422e8d750906192c9ba40b794724d242228a2e80df01242b789fa809302dc03782a70092137c2d2c81d13d102de1ce899b272e01244f4856500de284c91e8a1309be02dc037884f10a60e6c4e2839d1336008c503812300b20da44da88770b4a1d9c29681e5025657541ec8e3129be256614385cf2abd21de1d288038af228f22d2cfcf0af2428451e40b7873a266c9cd804913d20e6c05b802f09c20f64aea881c816f01244f4881d0b4a28d4037857909ee0fac02489e9073627141ce899b0046281c51e86bd016e28bc30d8409144e006caea861d088e21dc51c45a58b4a28d23d1c5b90b7a289c30d8a2e8b4b01244f4806f073a266c1cd89c5109e214c0118a070f46169451786c1016e200c26f881d8aca284a401c6cb0f4613fc357878b0b8a449205bc5bd063628f41d28653199e0df436d8449103e284c3ba84df016e1e922d2c39b046e1b3c1af8363029205340e085a505b653cc8c945a58b0616923d1c6ad06521e8a2d2c6cf046e0d7c1b183b7076a052406c81c1060a01de03e8272809301bc4278853073a266c0118a0706d20dcc4da896d0a9a012435886c10d7a28bc51e8237103a160c03b83ff07ee537c1af83b7076a0364a4b962a809301bc1ce854d13360dcc4b68369136a1694513884f10a6200c0248a350c42207611b86cf0b8e1d1c4ac84fd0a0a1ab4270881d0f1525661ff83f729be00cc40ec1c10aa30a1c0f1404980de1694513839d13360dcc4b6854d100628e41b489b508da0e6c4e2831b109e214c0118a070c5a16e402482370d9e01dc1ff83f70aa2537c3e483630dda13543c3407791a213f428286a90d5a1384271878b270e070415b81e2809316e451780490fae4d244eb40498f9601dc024943e9007213c4298023140e0c1c261869713ae16cc30e864b0386071451782290cd2105451a8a3d0de21f1ead493ec8c2311748c145a9885a185a2d2c06f073a266c1b9896d0a9a08141a6d6130d5246d2037c84f10a632b40379645069a08148da8d830b861e2a1a6c39d275d01be1ce899b272e34940118a07073627141a68827093228f43f287c70fa6289c65684df00de0e841d189b50d9649b4325858f0b4a28d4a5684470abe45f472f940d10391696239866d009101be656839b0f02137c4278853073a266c037917d06d226d436585a907fe1694a6f8a3506c60d8422e823303661844b0a809f00fa05a438c84828b531e0426f850312b226f22d2c3eb249501be656839b0f02137c236884f10a61cc42c6858f146a16942a88cad07361e0426f806f143e213c42988d10a0614c42d484ab090e1e2c0b282bd013e09cc11680d88b4b07940fc91e907d61e2c281434d944e32b450f839d13360e6c4e2831b0046281c3bd834d147216941838a2f13ae1b042db8539082a200c50984df132e564c997817512b21cc41f58a350f3a492a4cbca2f144e27141d083a3074a26d451e86cb24da090c3258a350b1e1bc440e87d70abe1f7cb2048038a72136c393479d882a1b043e487d10faa1e7437893c108850d363bd8cad143e213c429839b138a0e744cd942309be1e044cb85e9137a089428188032b260da49978175069a537c3c3855f024238c24dec84f10a6266c1b4834d0f15265e342862093230cac87a406f943e0e744cd839b109e214c0378cad0b4a28e41b483cb136a2644098812b25be349426f87812a152646236884f10a6275c25985610d1a284c3f984df0f021f2c11285030aa2542c2e38a349007213c42983a1074626d411b94df0f0e58a22d2c39d279a266a222c61b272d))) (q (ReplayFast.packedGroup 6 0x74411f8ff300fe030c93e86cf00ce17ecb5980b5068a036c3f780610272003c7928f091e32123c343843b08ea432407681a71db63c441a79269021a05b2007c04304c23fcc05a87ef001e0f2c561400f84c203c4026807f01b6074411f8345016a3fccb5982d70086169c0cf813900c2020c247906916ee1f1438a8107001e1c1439987a70eaa025c7438e79087612ea04bc04d04c23fccb59809705960a6c8b683cb1f01025e0218531009a09840e8807f00ce02f4b5980972b5e4bc204bc261008614c4026807f018649f403381d1047e17ec3678ff30fde03c418f8b27170e05ec77480df1dee0a7c188404384c23fcc3f7813d008605947c583cb1e45010e04b813d05a2013413080f103a208fc7f9807f018649f405a834501fa036c3f782190c32010c70a8e4d1c7200040cf95d30d0e0424834894d06f221a2021c097027a0b4405a8261009a01fc061927d03a208fc2fd86cf068a036c3f78083008639ac7928109091e41a40d181a71db60f547884043812e04f41688061009a098407881d1047e3fcc03f96b3016a0d1406d819f05ae3a2c7438e79091e11d4021899f05360a7c1658e7285af067c0418109230a41a42478b60812f04f41688261009a01fc0e8823f068a03f47f987ef01e23e247258fb91e420594744809705360a7c1658f70827b0984026807f01e21fbc7f980fd2d6604f416b8e3b0796385a16bc261009a01fc061927d03a208fc3f78ff301b603f41a286cf0bf602d4b5982d1027a0b5c04183c71cda3cac084849520d2068c5bd83d51db90f1e041826103a2013411f834500fe03f406d8ff3033e0f2c7c88e7b092a597a16bc1651f1e0f2c794413d85a202d4026826100fe030c93e81d1047e17a406d8ff30fde03c416b83c707ea10bc17087930f2a401c3e1813d02ca0f2c70c413d8bd20d1410c80010c320424403813d1c36069c343865b103631fa1fac3c703a20984078804d047e1fbc7f9807f01b6030c93e85e9016a0b4416b83cb1c250f1e0e8826101e2013411f87ef1fe601fc06d80c324fa17a405a82d105ae12342fd86cf068a020c17883c702ca0f2c734810920d2068c0d38ed91e1e0f56934838d24d50f1e1e58f1c85e30b841e3878f0ba61c1c879829b22d90b5e02682d702ca3e4c7858e3d1f0a067c041842f167d0b5e1a282190ba60b5c0008e0f1c6e1b8c40342d7891a020c1e38f071cee067cb2f42d1809a098403f80c324fa07442f480fd1fe61fbc07882d705a20bc474b8deb1d623acc0b282191ca217940cb8ead225a463417042f1809a098403f80c324fa074416b82d10bd203f407882190ba617941788ecf1bee3b1c1e3c475008610bc1e882e10f120fd2178c04d04c201fc16880fd0fde0bc41e58e9e85e30b5c130804d00fe030c93e81d1047e08642f2861905a21fbc34382f1164e28242178e9b078e3ada178c067009a098403f80c324fa02f40e8823f0432179430c82d10bf61b3c07e80c501e20d3c93484ed1f96121ca90844d1922158c65042d79fe60b5c75781611f150b5e13087ef05a20f2c74e42d184c23fcc3f795f302c2532205acff3016a2e3415982ca82f707440268261047e01fc061927d0d9e1fbcaf9834f100605b205cc0c5018202f419384ed167a527c1d88ace816b2e443be80b505963fe405c817a859741041cc8fda82f73fcc16b83d502c22e7a05ac067009a0744130807f018649f405e823f0bf61b3c5c89041063e13b43be85e501fa03047f987ef01e204e459392690a3e3f2c7e68b991ff202e405a82d105963b9c7148f691e063d940c8817b225902d605a834501e2107c5cf81650a9e16841788e3f1f223c347c38e7d08ea1cd25cfcf93058a3dda5ccc261009a0744ace4b9185662e42371c6e30e492e4614d8261009a01fc061927d03a208fc1a28ff30fde03c4b1280b9083e0b5c1ea81611e5a0f2c7c9441f883e0b441658f031c523dac04b81651ce1107e20f82c51eee38cc7828165012e39d220fcf931c7e3c340b280971cf90f567f982d707a902e6130804d00fe030c93e85fb03a208fc36785e901fa031405e8ff300ce02e416b83cf07ab3aa41628eb4879f0984026807f018649f42fd81d1047e1b3c06280c1017a019c1a9d5f306a605442768ace85af3fcc16b82d105963a9caf98f62817302e405a83450a12050c3928797083e10741e783d5086a537c276846b1f7a0b447ba4b8d971a3e341688f66971b0b141658f72970f04349344b7b833e069c7894b77810a41ea401c0910d5e0f944014b718d5e2da62ab84a12a412d867d684751c990d1e78f84751c3504360468fd509da0d1a076c48f00c202140d1810d024e41a40768f0890972124425864f10a9051606381448f5b12ec3d6865b891e0b2c343865a969f3eec97e8fb28a5f1b4429792a50d5a2cf217dc2f505f62c423c8c6b70f212d2e7e58502967f0f445944b3da8d655ca561cac31e1929be537836f06da2ab2537ca6f06f22f9a596c37914d92ca60328495210d2c9e3678b1e8a031e2c2804b218312048258fc31f06c12af61e383cb1d5513b635784eb89da13ac0194a73957a30041bc8a72957b0dbc1b68abc8217042c1b683791369042e4ad836f12d900fe070803f02152c561f2954c889b48bc2268df108ea3b32574c19f02792b3e374859e81bf3e2c7848eed1c72) (q (ReplayFast.packedGroup 6 0x13ae00b84ea8f0f005c59e4501802e14023c2c01710391e0e00b88da8efb005c4a041c1802e07023b4c0170f150d2600b83488eab005c3c34517802e145a3a7c0172791122e00b848a86ff005c1bf41ad802e06b2169c01705a5046600b8118822b005c08a4735802e4b7a399c01729250b3600b82cc8e4b005ca844357802e0d5a05dc017017508a600b82288e2b005c83a4705802e475a377c0172b4d002e00b800a8dc7005c7464687802e36f2334c0172a15196e00b87be8cb3005c9ae4649802e41ca307c0170cd1169e00b8e308a3f005c28f450b802e539a279c017292d12ee00b94de896f005ca45432f802e0cba24ac017286d124e00b90de8603005c180448d802e465a23ac017233d113600b8ffe883f005c7ef40d9802e0362019c0170065107600b8fca881f0dd458b43f584da1a5a13dc66108ba09ec6ba81e10d460fce171824287ab4be4a1380a887a316dc360949c879f13cc28543cd989e0f1e2b889d6868f0d1c1a9c3530ae215a44e84353988e15b44e5434f86de2eca1a3c57902f90cee19d87a318750cee2b8856f13910c4618f842c85e3005c74184c30b0a0c0434b86610dde19a2177c6a70d560c8c170c243202e505a16bc2991cde0b8c37442d180de0b4405140f3898616cc57880f3219e01bc168c01f20010b2e2e3957e84c3400cabf400f801e39920bec17d188a159c4e54259a34e52b20bec56302f908fe0f28342801f003c3e9422785c607845b495dc819f45540679416837b00b47d741a78b8e19b432441a38ae6159c61e405f83461a9402f41a388ba170432383910e6106861fb83ff00e5027604e8482833f137c89c83910abd01d600b807507fe490a0cec0ab2476014c1e14197aa6e03d4189418f88ba018c32285c72239017e00b96470b82017c0318401051e0e3c276417b989e0fcc6374073802e1024398818300e504f61ba8b3a824f0dd459c41098d5e041e00b860e81bf005c0fd948b0b9a13b2068c1c725f5033e2e695b2819b196480840bf87ee13f205cc6d523c648c2036c4331ebd01ae2de934880d310cc79040678ca64cea01cc64d28d1009626b84f480431ab4281401782f6005c1b78107024e00842a685490171005e0bd81270042034406780cd017e009400b88b711ae0db44358399077223141d1806d021210cc21b813d0072105448685490a96102c41f861f254613440e38f12807301ac0348067004a24fc30e861b0aa605a406f8038827b01ac034813d1d6d05ee7ec8020824f00847ec802100d2019c0b78133032e0dbc083c8310ae222b2010c127263a00844988069114601ac1ae83a1020e223429e817b103622a20bdc82f0af2159c448402186ea00844988579109e159c48e402180ce05ec034837502e206f40b7812306e621ac035931d06ba0e843878021002e52e44a893d12aae1d5c09b84fd0dba0fac0358067103e209c3e587690f0a0f34177827303ca179419d840f126905ee034806b263a0d741d0817b29720c9c1b1887f031e0dd42a6819791f215c4427418f8a6222a440d88a282f705ec498854d1112158c2bc889082f70dd4498854d11f215e42b1891c824f235c1ba888280db01b40358069024d059e1a58f4a827b0d2c7aa41279eae3ae2084c06b00d2019c6c9834b1aed041e03595570afe52e2076c2511b11037e06880bf221d02e606680bf00d2019c0e3889502e102d612c8d9c81671f243e990930ebe1dbc05940978c82191c17295e480cb03e40b395710a09018660c8cd90ae2285a021ce531c12065c0c78df8801f1d7caa24009844e0134130807f018649f43008008801b00341ba9504801b2d041bc8a4e801307440268261047e01fc061927d0d9e17a407e80db018a030405e8ff30fde03c403385fb016a5acc0218531079e14bc004806500c210d4246800d001e025c7568e9b1bda1a1c2d380830f061eb43d386d72d62167c75b834f09d9025e21a82e105e242146f58de50f56169c25d400f9bee0bc4763400d891a10d40068509083a42143d5800f096e0d1c25d84b71e0e11d470740618d9e17a406d80611d3e3c6c70b8f2b0a120f442188083092a2ca46b58b7b1dba49a405c926a80c31b3c2f4834501b602e403085092cca1c943cb8097092a480c4a240979f6610c45a740618bd23b3c6f98ec5010610c459f81a1033a3aec3a78e92801f1684298859711a2310a004c261009a01fc07e80091f761fbc7908ff31f12030c93e80430a6217ec00784931f6a05ec1e48f9c801f019c026826100fe030c93e81d1047e010c1e780fd00123b243f78f21033e03c47258083016a17ec367834501b63fcc4a2906916ee042477c8e89156a0d3c5c34009809a098403f81d1047e010c1e780f11fe65acc05a834501fa036c3f7800f1bde38547268e391c8e01840cf85a72ba610ec25d87ab0f4e41bc3e2800915d1003e026826100fe010c1e78ff32d6602d407e87ef001e3b0421d84751d3a3b2c04b80830b4e037c34381270d2e235206fceaf1f02056423a87351cf1025e007804d04c207447f9807f018649f410c861901be068404b86871d5e57cc7bd40df84c2013403f80c324fa019c05e81d1047e17ec36780c501821fbc1a98e9c812f003c021804d04c203c403f96b301fa068404b8ec12be63e5204bc43b08ea121c61f400f8106010c298804d04c2) (ReplayFast.packedGroup 6 0xdfc41d8567120522be457837f179525ce64d836f1832507c0998973239e0fac5fb8bf918362f7c2b689a692e704cca0d89a317f225ccb26883305f2003c0f28c9f86862fb6356948f192926b64d6856717d9326e2bf8ad98e0630624b9c9730ada2b6264ac323118a08942854bf997f215b44d84c91874a4d02647c9b10ae22f52646c5670ae6327a459d433195120ce419856d1165321e1188c869407342c2b68a02985726fc2b68c2a97cb1b1c27649c3826648aa053c2bb014d25fe4d98a3312fe4ad44e14ae386de2f924f0c9e10ae62b8a51dccbb0ae628ea643c28503c531fe2b38c869693269429b89a693eb27d42b48571143127d666d856d13e92ba65a48c8d15d1311e62393c31315311e2b893c6952f2a5c4fb856f13c92a5e2b88573191d28766238c7e940b25a42b98a968a7714ec50e85671a4514ee29d856d1409322e64589f90ada337a645c5690ae2287235cc6b70d722f9263fcc910ae627e2637c1810abd31b604a81771c09319672a8dfb1c163b4a5e4cc6517912f8635a8be0982f0dbc5d44bc9991627ca5a4cc8d13e928c6518857119e52c961b7837516492d0e5a18b5b0ade2d221d1ce570ade2f241d18c1698d330ec9bd4bc386de268e4d1856d1785319e63389fd0ade27aa633c5710ae6325260cc36f179f30645e7856d1349257e2b6856b12bd31962b893c498c714c40d74c578ae64cb24d1c9a30ad626aa622c19304352b1e1ba8ac697532ea45df857313492ea62b8856f13452a46548857117512a7e6229275153d2f8635b86b917c12846271841e93cf315c4f385651421315e2b98567194131561fd83231189312e2a484dd017e1da49134989931215944c74bc18ae6159c5e04bc38ae62f0a4f0ca0b0aca2782624c36f17ef26b42b68bf6988f15c42b789e6988b15c42b48966987f15c42b48a20987715a41644c2786ea2c7260cc57127c5304e275817f0abd2fa629e854319852f461f68cae97732ee42a18bd0978f2f442b889ac96d307441204b038cd616142a680ba95e7178c5b447438e862bcc2b18b02977b0edcb454bb79ff244e433984648237046c1b0482990524f5c4c543678d960d1c37482e906cd2dbe2748b6e8cd70ed4335926c973f0fec5cf4bb5841607f40194bb382e640e42d94a91952215cc4b04ba98ade257a5d1c5c30b8a23125d0c8ab083d2e7e2df8403133d2e6620e8b978ed256125c9c5670ae63272598cb310ae6261a5c8c14d171f070c0b44b8d899213048ac4b89a432536c3214b878cc649c20a9c1530a510ebe0a683af06b92deea5e835c96ef52fc0b74b6f8da255d25b6c37528012da627b86ae96c351cc8144b4f809e05ba5a5c16f0fde05b259fcb39090d2cf62e2876896771524058471f8b861c7a59cc4c7097e0362594c0c501aa071a574c56f13c52b3e80c94ce958727340374ab586ea2dba543c031003e085a534c4a1139d293e0ab835c9413078432249d382da05c40258fe693a305a4ab88502939f137cb0a49cd818251d24e5c4df0d5d27264868032933f1074334499382be0d8a4aec3b501b125461d683af01b1231609a88c4928b24fc4a0c4ff09fa0fdc3b4493f89c210743b483ff0a0924d62e589348b3b16740da855e926b1aa42e4876909fd105e23f8417090524c662b85371891248e2b9856513dd24760e1817091d71d44475490dac0a13fa47cd01d0b6523ae204915e9147137c45141118222062a46dcd051a31235e1ba8b8891ab071400548c5825a00ca45bc6cf046e22ac4418356915b15c42b18a0a91570cacab748a986ea2e4a451d3bd222522561ba8b6c91230dd44c9488d89d60d5a444c375172d22160a480329107081c0e7486b86ea2e3a417c36f06f229a2273c4e70e65068e0d1882f139d1e9e40187a710d60a4a43fc45d2bf921ae40188d917760db4546837f0799200e1b7880306de0a4c455837914d221ac1bfc54d06fd21ae4d08571176121a62a3915e90cf193c13c933a90bf04cc91e478f8f1e272a427c66f0ce2036240ec86707462ea45de4807a41e0a5a067c661019d1e9e635856d13ad1e4e252842c85e3160c17842278e0a0d0a067c243044e033a130c66d0b8e18343638260868f57c437441ad900e0d1c3d3836f06f20dd442f881d10d20a4c44281ad068e1e9c40e83750f26213a434c1330eba15b44914831906246b242fc83512ba26844c3831f026620c41a1481d8af20de41ba881d06de217c09984ff0ace1eb427184e1119e2a1c25b91ac90bf159c59b481d906a25741bf8986900f275c40e8579100d20c610381fb083a13fa0d6c1ad242520be2b289c88f4f0d1c2a487a70a6220bc418881d109f0d1c417883106de0dd4401856d0ace315459c8c630d6e04cc26f86d5235a140c40581e511d520fe09991ac9063275c41a89d1139a0dbc1bc83750d6e1b544d0895d130e202c3658133235a0c7c2b087cb03ca081c0fd89cf0bb216d4276482f93a615b4633481d8ada31aa403c56718c9200e4d0856d176d1f1609087bf844a00ca3d6c9a10ace2ed23d5c2ff060a0362207c0c31fe90a4e20782928f4f15341a347a38a9a071a3cbc3b52b151e5625d83628f27517459c45a98d521ab42d4478f93ae14dc4e6478b81ea02a2122c5b7012a091200bc01716951e2600b885e8a5f005c297410d802e0432276c01709d9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x276a4c5c9c3131e158c4c549c38ae241324dbc99d0ae22d9a4b0c9650ac6258212cc7cb0fbe096492548ad915a33442b389f29367393c421c8430ace245a4d8c4c315e126be26f8ae507b2157a4d6ca950ae6259a4d3ca190ace347a4d0c9670ace2ac24adc3270f0212ea3d6d1d307071cd4334423f8d6e0e0a033c7ad06de019c4d8823f191e159c42f8bee8f5b0dbc0338bf8847f52ac033c36f047e1eb44ad806685270f1434540678f5a0dbc149806714de269c2b88b490216268436a848110221f6c4d949a7852629bc3d6836f00ce0e745eb8ad7134e2cb436a84810732202c5e98bab0fbe0e1a033c7ad00ce0dbc30f810b0ae22cb24d3cbcb0a7a2ec2149c7ad00ce0dbc5318c2726f61adc29b82930daa204430f87db0c7e01ac30d8b248f5b019c11f836f0f5a284442f8ad48f5b0dbc033823f0f5a2cec56e47ad847e019c2a6836f15ea12442b987f880cf08fc5d6806706de1eb44adc5751349019e1b7823f175a1eb45e3836f047e2eb43d68a6f06f22f344d3839900ce15c45a489b712b6038c81f84810ca626ba033c36f047e2eb43d68ad717b629b45d5848104f20e940338bd2934f0e745d647ad8a9a217c4e181330a0a0fac4d687ad13ca2f742b389a6975b2c8c11f836f175a12442b3857526f12eb611f836f184e1adc5f2854d175a12425fbd09f014613142d94beb85d21ba211fc36f178608fc5e78a11180526ae4d5856717d520ce46f8d83236a04ac098865a847f0dbc605823f17f64f5211fc36f179e302c5e1836f0e0604cc5378a1d17ee20cc9168a33047d302e1b78c03859215b4248420f841e4f9a5ffc2c90ad62c625fdc7031f8529be35b8a6f09022f82010c0210685286e1e2954490ab21542b485711435284646f813314212fd66c183fd2c8a083e107801697cb2f949bd4bf18a92457a5f2d60905250b462a5919b098615d40e282d115e12ee62df8be491bb393c46e4a179a3a159c50b4b35966a150c29e8b56966b2cd429b8b3295eb2ee41a6961317820ff481d84df15ea14123c7c9ed0a7a1e3a5f4ccc90a7a313257acaf5270d24c65f4893097c71d3c34b4bd5817a03241894bc191be591449f9612977f193c9184bb991be2ece1fe961328be24fa1c1c5bd07052e8e2a68505174601945d94bad852627941f588d10ace4de25d1c54d09fe05cc0b784e3038605525a3c5b920a528461fe8a69143a28442814af5a08a427c3a092fa95cb137c9f94a019402159c6804ae387f6142a56ec57515a92b6625980ac95ab2f04ae64a81883a0a149404a69a36a237c5d18d82936726cc4d3806b135d28ce3568c948e3f16fc38f42f18af20bc23c6c6b70f192896261848694430f6c5404a1d89c2523a144c0290511104e020841280eb393c03a49f9aab237124f2c53d183525fe133964292e72c94ad24947863e546a035c6c100d524ce2588fc891b7159c5a3454195ca15042a28af491771a942d4480390060dbc2a1853d1795203636686ab101a142a45acc8d13c920f64e78a6908cd12061ce861b0c3a120241dc4090a091ae6919883c8a771ab427184e1096e0d0a24fc3f1177d120629d831f0d9e08dc4559483090222ecb0c88770d72236c0d6849f143a27dc4fc85710ace23d466987811975127e11b831f290604cc654885f0a9a20ec2828947126614f424f46b9991622ecb0c813319520eac43c453b890225cc35c853b116a1b5440587750732526c2b8897e916b2884a4d453b8a7622d41bf453b87321ae429d86d510161dd44bf856d17f514ee09985310eba14ea4b9c4810e0625cca4d85630aea2fc24b9c70312e5288629b8ae293f327e4b048a3293ef339c2b88a2492e72fec2b4949a89331724a3644818902126445dc31f0d9e08dc1af8363036e22ec1cc91ad2156232e0ac82729177220c367823711560c7c1af81450e6a0d8c0db84b707c20e6445d41458192051245dc0710c2d22be45d8c610a6e3142406c4230c2d1cce91084e50e65126624087a7101a126242accdd0ada27da24cc39910aa22bc4b987910daa20247e7836f175a12645f148af8a7a150c457941e90ab0e6442a48bb8a7a150c66648558f2228846018ad510aa0dbc5ed9609181521561dd813306fe1534046808b10aa232c45d8e6695ab1b5440886f506de2ffca298adc944314f42a1941f12260dfc66648679a8a15a467c480d8f4e120456c83991386219c406836f191e25ce9a091e505f22b52406c97306de2032433c9c30732150c4b986b306de2ee45d58ad717aa0e94433497393860dbc5ed480d8ac615d45fa4779ac9615842b38a20890306b43638973063e328424085831106203489e87790056022c2bc938711d11de611b831f06be22dc3bc85a8995f14f42a1857913da159c65f480d846e217c099837f0a9a561404580910a0a16a439b864b090612ac344883b0fea1adc29e880c890325cc18f86c7046e0d7c1d8821d110622ac657913d13e2277c3c0858d1976022c04880bd09a2120265dc883046e22dc25b9281006532be4b98ca91c9e32ae67088dc995304cc8d681fb1106107445b4ca192e62f7e18f8237290525ce1cc8972941715842b68a0a92e725cc2c18bdf19370dbc5e6c579134b26942b88563135126965e6856713492f7e42f813306fe1534282808b11621cdc0b685af24a922be1b788ae9077) (ReplayFast.packedGroup 6 0x824310459b88ba304ca9f8ac288430cf410381fb07320e745eb85c7193a11742ca413598fe0e740688209040e07ec1a08399026a0d4c4ef83e3991a140a1a9c4092ba2169c2e68cd0826b082410381fb06820e648a485c713be005cae885a70c8e044c80640d181a20d0c2108ce117da33641ce842119c203441a18bed07321a9c35686ab0e2a025a07fd53717a503461cc83bb01a204d409980ff00ce19e4621854f0aaa3a947d340ff826604d41cc83bb01fe058c0b2827102cf310ca6440ff884203441ce8135026604bc09480ff19c2041c1398c652a6e05547f7854f02e104d60998cd902660d4c2108ce102660e641ce80d107c604d41e1840107f2038c09480330b8203fc2e9846d07762b7466d93d50b3605640b1827102cd166e1a582730bfa319422e859a99b707241248f4319b61d041388e43256e3df266dca19069618541394add88420344099839d026a0f0c200812919c20fe401985c102ca0d2c2fe871588ba27c207fcfc501fd04d6068862081ff2b7412982e9119d03462108399073a04d40998cd90776186c3d380e30b8e03443a0807d2b5a09fc43940d18a9e310c66d80d125f603fc080871499b75b7c632871597a6286209ac33f08420e7409a871519b3019c01e47158d9a186c20c812f17ae1dcc118863b04e61d0403e8487090a5b7c38a463ba84a0c4c0818486826b0cfc5e2813488774e8c21d8f97086a3e5221dc43108763e722e4c1070c76023c129442198fe10841a1832506461aac35386ad07320e7404b85c9197e277c3108251a0060b2c33885030b4e013c1288fef18ca05540b44cbf8c360f0c3f48c8f1836013c55ed53704e5245651c85731971172621083430d5a48944ef413580ce0cfc1ce8399122a04d409685cb0e6a17240eb80c90cfd108609989de87c7226c63e83e3084217f21a5c0d7018a233c18981d904e5059e1a58abd0796059a1a5ce9906963bfa48ccf6d1e820a84720467f8cfe246249dcd350ac633fa48cc08f0776252c43e88c912aa253c752893a91cf33dc678865319fd10de7d08fa5086e36da461c5b70bda24642ec4867956215a44618d3b11ce219a536ccf714da3082558ccbf19de33d20fbcce519d6194467341f18d5a2ac2002c1f1000a07da66bc2090785334e2e6827f84fe2f72668c5fd01ae306a5f2c0c3018a1a0231dc679020e18ec0648be4999b173463b4cc9899a412c03e8172998709bc2734cc184de03aa65fccfd269a33e265dc07d195307140b849a586de2692068c54f01a1325e67d864f19fd2eae78b83cb1efd0fb664b83ed19d1038e071857117550a0e14193fc994b3a942a18bab9cae0e941d38baa99471a8c63b4ca189d6575264ec647117a19021f6c3ed07e232c264bc3ef07e2324a64ac87d04f22322647c3c30b4e025a1efc3ab07bd314606980c118a132363548d9f08392ea66cf822904a50e8e1d183a7175128667d18db5086e3e7a234c4691431320692f89ce98ff019c65649138ace328a190c3210a1609fc4894c7d884e456c44d80d7141131dea75864098e7169ca7580e698e300bc6054c6581a603041894c619b6a10cc7cf4c5b81a6030414895270c86091c8ba827298a30c4cb184c4d8c02190a61ec6431fb609ca33ec67d19d1244e3558bdd0a1523fe47f85371225309e3c08ed10065239e3288d388a67239c47e892f0a66244260dc291119d302e23195d497f733ec5fcc57114712fbea56942d0c612f962e6825303ae1a025eec45b0c8d2f6e030922d10a92f465e88ce691d7151c43483d711d52f5e8a4819095bb3384083462f8c5e2b725e9c60704e509566b4825518c92f1e28c86ae8087010c6b44a6f9566159c4b644e789ce29bc219843d1f39139e7cb8daf086e3e520c8c5c709cd00066b78d69086638040008bc70322396a273d35b09ce00ca5e6d2710bf92f2e21e84371f012f1e73484331cd52f162e3891495eb0bb406c4aed818a01ba127c65f0595010e021824f18c929be6d8842f1b650946300827280db01b41288af51b4a36a42178da293d729bc4f548d38786169c89c44af9f7e32e467d84af1a8d233e0038642919b400c2ff893c893f127c5e248bd85ca0a42129c6430c8a024408340b5816a4a4c6c682531e7d02d67a880b51e6521ce02c840a906b234c46688bd10e620d446088ce8c5f094412a862e95bb2b7412e8aec97632ec412882551b552ec66ce825d1ea12eb68f983e8965b316c68b933f19ed01b60368b2c972728d42b88cf696cf0f840eb842c9693097412d82551e5d2cb66cd8d95085e365a317cda71b5a18bc6d04af584aa01b6036843d086e3d72036c06d1ec12bb67a48f531e9d2b966d1842f1b4929be63b8a6e95bb363c6cc4ad7955a105455f4ad58c9e17e2558c6ab07d12a5654c8449156529be6398c8094db09e457e42838ae20a0a33ec571144d0b7e16f867c943341c41f449eb98e231f24e1c1a3138629b44f189db14324f6c2b389ea93b7325c2b389da93e727cc6c14a6d8aca15cc50a89ff27b628324f1cb9313c523b65818837906e23b250ccca5187a4f6c64e49f391be0ff4a94938700a6005cb2280a3018a03dc23590129247248c4eccc7f13b126264fe856719ad25e62c28e830cd602ea46dc9890ae6236a4bbc9770ae615944bc497792ee159c57649c38d6e04ec2b3898f8aca)) (q (ReplayFast.packedGroup 6 0x3db47bc8701058a0a7c84043df82ca058c8cd83ed080a4b8c7208f992402281c29a89fa8297008466c8399073a012c01083df0c3e038c3d385c90776187428a85f703f6081c19e82312afa330c009848508b600cc13781ef0a9e052c27494e10242103c32445f786861ab435386ab06460c9413f8d9f012e00cc22b807b18b61d3c1398fc52a8e091a1efc04b0c3e008466c802107320f7c1ce8741025e0cfc2e4823115850f7e025861f08f20e641ce804b00420d04071812f02520cfc2e483bb0f4e336428a823103de55f41ef854e8b9300844ef4515913631f40188ccc87bf041c28a84e70d1e1a5461e4021809600841ef84979d060dfa1efc02102660e6424b83df04de0d0a1efc3bb0d562fb46cf80671d4a0f7a24bc04b0266187c010843107fe2874913839d08f21b4c24b853b17da0d0c35781fb096e17442cd8594892f22c41d5816888f318740254431aafa0642010c04b0266187c913839d0732008439b91252ba214ec1bf84ff18fe187436982270d560cf4639843f009e10c40b4443f96524822218cc5b02a9008609981910042141405e80c711621e8c213c26f02d10fbe26195fd1136139a055c78b25f202ac34b84e7003e456a1c9c6ef19a2173c2e44313aa6e0c4a11acfef04e5012e02587a683df07bc1c98c60846344f456e84048097012c104823483df3e546d784391f3103fea7192fa81d339fc7a08e4103de3db203cc4310f41012e025807907320eec1ce80ff01d2019c11886790aaa3a94310842706861ab43538323064a201c7b7843707de1d0402782710a16169c71a83f92baa25da1f7c6790aaa0fbc21f443788062b8a213c6790aaa0e7402c837f084e058c1388baa8867058ca258732884f19e42aa8db707de109c7f48fa1087216ac7d34427886e0f5c2138aed080d0fbe44d944b086d03a61ce8399046a170407483430d5a1a9c1918325197d03a611a85c1009603a449e8321895217f2074c059067e08d4074804b00f20e741cc83d9080e11dc22b845d0642058c39943218b820c841f7864303b20a2c1398c6509263fbc2d9854b293d0fbe3b28007045a078a190c5c10fd22af460d423580961882074c04b01d218846cf814788060fec285813582660d0a07fc04b07320eec11a80ff00ce19e42aa8ea51f3618842f386ab0b860d0c09a8fa12af21bb209ac433086236dc0b28fa681ff012c66b862080971e9c07f80670732012c104820707de127c09a8777081504d61ce80ff00960fbc24f8207006a012c03c839901fe019c75283bb08f2445c02581fb07320e7403c80ff0462081c10483ef0cfe13ac1dd80671d4a11e424b952d067a0d042ba83210f02131425b814704da17dc176813509e519fe033828288f31dcc66143ef87320e7403c80ff06fe08c603380c9019619fa025c079073203fc033861b07de012c1188479080a0e6443987778f020a0a118c3d910e6102c00d804f29fe070c11881550b5a05ba118c5752001012e1f7839901fe019c025823108f30d0c3568325087f5754141423180960fbc07f8067073a08c40978013090a1bb2118c47f0dd9012e1f780ff00ce0e7404884790e82012c1a18231092e03f4267807b0f22142a118c067090e1bb2025c4790122111c1f7861b00f20e6407f80671d4a0eec19f804b02c61ccc0b2849701fa04a4267968d0e6a10fc1418781006608c40f182710bee09d4ab48b2d1756325c29a88451a211cce0b285b288f3024403c83ef073203fc0338ea507761ccc1a1877708f20174285849f0f231164141477789ce1dce804857520051cce04883ef073203fc033839d067e04a40978735093e0a0c3c080330462078ca9d8272893f019c376443f8d9a1ccc9324413a84a121a1f7c07902660d0c3569584846b04cc01041918a76140a0a3c2350012036409ac147171d03fe1cc80790c3604d407f833d03f645241038191073a03441a0832101a211741d1c9a505050e4e21f84311b610c863d380e320060eec2028cc3092e133c88380fd0b5605ca07fc39900f2171c8a4839d08260d0c35686a7064a025c1c9832108ae01eca7f81c3038a213c06c80ff05950e4e1cc839d0b8e104c1a186ad0d4e025c191861b026a01e48a4862d0bd20eec1248405074610841f78f550726127c45e90ae87df0e643d383a307de0fb2210c5c71fb631321f7c5c70d4e108485787910c960fbc5e88931017240fc65944218aea10821c9c3230bd23d541c9801f093e0a4406b857508c9127e7a08f6d093e59ec3c58f7887273d5419185e9015620341c9849e8827186c09a839900f21e9c2e3914907760e74071877708da09fc4398129025e00cc3b982310c7609cc3a0815902c605949218487090a04442799569034a160480187a108623d047208f5508263de23d0cf1107963dea3bbc135182e1bb224fc9190fce3db21f7c3ef06de127a210cbc907de0fc44ec413580f245241bf40d18b8e044c8f6864680f31084033803d073a03441048421073207ec033813519c20cf4103834103ca287400b841d096e0fac5eb8c4b18261f140ba80790eee1dec3e688270bba30ac5018c010f42356203cc06719b615b45838c2d1a962ff403c8d4299b728d44e289812a9628f2609c14722fa343a5ebc0671a492f4e617827916112b7620586a304fd2b0e92189f08843034409a84210e2b) (q (ReplayFast.packedGroup 6 0x4a41298fdb28620a4206fc6a70d560b8201cc271063e037c0c88038825b1744928403984e2037c0968531063e220c1cc8133068607940fd87030a0a13fc1f586a50d52138c29d85a7011e191c01c814506be087c4d987450a621d742ee87c9095e1f542db85ef1096159c4f5853d120500e6298875d108614c427f86a9011e191c3ae80bd0a0a0fac2ee87cb095e1fcc240806f035a1c6429e8879121600e443a44819bc6279c4bb80391091037e09682710c42120411b86cf0b8e1d1c18f835f279e06dc44194830eca05143b984b701be0f8430b8feb109d1dce18f835f235a0e6485582ca8ecb171c11b86cf0cda4dbc1f084250b06310a3b1c7810ba2493a399cbe90a6e150c62e470198ca54ec855801103c5129618f8129094a0d0a1dac6cb076a428a33fc1fb09d6302c25b45c989da08bca6b81e2894b0524455800902dd0e4e479853712110b2e465836283ef041c01992630c82191c33a8290825b09c418f81f7025a064636784810b8e1abc09991490a7504b61cc81f7025a129416581e50e061d1436a880b0f960e1c1bf8190870f26cc49484ae86a7323418f813307c60e4c0a490f50312034c0d9956318350b2e25281fb03ca09c40fb812d063e0b2c2e486b10daa202c40487cb0fbe3f3c099885f239e0fac2ee83871ae630aa165c1f709be393c252820703f604b4138831f18e223141a9845d0e6232748be86a306c60b2c1b0435386a60f8a2cdce4f09be31c401987030586166cae841918e8a1b544048fcf0ef235ccb26412d873209c40fb812d094a07ec1038190844f14ec00b86af2032089a2e4c4df139619249d6961483230794365831f026619242e481908c93393c4e591cf20321c122e4c9b3125612be4238567123504b609684a5040e07ec13881f7063e04cc1618cab03231b2c20e80170e0a052487a8361076e0622096c4a504e21b2c0fb8e4f063e081c070812d0322137c638818f08111296138883f03ed038672780e0870f353c6ab8c3116160e1c6a9443d8daa48b440587cb125234ac2b18cec87bf213c32143038b6a32720fbc39904e20c7c21e81f70d9e08dc9b693cf0902520c0a294f3036e171c42783bf0c2e035c18841f7887a07dc4dd80ab074a206a0fbc43d04e20c0c3a286d5101620243e58fcf03ee27dc1ef8cfd1ae6307a1efc571145a4a741f889d483ef1d1436a88091f9e204437a83df094a15c40fb946915ed12965148d73137d0f7e3a286d510123f3c40886f5101612942b883df1ae61f2c5188c6715fe4a741f78fc907d612ac80843df87be308c24f8c1c894b1d1436a88091f9e204437a880b094a35cc3ef87cb1462319c4c1929d1f920e1c1f584ab202228da252c3df138e270424fc65128d111e664589f51372488c61f8864887b09c418f86cb0c4208dc240866d290610ee2e390ae815726242b880aa87df2ac4a348adf15f2488c57f43df92ea15c456f4303a38a0504165c2332ab50b1e2558258831f11740fd8c9d11060c7c06f84eb0292558caee818e84e3019c13882c304e226942bc802085870dfc099808f012248a4ac241a78d8e19b42e3946f054615fc2c286170772400c17181a685473f6cb11427184e230620bac89f02ea3f1a138c067073200845e182710cda39741308bc503d628ca138cbc302661c0c2188a1d19c22f84a0f83eb146631241a181e52b61094626f8c711c9e008436385c713960c8c19288c52baa12dc12841a5a0060b2a0bac27502ea12e20a5d25f2c2d045e8138a1281d3544c8f58fd081c3041c4e540699afe4aa421e806881bb17040f188d28157158c50a4079913643c4320404b895e0fb47d8403fab7a1ffa010c04b0c3e012c0a5839d004203743a0807b00fa00fc022c4c3090e559c037403f81ba09c4134826f073a1d0403c8399009600840a580e30f4e1a141dd8249080a00fc03383ed07be39047a08f551ef239fc0e582c7054601143b1897c807f008420280dd04e209a4137807d00f60e743a0804b029611e403c86d30732038c3d383bb0666092428a80e10d1e03a41a186ab06460c943218d9f0c820a4401980d308c6061401f80ab0f4d03a619f812904a6023c0838b710c810386316874107761a5c21d866502ca0d0c35686ab064a57945d4857b01563d547bc82c701d10376025814b08f201e43698399073a008407187a707760374261811707de038434b902700de4d441ec868308160ba4103943081c30084025814b08f201e4369839907761e9c1ce80e301ba0fbc07084c304da0c0c185834300de0c9408c94fe822f0e741cc851509ce03842fb8207067a08c2070c33f08310376010849f07320eec1ce804b0042052c07187a708f2101428a81ef0b56139a055c9a507d901e61cc83bb073a012c0a5858101ba008407184790a9602ac3a0807b080a1e9c124826f04d209c403c80670aea0fb47208f411ef20a8c4c08567160901e63a084050a961e9c1dd83330a2a10ec34780e1068645cc38c94c900f200fe7208f411ef23bc473f82a3007d038620287a70a960eec21d87410a0e04a40ac816311e2094c0d294c9011e11d416180791c823d547bc8f951f36038408b40798f4e0eec03c40dd8a960b4474184c30b6607142be822917c502ae3d386850492101405581ef0a2a1294033931507da00c40158e411b5e0a5c3a7860901ba) (ReplayFast.packedGroup 6 0x643bb40df808a037c0a082330cfe037c18f8107024201140a0822f0ec6220c36880390b22164c932913d0eee08cc59c847e808b00e409080df008a04ec24b8531063e04cc8d684ff10621a941d5817300120d7c0a281ad0a7a1514482413b80720484022849701be01140908107007204cc8d681e502761d142138e4f0daa202c3e58386884f04cc8d681fb143a220c18f841d096e052487a84a5098e109a252c3f5204e109e9908426827704cc50e810701be46b40fd85d10862220c18f86cb044e1abc324808d01160eac27b88410d71011601c812101be04ec2988c432336071444180a3008910f62c2860e827700e4090810701be0c7c441813b04620d6619d8045022f0c2c08b433b814603d408b423189861b2c2c1913d08fe498c2bc846a8277037c4418121020e0c7c01c813b0e8a1b545ed880b10aa27c403081e50fbe16e48d68129184e08bc3b986a50d46585431b81e28277153c441831f0d96129409d880b0f9620e442a89f100c239943c0858d03ca00cc8d6822f05960d8c1af81b70e9d04ee36a902f0d6e34342b48cc482430484381813b01be04842988883026613fc270883a827704ec3a280df024204cc8d681e5020e1b5440587cb0462217c1c3837e8463329c91688b28277037c0908107063e04cc8d686cb03f6192401c88ed01be0484083831f026646b436581fb11062374113412181be10f409d8107046254b410381fb01be00e4131826d04de0d044ef833b080a0c7c331844701224eb49d2935109da13a4298817302de04840e2835905da43e2331c6630d4a57542bd814906ba05a40b785b105b9198e18f835f11560514650413b81be04ec21ec31f0462098ca41413b835a04ec6578c428277041c118866303ca277c21e86b70d6a04ec2b18cc4887b10f445646638af2277a118c23101be198c3688773046619feaad91c48cc7041c11889df0cc60cee33f8c5306761bbe2a185670f1d19fe3a28a9713864f7c36a46638cc60cec2a1853d13da15cc64246638072037c8d68129110608c418f810709d2111caea86a50d5220e42e444e9952e2ba48d08c66846308c42bf89de846300e406f831f020e46b436582d9035a101411883630596056c0ac869501d508c636582d9035a1014335822f04d213a42c28579046202ec01585d126bd08c6365815b06c216ac373823089d3153c075868f16c249b41aa817084ff53cc05141918e1a0d72090c68f04fd041e083820703f6064401c80df024213a41cc81330862166c13186630cca19fc3b283171b3d19fe0a488ab2aca55b2331c3f51fc631dc3229017002113a6090819101be041c01c8399040e07ec131834103650c5e0a2801083671ddc3b28149115655b41ae86a31c5e06cc18b840d8452190a090c0df03220484083820703f600e4206839902660f8c20495d10b4e3332090c31f238a05040a88663046604a4274812107324e12206c191020e081c0fd8039073219fc206851504de192c347833b01d612062988480881b43f420686ef199919fe06f8107040e098c33f82530c861a8c455467f81be041c103839904c606440fd808f23da405c06980d706ba052433f859e8ee70c7c1b190b90ee514ee348864284ff03ac19d423184ce1a5a083c0df235a0c7c1cc81910072220c099812905c2198c29d8777020e1d9413f822f03c608c426189f0846308c49b5840b08fd08c634b94250462121a3bbc02b081655f23b2c10704fe00ca331c883063e47140a08145045e041c3c3453b83220e6401c80df063e46b4441812905c214ec0148031045e173cad986410bef198c2f7453b83220e6401c80df063e46b4441813302520f0412982e10a7517bea4f859f089a2e2a29dc6630c961a3c4ef859f18c6120681e8c6687833f6c80b953511960d72170c857020e1724352961508c61184019822f03c60a2caad835d02b205343a7827283c300cc231848a832300e406f831f07321b2c33586611c22090c1db819103f6081c1fa81f708ea2ce4ae88341002e277a0c8c03901be039e8d686cb04863844330866b07320c7c44181330252094c0fb8fdb2bba0784018948305c213ba067c6610782033c34b86a32a6a505a06fc0390042019c70886610322037c1cc81330a760bbc1a1820707ea140c24085531fc6039a240c2071c2209ecae8867e832300e401080671c22198436485910b12164c1cc874f019e1a5c0f58719032209bc25b834129c10646010866122f2164c1dc82e3282e173c35485910b121b2406781eb1c221d3c98a841b04e617dc0c890f681bf120440180de890300e4033839904e3008433083f503f609c42408553019e1a8ca0b91ed01a609bc38c92fa8aa7130c25f84af282e1a8cb108242895f47b40698596890307ec13d848108c63332240c5790cc20fd470884b70252163466442718cc20fd41388481019e0f043518ccd282e117c8f680d320151206261854e8783033c1e08ca284e315e42a740df807200840338661073209c406f801d005a00c419185cf04a60d0c3208fdb05160b84ad9823113e22fdc51242e19c2211842c7874f00ee036206fc3990042198406f8343025e04a412990172a6a1a5c38c94c884e30e643308191003a00b401883230b9e094c1a186411fb6059413994250d2a153c2a984870af256ca0c8c3990cc2037c1a1812f02ca)))) (q (q (ReplayFast.packedGroup 6 0x1440199263002a105a028c031045e01440f140e7863e0ed43658243076e09ec073412181fe0c7c1da86cb021e0fcc8d6861f03f6081c0c481210b2609ec56783dd005604b43bb427b8cc2384459c83f4831309ec3c086490ba21ddc276412181fe46b410383f30c3e1b2c18f810f007204840c483150a9e44f40d682d91982004c9c3926309090c5618f8231021d062630f86cb063e00140d682d9062a0624045891110a6250c1d589bc824319840904315892e043a07fc00501fe15fc01e870301fd037619180dd17d903fe19f80ff06290cfe08783f3142204cc19f827b1c9e2fb41a181fb2a5a192425284c7097e163c59c860f0e9e1b9413182ec894b1b841fa433f800a03fc69241218aa60fd207fc10f07e615e4741861f06fe130c07f833f0b0a160c3a786970cc21b84a3b841681ff3a0c1bf812101fe57f45128741200200bc00f8479a19e53fa07fce830c3e0dfc26180ff005e0f6424187410dfa53fa07fd0010cf5037606e80fe87bb1e1c0198765275a0f7401a445f826600f2219c1150bcd0fce1f6862087df04cc1a186ad17da561467043ed821e001450883ed0af200f21f6c10f14220f9e0028282878313cc5784393800a34921c3c6ab0a160d2e20085e6862b001401e4147808a0fcc0a3431395fa158c582410f8732043a17eca2f0ae632d2158d4652c290a7e20a88c284fb05641ae4271999633c420a8c4e846b31042b989d6844f32f42b98a3c83eb32c42b98a2683130c7c8d681fb0412081c113417b87da05ea0bece6111c9053e63c8d58828f453c121410f800a043c09986ec827f16142c1874f01b2132450f413b97a63542087c005021e04ec09f86ed007f137c01f91ce827f08248e386ad0d560c942f395bd2ba904ee00286ed021e0e74002811106fe32b2025c405035a310c2a784cb0095043e08780050dd904861ce82ef04e20d0a087c2c3021d04464a58853119221f447288c11241043e0028cac82070304a2b40ff9162595c42988c90f9e22e206ec2470a422faa04dc2fd062a16ca022cfdd043a1ba201cc1b5031100161ce8004806f117c3398640800b00e430d80390412001418f91ad0732011404d80370bce55f435187730466556c1b0810f039e196a01bc09b007208240228a69006e001418f8399235a01641fc81290206187c1fc805901ba03fc354957b0cb5040e0a883490cfd03fe02c80dd0206310c457873301fe1a942e4921f072612aca23410382460fac06e874500b21b54405881110121ecc37a8fcf08f203fc26a86a509ea17241f788f481ff0164abd9615006610cc117870104e503763a280dd18a61bbc0be40dd8daa204440486f51f9e496405589bb07de488c64885631a55026e01c8209008a00148d6809b0bce517cabe85c3110604a40194051a70e014400980a308fe03149bb409b8072187c01c8209000a46b401b804507320c7c365887702520fe402c8a690136177c36586af09de15e4670955f0065026e10491ad0252050411780330afe3382022c03700720014104831f073246b4022809b0c3e179ca2f86a90d46170c441812900661dcc39f81d7017a0514abd8269099e0d8441a815b01d5026e01c8209000a0e648d6831f026604a402c916328c61a942d395d500f327744914045806e00e41048005235a0c7c1cc86cb076a011430f85e7068e0edc47883e7110604cc09488e90cb5011600286cb007208248d6831f00b2420c0998406806f00e41048005235a0c7c1cc964719ae170430f8059006e29a41fc80410d961b440948765045e078c022815906ba06ec4154045851608bc1a582730d020c4c6ba949e8083016435794bf0eca08bca4182cb03c613bc18982b1020640aa01bc209235a335c02c8399026604a4a3183c111a500161cc803900ce591c66b804507f21004285820914d217040108333238e04a43b280ff0b124e3c2c881110a2615fc002807d04d203742c9828b01b1001603385890802591c3b281c908da170403c862d0ba609240908fc5045a099c7fc913908ee11ec0028157029e041408f40058a0e05c4979811901b604ec0028041006e36346b685408083387c1e28e1c800b001439c873d0e761d3438486fb237604fc1508041013504fe71d8d711c7200ec13e413b82763cd41e28f368277001439c873b0e361bec09d92b70c12368209dcdfd027e37a2090c61f01ba0a2c291813a806f462c01b86090df21bec38d87070136112c14f813f1dc100160fa8005007635b207fc0670072335c02284012c8e0fe428591c702521d941048a690b82187c0108121028e190c3208d751f8a0a2c23b823502ae056407f42358276058c2d989f0828f019c2e0814708ba1b8408a41478ce619d430f964722723f140a380c100fa055409d414780de03642c284d0827708d40b84121807201141048a690042326c2a740458732011208ad0832591037e35686a7012e15e4af140458072019c2e0820919ae591c01080450d92037c08a8c5509f24e3a08ac0590b82591ca31900f022a323a06fc6c906861ab42c480970b2249c2022c0390412019c66b9647028e00e4104806719ae0084a31900f008a0d0c02c88d30b4e0a4433a893c808b019c01c820919ae518c3f4900f0c3e170435686a7191e01640278c5104e60554a9b8fef02d100e601c861d0732011438180de820f) (ReplayFast.packedGroup 6 0xbdc1b69583175e0d4c5f942cb962230dc51c8d611a6609e40bb82f51dcd0a8e36385c70cda0a8c31588cd0c2d00fe165833f002a40d4b2b861903761b1c00283b901ae0e4c2cb86df0266327c01f4393802a0cfc81a81bb0772035c20d86670d8e04cc2d49584867f0b2c00a86c7000a0cfc09991cf06fe1b7c1f7803e86ff393c2df843713950cfe1bf833f1a490dfe002862b002a1b1c2c185bf06fe51bc20d8617084a04cca94437f802a15e42c182cb067e001433b854d142204cc2c285050b321a640e2811101b10d661878a4b158229f44b68a8b15660d4e13c81771dcd0cfe165806686472ae42b6896a85df2adc2b689688597005436381a5028e549a0d2c0150cda1b1c0d28251800a18aa0d2c1a5127909164af89ac802b0e7400a420989b2135c4ff40df86da2a6206ec0dd17ce1b0460240dd8d861b146894015802a037c10480dd0d5a2f5c3c0957b1466336206ec5790412019c14180150412019c06f81330d4e1ab427f85ad01b9037e06f820918fd037e06f80050af2082403389e114de094416582f503d2003c1224209802a037c00282ef0c45037e00a80df067a0822148d1c913e5082619283230d561ab400285e708020fe42d3850b03ae18a404680c71d06157c2cb40df802a0cf406f80150412336403386ab0bce10dc727811084130014177862881bf037c19e801481bf00542bc86ab000a037c033811114de179c21b820881bf1aac06f83c2802b0054148803d002a0a4460c42cb80ce0b2a00ac13300290a4600a857902660e8a13ec56112c9091661989c5048a30520fdcaa912c62aac5498c6d14f5033e4b085670ae22a7200ac01505b1030e00281fa804303c48678172802b0d0c00a804b0186336433085c1004235d41a940c380960d0c1088201002a001498281e5142254a49df84290186019ca9683590522033c2f291ce819f019c128827d0215030e70885e5002d005616c8343000a084402580c3019e0cfc2bc801520010cfe01783d9144a03c423c40cf8bca57f2061c579019e00145d180c300ce0822067c0051746033c2bc8005002a019c5608abf155a29d45258a7d154a16f4360831d256a4fd435040158b820052067c579019d0a4619f896c819f0014061806714dd030e0028ba3040219842e080cf1ff200bc14880c301a6552489f81550b5e05a21a9c6610b823fe449e829108c20d4a1acd54308cd0d4e06184cd2a910a468f6952505210cfe5608a4b14fa2a645468ad704f202547164315957615b44b642e181a60a4216cc0050c4d09f603382f504fa0b2caa282790eb2424c7e394cd0ac22ff2165c36d18110b0e552857112d90ab6559856315490826104836d0ac62fca13ecc33175e30a460a8c350442112404a8f4f0f163892128cf39149508265ec820786da2a920fdc825239d06ce22e88be8313282c50b40378d2e42348f7848700b6094a010c661040217047fc8021006e12ba096d529150d012e00286288043033c00ac553282e55248f64005873200540258bdf0042012c2c48021009600142bf8d24809700540258021063e1b3c11b93cf06be06dc0a283bf01ae0bac2d488b68097005430e812d031206cc10381fb06820c7c00a82370c360ed41ce86c7000a0b2c02584190c7507ee00a82370d8e22ac30d81fb2359081e00a84df1c9e22da096c005040e06cc09991cf07d600141ce8e4f025a062400a8209007e2fb41a181e50c3a09442ee87c90fa6424c3af8901008209ec95a82791f82303213dca350ada350a128ca271aaa2c2409d8d37185e30040df82f9055908260d980150c3a09420fdc005009607ec441831f073a0054363854f035a44f45b38ce1198222dc019801307ca1212103c189007906ce0028d25031300540c4831f0d9e08dc1af81b3110622ac2bc8773028a07ec27587ac83670f9c42f80051daa0dfa0c4c021000a06240d3c579050506260c4801500420e74130861b0c3a00141bf83ef10fa232449c894f12960794a3d4189873a00842bc8005002a00840d3811106fe1bb2096c61b0029048608783cb00d1043e6d48bcb15c900561cc801481ff13cc2414041930215b45834015825a048407f8041002a00140c4803d073a043c09783588313187c020412d824203fc0878041002a00841ce8005235a187c1038359007904860908341024203fc020801500420c7c0028129025e0b84141412181fe043c020801500420e748d6861f03f6081c13181b281ff03fc02080150042043c24b84271c9e0e4a07fc133021e03fc00a8021073a46b421881fb040e166c00282c31a49039eaa08c828083039c1a08621002a008409080e7000a01041ce831f021e04b43c08129025e0624019818f90a615c447e4189845e171438081e304e6087413e412d87ce048609980e681ff082453440e7802a008438a91ac8083188400a80e70266043c010831f073a00141048cd70b82591c1fc80410d4a11bc14140e7802a00841ce810f235a07ec073845d193a1aa4351957b031d039e1f38015004246b4103820903f6043c1ce84310b36005401091ad03f6081c1ce8352802b0e7409080ff063e1b2c08783f3026600543c0858d06820fb4094812f00a21ddc3a78033045e0b2a00ac3f301fe1b2c090810f01ce04cc18f887707da04a40978341002901463658bbc802b1b2c18f8777227a)) (q (ReplayFast.packedGroup 6 0x11746ba85fd17ca12740374197849e019c2e0810106b20dc431482cf032e11746ba8063090619cc7e2861500ee13421b8c35902022ffa1acc24f020215e41674197878617043a0819708f609cc7e29138862f305c127c101049e0beea6588091f9e204437a8b250c7e1894149c651052647f20e5c1cb256d093e03385c1236a04045ff824f00ce0f0c20183fb0b8246d4b23857905a32edc1478b98849f0e7c080c39d020104d6652881c825b08ec29f4101802a0014080831f025a04d436785bf0c320c3c8d681cf0732179c8e8908322c608241659647028a487c8e28b270956056c0ab94c911fe1ccc59686b32969082611d869f279e534c0fdc14d105507768a994e52ae104d61bc8134815302a481383d4826b040400a81350bce17142e18005235a073c09482cb03ba0c5a09ac399009604d41f58101002a04b40fd91ad039e082429882d107f20bec62184c32336093c0d7815707de149a17dc1cf000a05448e2834929e652f4ab8817085a304b40028a908413048c00280152362202c3d98a91153e0b4440d851d0ae213d426b8962826b0014096862903f60e642e0812d0202001409a8401041246b4aa4824f236220240678fcf2395093e00a8531046219fc6214231a3362fdc0e281190905082623b868f127907ee00a8005154e15c44b7413582021704096946318ee32248d6412d907e040208ac68f1fc624f2080c03914d202ea075d64700cd00e601c86ed0072011442f8cac816b54d42224039982e02d435680050266561401c40bb800a042c2b880a4816b04d43768135182d02961bc948880b70bd47b1403f85f62a2a00ac399002a04b401f805b073a050411d831f093218642bf859102a21c0c00280a521e617ec0c98513293102963338619000a46b40e78231059501e6263841680b7001400a803f0e060c7c0a886cb0835013612e83cb1af900fe1ce812d016a199c30c80150cd60c7c02886cb000a01e4543803f0b1a15e41bf81ad26b210942a79681042e0064097804d01b205cc08080ea807f001409680150cd60c7c0288103025a02d4002861900f22a1c00a866b23da549c800831f00a2097c0c286670d96160c08a84ef07ba0064097804d00a6016c06c8209144a07149e780bb0c0606b400081390a62029401f800503f50456335831f00a2001408a4079825a02d43338619002a1b2c18f8005235a073c099812900f216342bc842d2d022234118c0bd2a7a1ddca954079825a02d430c8015063e1b2c002824f235a04cc0e780510cd6040c1188078849f171c127860706e102d61ce80b4822b2c0c0998019078102d616c8015025a19ac365831f000a02d45b4835f115604541ac83a30682005418f86cb042208041f683ab000a54f409685e52afa05cc37387fc87470054365831f06c6056c2a78af3239d0d6608a8015063e04b4002866b00a2040a0fbc68f01d5045605a8341002a0c7c09680b50d9619ac02883d3022a02ec2bc83a3226104562bc80150d960c7c002812d0cd602d45b4836302c2264c29883d30b0604e41008211115601440c281f7022a0d64a9e908d083e196c8c8848508d2135437681fb87c20f9412a81fb148d0f964c789fe87c31adc39043598d960c7c2c1835f00a2402c1ac43d3816a0d4e2a685e50a0902d605a8015235a04cc088c00507c902d600a80b50af20fca05ac015063e01448d688f10266073c096866b0d9600141b1815b02ae056405d857912f2026c2d9808f01223844a9e916302221a3c41a80b515ce2cb429e862f03f504b61288015063e012c096857f0e06474427289f0825b0e74002862b002a1b2c0258353025a0dfc2bc831f23a20b4c67089de86ff001409986df06fe473a096c39d025908660678379008904b61a9812d0012005402586010682082693683d302de05a42d68208825b04b41a08352825b0d4c0258015063e001409683e1005200641d191d104310f86002862b0096005418f86cb06be22ac1a9841f07c21b9c9b9412d802a0c7c002830f06a6012c365812d0052006405e80cb229208642f28a11085a20d403f8505099e264c090412d800a00541a9812d0d962e843154353802a0c7c02581cf235a04cc094839d04a21b2c8e885bf0866179c1a991630af221dc670869f1771106e29484e50afe27c21fac37915210fce8d681330d9600141f983d30dd2536c0de903287e70c7c0028b1f0a5206f4a8c43ef819208e416541dd83ba196c064824087db196c27643e7905a217208ac5e3022907deb2381f687830864014951f0a9a209401083c087cb00f41bc8a9e87bb001489042bb8576027c34343a3804e00ac277439389e603fc24685b286e3199c3c9936e86b31b9c34b41038206165c18680cb0d0d02d605a8e212b42290c5228a4108ea11c21a9c5570c19092e4bd8d970496369200ac39900290cfe6588d290892354217bc45701b10b2e094812f00650a8e1b68bba84132ca47fd41d583aa45aa0d2c6750ce60362053c053014d051e1b68c04802b06940a380150b1234920d2c379002a162400280cf0e0600520a3c57f002b0e7400a40458b4a15cc489403f841227b426d89ee8073268c1b88244802b00fc00a86c70072051ca938067007a1b1c0a3952700ce069a01cc03f0072069466c4039800a00542bc86c705460114033830f00720d64165810b1e72) (q (ReplayFast.packedGroup 6 0x15404f82bd056e1a5c25c848b02fe08a20d0c4df0342404212cc64b04b10c0e26f845d08e657541f5802d0606175a066c45d019916664d5856d0b3109f64d0856d04f916662b089a88b2716642c980050b370dbc53545998b2600142b9810a8b272c641ba8c568b234494ada4039813600e42c8800506f228122c8c0390136154e1ba93fe89f354f47154497904e4df2204c22f290500e601c8409000a20fc1fa440988620d9c27c8b6d0a9a234426f890d007215e42ba809b029610249d38375092e2d5227cc4f916da15ac2b9800506f2259a27cc03909f215cc2b78553002a20fc4fe455386ce15e496345518b0a0694936858312b913e601c84f9107e13e42a1c00507e913e601c8543064e10c41b38e4f09be56142a6934f0aea04c43d68375092f125c27c4543813610c428983668a8323ac3b6453f8d9619b411b843a855307a415445278b8e19a201cc52700722932294c275298d149e1ba800518ae1fe2292c37506de2c72290d43d085e4a1a28ec0d305c61032289c54d190248f2285c64b087514062db943489f346c446d84f9101623442db87cb0f8113e65a68573132912de2e584b689ef00bc5b744ef800a251a274c0052aa10a562e5829489cb187c51144d98a0e1e32267c5cd17b902fe27080be821b1ab408643dd87ba444a265c5c10f7912de1968c8688e3203c9d5406582c60192230c26310090f56336946e832f0c9ca2691d08137040404d812d0c36203c0cb83670202186c2df85e707aa4cdc1fd844487ab15bc529412d8136040430d880f025a15ac52c83a38af20d9a1bfc3270762272c38b412d8202065c04d84610c36203c15386192a0604b41d1865506fe151429e8a5914aa0f54434437f94ca46c440885650ad61bd452c854d08de0dd41bf43a38b7e0f0c20183fb173e12ec1048668825b065c04d84610c3604045328619101e0a9ca8186cf0b7e0c9ca0489cb14aa14f48d888110dea04b432a8bbf06ea0e8a096c3270b7e0f0c0968b9e88df393c26f88d10e5e2e7a222ce4f09be19a21cac0c52b0216a2172ca5114b107761ba8b5e830f0dd45a1409b8202026c5b640b98d960c9c1d8965326160d8417281b081371184080854d088a11bc222809b032e02e42c28579030d02e6080819708c2484c05c8375092d02e604d8197064e04042228461242610dc2a686d510161d6c3ef86290172393c26f88d1135e24341fd8b99045e515413a8285072a0d7409c8375077a07741f0869d0c664d842388a3a888b1184b2383c307f6100c5cc81970976026c31481010b821114143839e892f077429e8b3083bb2d142b9898c8137040404d8b6c83af0dd40eb409b88c204042a681dd013611be1f98366854f0de442c409b81360e7a0eec101032e118415381dd06cf0dd446d41dd88060fec2378e4f0af20772172c327092d061e3658327076249b41b3834702920b940c344afaa1a13f224cc6af167a13fa24bc4df269e272ca2483ed0b86100c24e41dd88060fec24c8b9928ca196c30f81dd092d0a9e2f386a9054d12763b491ce8933060c4d74497864e153426f89af139615dc637839103c608e41ad8ca924a50fbe2a483ee88f313742a4850088e32b4c5aa899d012a46ca222c22f0aa10a1e117853e81370f0c1fd84032c8e2e642a68287088a11c404d923c88e317043238b871ff111beb238b990a9a0a3c7fc868f069e16ca234c375077911860808430888b3fe434882c0886f1adc35a8ab488630dd4623442d82a2152c0b7442994a614dc52a4427aaae152c1349600849725ec1258d8a8837534c27e43f3ac2e1d7446883d910790fbe26e876d2a260f961fd84fc87ab16fc5cf821d05290a5e28985b2852b0ca434f421d8d9e087480a8297052a3f7440381df01ae5a04b1485250b5102e605c89e687a705440b7960b009e54020eed03903b90ed61da8346879705442a5871e878345f429443a396fa15945a8437f966e2df45df8b8086632a0c29e8a9a847f19847fc41a3a6824da451540b9834602e445a89e313b6193411f40b98ae6159405c8a0d0c9a283a0ebcb6b0a8a51720cbc10114c6019c30d861f0786075c1fe85c10202065c167832188ba0c846ba419780ce17041e181d707f2065c99c83fd2c8e0404167811d88ba35d40318287006613ac2af811d0ea50bee3f6860883af065c01181d705f6040418bc3751669075e0808a6300ce0f0c1fd85c1032e4cdc17d8531062e591c080861f0c361b4c0eb8bcd0eba272ca5f833083af14c406b88cf050e10740eb94bf09fd0cc626f839b06625754143899708c22f947f687ea85f704045318101062e187c30d82fa86e3163c3d5431782020c5c2bc8bfe862f040418b8b18832f04040cb861b14c50d3e0e181c50451065e0cb861f02022932168c6952a6e23e20d5c17302de06ac0aa416daae203e40b64197832e040403383c32c8e0b441fc8401049d0b4660b81970202019c1e1964707f6100c127c32f073d065e03385c1049e065c168835913490b4660b8197849e301c0cb810100ce0f0c2e091b5164a18fc3128651069e0b442d182c8869f2c6436989cb062f159439542d18aea15f45e6424f849e065c080937b0a8614dca68857f069d093e0cb810100ce0f0c2e091b507f6100ca2c941f2c8e15e4168839e832f019c2e08101049e065c167831706b3) (ReplayFast.packedGroup 6 0x1fdc2a1c4df0836150c9d3872f0ed1150e26f841b044a0c9c3d6453f86ea0de45309453147d0b8e2e98620852b0dd45c28acd28a62e6a143c29505c60a1c29f83be8187030c2a18431018700442e980c30a9a19d4002883f026620942824677a96616ca33ac0c30a9a174c00880390b2223441b340c38022174c5b68005107e04cc06185f686a30054002835085f7096c17d46718d9e12ec1af836104762212288c511043e5232333c0f1227e03f4243416d82da05ba2eac37506f22972290c5d507e2521c0ee8521294d198e15f84868c2f131404f8305143d080e101805c8bf70edc59c40518066107402845f786f209f2195c56b08e104260f88109046622aa02ec07b00b901461958149025601445904461a9b6485434b401180460e7400842e5962a57ea032c37915450046172801114aa1adc0328a530bee1184a8196090caa122c23cc56f08e101960088a550d6e0a9c17285d30a9a17dc49a862b16060e6ca81853d074620243db84790072130c05f919b035e019416e805d0dd619a223cc1e5245a1954159952685cb0e7417243518d661adc1bc8aae85cb004415385d305ca553c0a885490eda189c1a88423065212ec23c8769169d0b96008954f0022118415385f70d9e0b942fd950314aa075c53286b70daa40f4404881b0c961edc1d086eb0c2e19544f283eb0a0613f4098815b06c2256c2ca46178b8e265c0f5899f0ed208922fdc66b0cce40d40dd8b390d2e0c0415e84a1090517de2e980110c4d118600884178ba618aa038c6cf279e0d7c30b814d00e100460118010859b08dc2a594d52aae16042bf89250599102e1c9862081572e342d94011800a174c00880ab0d9e08dc23085fb020e0e4c306840b082e1e041d693b8882f0bfc11b86cf11560704139807b0e6a256c175944288170014306840b0ba6041c0b884f3018a17dc1938455082d17de1df94d30bed182e21d86710cde05c2205c0d3075e0f6e0a6955b06b90e8e1ba8b74872708dc31b85830f2e05c627980d90f56027c50f4117875e05341ae94bd02e102ae0028011062e174c3108393020e0e8c23085a30c9614741318233045e045c0bf903d0155045e2e985a3060e001408b86330c16047c05095fd08160f6c2fbc60f0c19147626183070a3a18cc1cd82dd06ba05242fb827302c205748cd463381a6035434145f783820afc8c784828a3b05fc2fb4461800a004430143a385e2180a1c9c0050862004600284610d9e187411b83a3072614742a680bf0c2a023c04880c70192032c1cd914b077e109400886168c2b153405f82370d9e22ac49a81c10b260bac30a8327096e24fc3574615877e52f40a6861485d7035c17593448c2b08dc9e7817100f612ea2c9c2372886534c1948b968a3b1b3c4558ce1073614721c9c237000a174c0d686370a7e164c2a685790b061e5c05f846b072655f41f58375077a27944474593ac32001411b86cf1156338428ec7f70837137c3c0872f0ed21efa1d1c237000a174c1d18b6d0a9a147406380c907361cdc1df841a8a3b00e410181f9046e1b3c45580050ba6070420e93a70c290e8e00283a316d9118600285d30c4218cc2308e830986168c2a6839b160616cc25488d50b264434341923d0466293a230c6330ba61884002843703ae0dd423086770a3a098c1348233045e017433186752839147600283070cf609cc03e807b0a3a0ef4a0c83eb283a23440b291ce8cf700140f2826f245a0ef415a839b099d118600283070d9619ac1cd86770c761924131826908c2017404f868700a2256ca0e46779c9e225c2b088928c770c1c33586cb0c9218dc31d88ab0d0e2ce40fc8203057e00cc062964924a919d61cd866c8ce70fdc7c1466d845e09a426f8e4f0f0211846138769013e05244c8932102d1198e02e839b087d0176050813107fe017221fc41d128207c4351835b0cbe1da421f81688cbf0fdc0f5845b175907c620e81090656052409595771321042620e803302120fdc0f5845b23e607c228ec39b0a3a0ca44ab451d883a25040b28161143a0d749f780330a3a4e144c844cf83f207043b4814902d20d7420794bc856b133c1fb845b056a1212324ce59048606ec59c463b8cd609cc31b807d0d0d18de1db8b8a8c67174c0028b6d0a9a0e6c30ac14b06cd03ee1df80fa8c1f55ec2bb80d88c1b0dd44c5460987624c2a301c375105117ee0028430894f023c25345e3a7d24fe45ad42c78c9e238456a82c7103d173613c947c8b9307ac321828f00650f3e4d788d080eb0dbc03a85c9002a300c1b780750b9200542bc83ce8b97552408c45c994ee00143124599834a58fa239c45d2c2d01d61b780750b3211cc2d48075134916a6002870302662e8a2c9ce8323360d3c1cf861d0b4511ce1b78075079f0dd43b040bb93160ddc06740758b26174c05d806708e60f3c72784df07361cc403981a1030604c4009807488e70e6452643cf800a4dec61d800526f602ec2ba8525073614dc8d8880b06de0f3c56340e3933215c45b140bb8b26019c22e80bb08e6585c1f58531236240f4405864b0f961a6c6ba40bb81761b5c9bd8569059215d4292853701c6206a2d2d17d02dd0f3e3e58571130a0f3c94b449782ea35d43bd864b092d01ce50e84df239e089403945a389864e2a245c4c30cbe4d2ca93417f9d06130c22e90110906))))) (q (q (q (ReplayFast.packedGroup 6 0xb34ac2839b02110176010805d0ba618842a689450326087202ec01100420b8c02e813102561cd42e9854d0143011426f8445274e052a02ed22b0ba60a1c028d23d00890086010812b026202cc008839509c201441cd863b045e00cc3c08d2480a302cc270802100a20e54909812b02620044692830712b60e6c61381f9045e059413986a302b2078c1ae82812ab50146008802102560f4c1ca40218166174c01086cb04fa19ac183861d07360e5450e82030c9218ec25d822f0ba2272c028402181660e5450e802100ba473c281938709c602840e080330736041a02ec0b3073600441c18021072a18741bb8d25143a02cc183875d07fe19b402e826f099d01761398161204a0d72010c395143a02cc1c1861d00ba0ffc25d839b06620ddc50e84bb004200cc20e80e9046609a421f402189be0084282438381660e5450e922705ee0b8a1bfc1f9045e2a04083433183f2256202eca1d0a061ab427181c100ba25641f140218d46008217bc6cf046e22ac0e0839b00ba04241c140b38ba60e5405984e10d96001430e839f064e0ec4121930b06c20dfc11789450ba2056c50e428d8256150c310427d8022174c1ca8d25044b287426f91cf044a256c310875504f902ce00880b31a4906462068229051a0bdc32040e9829206444c840b3872a138400883dd24260ebc098895b01d202ca115d06509090596812835e81c3137c3c28504816704ac09884df000a0104a0380b30d46141413d80e108520cc2070c5b903da137cb0a8901088e0c6c13c85db268d02ce4ad80050ba6228c07080b304560cc4a9f8672816700140598c2707d608bc0b243af89be13841ca801107ba484c00285d3143a473c11283eb03e21a8c282833101670104a03827b120207b405991e886634d3c01989cd045e0ebc198953f0e5201ba059c7c9212602cc18d8279298e28f2282cd7500c61cc44e681b50f1107c626f8225143a12ec3ae9213000a228c4e58505045e08cc01985d1269e07c2282c35f06c605340b0833128620e349c244e1872a00442e983dd0c4110a61fb95f48813039c6af43dd8d9e08dc45583d38a8634921cac01119590dde0c984dd0a92360427b83d282131384084433189be343a10bcc2916fe173469841fb98522dfc6838d2d063607b41e841098d5a1aa435282371fae510c175955c820f08bc94094d303f61c3a010c6af0b9e0422008c021003200a400885d30662085c153883f020e00e2198c5d30022008400c8029000a086c19883771116174c083856f110d0dde1bb82cd24250dde045854d000a21c404780391d062f54710962f0a7a3832198c021000a0b9c19883518ad2222a198c0211c9e1fda173c375112d09f611b93ce83cf09f41bb941c804300840f38015238a05041738399077e160400881e700420de400285d3019e2a7a0f3c5d30022008406781e70aea18320f3c5d300220084067860283270ca420440cf819e484c62583290476520a067c4dd0a920544368803903260f7201bc3990986001441f854d10be097c8cd80f3069e00da032d07f00dd00860f3800500420194061c379066214dc54240658042079c0028379019e0d4436a880b0f96030c00885d3072a07945439359245a17642da842900ca15c44b54429a4861dfc0314395800a033c18f80150ba60e648d681cf0f0204a4165862706471eb439a82088043079c18f8015000a030c00885d3107e0e6409983230a9a56144a285050d5200740e880210e5a01c431343238186079c0998005002220fc0f2839906a20e541bc8322872b14c43ae85f686471b54916880b04fa1f2c181832283cf0e542908a550852004435b86d510161f2c52985d32a060fc42b881e70bb9127e1ba81dd290e2b2424f94a68a430e5406180110ba60c5c2c985eb086e1b5440587cb06ea14840d6867f086e1b5440487b703ba2d5c2bc92ff16b1148618b83750a4219ec599452186ea10dc36a88090f6e204437a87db10161f2c2e985210cff0fc42b885dd253a1bca290c43703ba2d5ca4392ff253a24a49ed8b5907d6148443f83bc8bd7164c1ca85eb0ceb15e430645eb80220c5c1d188110dea08dc36783750c3a17ac33a867b8ae2261a33ac0110d9e0c5c1d188110dea17ac1ba880b0f9649342b883bd0876192c071946912e117ae1ba94a7290e2b24a3485e38c96193c21d83bc8b270e54301441386ea178a1cac0110ba6104c06183950b26153458184c3128a466c0d7801d005a433c3138543136258442cf45938826295435b95030a7a1b5400885930baa296440587cb0ba624a42b681e68b27104c00880c30bee150c9a7839e88270e540618011082604662a68b03098625148cd81af038a01bc25081190b3e48f41cf8157285d104e2c9843703ae1b54008841307d61fdc0eb8593086e0e5406180110ba6473c09885eb02ca079410d922d03a6099423445eb89be08cc117849d1f061e0422c8c6f1671104e40587cb0bd617720b2c8d1239e05941398695082517ae40587cb0ba64a74379856d0bd5164e30e8395882e004406185d30cea0a1e310821d8a9a25141178329005a007405f86cf0b2624d42a193cf05d60534279821d03a609bc1438173038a433c1ef8af0850f15340ab85b2843b1cbc1178329279e1b3c0f18287043a58641ca916904e605742d9467585c6030c36782371156) (ReplayFast.packedGroup 6 0xcc62b393ea861715342618945035e0ca416e86270d9e495a179c01100424e5c14f825d002200842e98215272e09840c882e38ae611c20c8c54d0986466c4a281af038a007401683290c4e028c39a854306460644578429f8ae25312130c01104c2501a13ec373149509de22e85050e6257ec35586a3078109860108a59002200842b6939684bb174c010862a842f193c92242039a1e27c20fdcd7d04ba3bf2076c1fb169203b46c241fb84ae093412d8d9083d703641149351141105ee194833082cb256c276413f9a8615ac65b4117818a115c25e806e821334f42b58cb4819b171c211845b0199036e0f6829e819b0fdc1f4407d8fe6207c14940218042004403e40998a96054493b857f01f6582a03ec18f1c9e3b52010c109004200440d3807d0736026403e832702120084002801101b603340a8854b21b632ec2be8950819b045c2b886ed133603345c98981147a275c5038a2f0ca607b43ab829e819b130c2e98283130228f44eb8a07145e03340f68757082a07ac32588c2822f174c67f8cf1189e2d9457e8ccb0eae07b420a88c30c96239c37684c303d6033414140db81320424010801106b6004406d8571145e28e451e89d702ca281a06dccff19e233ec62781651995026603e839b0c3a0044002802102121b3c166823700fa4ee41d0809927a215c406d80f789ae281a06dc1390ae2281c2b88a3d13ae0e8429a850c813333fc67d8b6515fa332c35e81ed0466589c101407d821200842e98099022e07ec18380db0b0a06b43358583027e1a1c0b8857f01ee123403e8a13080a47cc09040db813207ec0848117004200440928cff19e230841d285b70d76174c06d83eb02f657f42238283199e05fc67b40db81b6175a0fdc2e3022f187408480990042004408b83930dd9045e00880210212026408b8011024b15c40244117846e0b3436785d319fe33ec61094f9022e05ec67f82cd19961af4a7c82370d9e0b1c67b860b01a60f6a08bcccb0d7a045c67b841111c1045e66586bd000a2d9418d8c4f11ee0a6c316843b0c9617e436d84b1096a12b440f882319261f2c3ba86f50c16175ca63868b033616ec17985588133042401080050022026408b85850cd6160c09f874f01b2024c07b8e590af204945b2856316fd04960928563042e2b2a092cafd14da51f467b41178042001400881250022008408480990c3a045c1ad81fb1822320c62f8c7515d6316418d84d703da241a0fdc00503f6309468d8b011a260c6c3ab81ed0b6e241c278865683f70fc426b90d10a6a15bc0fd8b0d15c216dc18d905283f7158c0f6929703f61f243e890930f6a13d419b8b4720a6241c6ad85b51abe30cc65a852900c5045e67f8cf115fa53e435d81ed1252036e37b87c88133008400280110ba6045c0d6809901b604965b285711335036e01081090afe004406d83f1002215c44c092970fa61dbc4e281ed0ae20c6c29684f1140e07b41e88a2e81b733c457e8c2103da0c6c1ad8ccb07a215e466a4099822e04240088021000a02645b285630af22dfa04cc109059a174c08b81ad00220084002826104fa004404c85630af230a204cc3f10b0a1e5c2c180d901b617a436b856f0ae2158c04c8579159502660f6929701321f4c09287ae81334a5c3e587f30fa61d7c0f682f9247251ec7e094690556123c13b80990cba1f0c385427d8ac615e4699426199f62bf461081ed28f6098467b4117821200140088117174a2b445d38b2f074a09f45ce86510d7608ca13ec0050d9e0b3411b8b730d7a178c119411780220424010800504fa0c2c08b833906b715d4141433986720d6c6198c1102ca30921adc75707060d6c58083771a250e0e63a8aeb06ef0e94328823286b7135c18d83f120a616dc1ad8b0c822f045c6b28d5d294630dc2db86bb0636195c2789052861733fc6788cfb15fa30841d2876684fb004408480210d9e0b3411b827d06160ddc62f8c2516020be40f6947b2942142c68b43778022008408482cd06161b3c11b827d06720ddc1e383f10ae20d6c4c0437798222b841f882f903da4bbc2b785630c96193c60a8c290c2230d21adc6bd252e1f247e783a50db90ce62e98c83162630e41f8856f03da51ec91c893b197a358c2558cd301990c2e367823717f209f667f8cfb19962bf461094f90d7a07b4a3d8cf70a1608ce69f94688407142c67b41c18742146ca7c41658a0205863ed87d910461fd4149415980ba2b62009c0530025045e6638cfa804b0ce401241098042004401e41078ada012202ed46700d501463658608804300842a6800500ba2c0c028894523360074117819302320c1c0fc837f04e6058cac24051804200442a685d300a20e6c0a5804481d31304254869680a30044010805100b902862bd804480a3028411785d30a9a0144098812b0ed2107427e85a701d102ce0a6891c8143174c2a08b0300a202842a684df0e1e05340ab86768143174c02880b31606153405084fc81671504581854d00fa058c0ac85b306ba06ec26080b30b3d02862e980050b2209cca18830b022e03642bb804480bb00842e9805d0142102c2a689450326174c30a86208143008405080110af20112050c0110042017405082e281d30114119854d09fa052c63783270aee420c06c835b197502ce0a5857712a102862e9854d126a02cc09880a08167)) (q (ReplayFast.packedGroup 6 0x4f40c9854b00f70f2c27b878302a2152c52f842d00f600cc29783d703e108960c987830a96087452f9600843b01ec01983f903e309bc2f340b18a8e02c209ec1030c3e040c30d81f1027a010408180b98d960e7c19383b10af2014405c83610b820524131843283e304f4081805d97f601740f1ccf10ae228ba02ec05d0383332c2b88a0680bb1bb40f883cd0506049c2aa946900ba2e4a09fd5c31cc60c2a09ec1030c3e040c30d8041020604f42a685791766011209ec041020615345d98045122a137c91e825d11a2243409586a70d461ac41fd8bb5173208bc0f182fd044e09d403e86510fbe516c09e8573130228d4119828f074a271209ecaef196e08cc147950e8207010408181930f060d6a081c00f027e289c081800f144e010408c813c827f003c33e800f0082289c310821d027b15cc65841278b820d62081c57119d103862aa8ba71a36357c67f8c391ac6102486884d7063616f48ca404181c2010400640e18206038402081268207040c07080410ad20894b1b410381c20104007813c81c301040e08c6a81731b2c17940418172296405c828d0082003c5c1861f11ad02e6146804101720b5407083310c32175408183ef29f5040e2a2902f10221f6c35a866b0d96295420a823f0caa16f42b485f314a6087c2b5863708e204fc081423f8d961984121823f127a0edc1d895dd0942155c2cb433186ea4cca16ac2d50c3e0386146800f019f15b444840b9819e038414680b929f509ae1bc94ec819f033c30f80e103260104070826b1896322a067c0e1051a15a4067421586ea2de20c3c45d2ba903861468545042a03840c386190e8a1b5440888090fb63f3c3db8a6514aa17548508415074214442274187801e0384146810986f2296a070c2150c3e085430e828d001e03842b48b5c81c30a3400780e10ad6205a070c00f051a08542a287450daa20247e78109111221ac07093ed08d1038626f80e1030e1412084c28d001e042210ac041051a0b542a28d1904290b56146804105aa15a4a5342d580820a3411282d4861752bc23f42d5801e22a2146c28d0082351c52c800f0c3e34da146c28d280d0a8635e82a0851b0dcc14642a1a7da56a49ed42958ada289a146c3150383508c1988cad038200f213ec051073d07c657e8571130107061fe945f239e127409881c0830f1a8c0f840178c362cec00b404180820de40c3413f827e20ca0c3c04106e6501a09fc4df027d01ae13e8ad0808301040358a5881731df4909406b80821a14007828d00d62e0c30d921319c6104c0c3858905aa40f4325827b10cd01ae1468603052a003c020828d17062db430d806b002e02e214ac00f00820a345c181d707460b5430d88110dea1a1414a88091f9e204437a8292844b08945b6406b85422ecc00b85310daa20443ed8a01134e01ac9f8428d8082003c69b828d0c36484c01e428d801e34dc30d828d007a32b400b80b91a490a366a58b07001e34dc69e865128d21fc47e7828c802f17041fe883328be082c20e80170cbe1da2150c6b70d6a3432146cd4b26ca186c69e40418d0a003c02085690ad60c542a28a5308e2296c59d8a550d6e085636a88110dea14fa09fd3bd287101062b48041027e033c3018b3b16d9033e00780cf16b904fe0208b6d027e01042a2856d0ac20a3430d85450ad212cc21b81dd0daa204437a86890d1a02b4325821504f6514c57d428d87fa517c419820b002e1da401a844708b6116430d8a0f27122832112c3fd28be20cc10580170ed21fdc0e0c459006904fe020856b0ad21a14007810916ba205c146822482130dd4a1040418082508c2c4800f0ada15a40208a27195a28f459d81c115fa0be430d8569091233c2020c56d0616186c2b685690ad60a841858041066e0ce4084813f02b2326219cc0b928450cde6658cf702b233c205cc3fd28be127405c8780808315b41858cad0b8215a425980411f921fcc3fa875b0f32508c03182751f8207941e191b507d6310c665844319e10a862b68331147a186c15043318ada0c2e0078a2685e70c9c1d883b4854315b42598757288a28ba126cf3d04b609346d28f4d01e2486471c82a11ecd09ee2e08d7484bb137c468890d07f612ec24c421585f21d0a0e8c1d1171106f618d83a506f90006544800112d1064612081bd0d2500861fc840109750046030800f8ba600440108191001e00a400c928b0732232400a8955028a0e741d284f910f9003e0c8839d042a003c0c88021002209ec12e42eb8d9e0baa13dc4170ba600541a0827b104a547c376427b86820e6401b827789862a1c9ac84870cce014c5c882dd0ce109760c88011042a0c7c00a8399235a20fc0e781290646223414142158042174c313400f83220e740c880150042174c10a8a87001e47140a084e903a20024165839904c1003e01082150022064412e803d03ca00541cc8315120232b4692804105ea003c26f827704f508560c880110429098611e835528a1085622f91ac832300840088e03002209840c88215133615e42b38b7e842b008400893970022008413081910af20cc20c8c01105e6266c19b819104ba0044010826105e6266c2e9839b06160b8a0c8c01100420bcc2e9821504c2266c2b98b530c56064419bc57116c90bce0088021272e0a7c179825d04c2004401093970ba615341cd830b0296) (q (ReplayFast.packedGroup 6 0x1de532859f01d21a4415c82af1ff2026c2508655032e194c7db406582122052030c00b00460094450806100ca1864012806114b201dc36580cf0b8a0ca44e585610165033e0128065001601dc335806114b2090431b832b07fa033a03bc02500c2296400580772c8a0caa077ca5529f9033e41982bb167d02e606780b880ef01840128a590206002c1958a6500ee003441983fd041e1da415a86550ca60a8481e94fc80cb002c0308065004a22840ff964501dd013612b804c823b294ca6240b38166555208dc3f900660524a5f816c80cb009403288a0820f05245bb4077801a29640eb853929f9019607d802514b20cac030800b00ee00941fe8503073604ac20d806482071754a8e40fb804a18a2071cb4b0bcd033e207815f04822dea05dc2bf090902e60b489d1001253cc1ae40938d52170c36884bb02a600ca03ec5c503fe179a03bc6a9266e1072032c1e71a490186012800f0212003c40a80258016008c01240418e9603ea012c0250c3e002c012804100c2003c0328077102e01f453c8b030ade02ea03ec8170f5214f48d888090f6e15bc5ae854d0736052c10a92ff0c3a02e203bc061001e0094032800b00821ea429e86b70c3a185c2d180b90c9610f420a8a79236220443ed85f5043e1472020c0250c3e018400780cf00810186012861f00c20094005800f03ea0c1c00784c3144e15c42b38ce91a52153407494e9247a25140d7817102c608bc0fc943080c3009430f800b001e041c69b4025801601841028103004a026c419867500fa01dc0058061004a081404d883301c501f60058061040a009404d883303e101de00580610c36009421b8205013620cc18b86d510123f3c40886f500ee0a4c0ee8571012501de0058061040a009404d88330206185c30d85c10aa20c8430640258016040c0308025174a2fec30d8d5d040a153408d84af1ac2100c1fd85bd03ca12ec1179561050209d403b82851aca15540de8c36804b002c08180610c36081408e811f0382069c0128d5f0d8233fc2aa8679174e10246b184d70b7a3f440969194804b1b5c31c867900fa078c20a81250bce00941508b2c824b1d5c2da81610bd900963ab83eb295e009203ec125189d009620a8f4700fa1ecc012816127b500961de802519ed04f61de831b186904b619a8f46823f0474081800b00c2186c08f85510c2e1bb208fc6ed0b820c84141411d8016040c03082050a9a06c408d84af08060fec0f284bb045e5584142828100ee0dfcac282b1008901de365835f06c60abc2c1807722b1046e0bd85c1266e0792081c1030c06040c01e41198b824ce408e410380160184102883301df026c656406180c2003c2a9800f03e902ee5ae8ce880c3018400780bb027a224205dc00f0cf901ee26b807a80c3002c03086210726185205cc86b1a9901ee20a86510d7a488c1d2881f10421dd43dc87d90f4a44bc287880101dd01860078061001e010403d8a790d96188411b88ab0a860a542b0821480f7003c00586d70c420bdc1cd87810311019644a8d1080832e0c69b403f82361aba005c00f008200fc005854b02a2019408485170796026c035834d09ee089c2f3406580ca010400581510a9600fc01c8193188a0b3403d40658082002c0c98783059a15d42a5800f09ee22b41e58224801702e401f800b0082003c084812d101e15bc52983670a9a1794468400b80ca003c01f80b902121864020800b0d960642005c03f0172019400781090c32175452a800d0a7a01042618a65001646c4a7488092a2a294a032c03f017209ac1988a550d6e003429e86d510221bd40328933101d02ce1ba8a5680cb003c01f80b902120104032811f0c51019601f80b90662295435b800d0a7a1b54135800f02120104532806514a602ec0d185bf0166192c3278d750ca902ce40886f528d101962a683fd10662514b0986290cce08ec05994d3073e01941d684f2817302e430f8103001e154c01f4103801e02e401f80411122046409e40b9820600fc02080b90072082c0fe843103cb15345cc841d07c902e6081803f0082186c0d880b903ca068c0f8c375136d068e18b83a310221bd42b8860d024e024c071c37501c5024e0d183c50125079618b83a310221bd424f41b18a9a2eca081c00f007e22440818573102d040e007803f1122040c09ec57116b9040e143804081271a2c8f28651145500fe020803f0afe010401f86cb027a040c0498619032319ac5818579032209f20cbc65508e22a54224837316fd024e020803f027a024c08fc579073e0c9c1d88051032e0f540d84093820618a201fc13d020601049d7811f007e152c28b82e300d718640a892a108020084a41823b0c0e14ba01fc11f027a186408193af05c6040c020813d00d6206401f830f023e16fc9d7800d047e4a840f2903b0cce090c25584bd098a1a343f9875b0ae20aac15294c5012609d42a6846f090a02cc0f842438e26043a11fc3fd053d01962a6846f00c9089eb2c816c823f040c020811f0c524ebc17193af2336153414f411f820601049d78629023e130c171411f8082040c314800b08e215cc9d7400b838a070c037800b2a5e54c486c8493044e0d72005c1c500de070c34b93510016047c1a7835d21ba089e0a4839f259e4fea0f8c3df08d504f6081800f10290196a4f80648207040c30d80410206) (ReplayFast.packedGroup 6 0x32c06480c70122023492994d30abe012c7418836804f0244047886f0c5e252a012c009000a00040078011001620fc09983528023002400a80090022003c000800500160e74a9e86cf028a0eac0658311004a00240028001003202f403f839d2a7a591c1d58399063e032c727883f026628440b984cd106a2bcc0904011800200240078005073a54f406580c9018e02f492981450756006403f8011004b14cc2a794c8802300141ce83990116023409983e704aa0de4429400b90c60de449c400980120044000800b059a0324063802b004e0064014809924ee1db409b84268023000400780110016186c0008037004a48d201bc02b2a261db2004c001001e0044005861f0002002c00780110c3600040048037007215e401e88fd0ac6248201cc0370002002c124800f00220d1401e80390736017201ec09101160c5c21b8e0d2c5e222c36a88110f3615bc443921f090a12ac1f5844306ea227201cc94f114e250c48888d912aa232447e853500f500de000800f0022393c46f836702f90026000800900160004007861f0021003664a894a80130024000800b854e380a004c0090c36000400780108013002c00080092c8e0034012c35105cd004644c83751271002e000800b11be0042006c00d1285004646e8000801b252c488894f125e056446c400b8002393c00796548013000400789270ac215a448b8e4f11dd0006000800b063e0034a4091c5028208ec1658399002a00241a1400d80021b44283800b063e00141998345001a0e7400884ef09d247140a0870302a204a42e281d904720e64080924f0316179c8198015062601040c69533297a066c82295711ada112c0a194630e3a1c8c23687070ee20dec026825b03f6387477080e52229004618f80050686080410880930f0d003616c800a800300940008619006d00260048260800300dc012800b0d9e0c7c000812f025204cc008873508320034018823b279e0d7c0ad815705d602aa006c00b000a009401b8129025e0d5c39a813300221b3c18f82cb09da04341728b152bfa00341ce8a86801b0c7c007839900720e7443b800c800300dc012800b001e001400a86cf063e0e641a1839d04be2a1c01e93cf06be05348be82dd077e3f84347911701ae0bacb4088bb0e6a1c1402985030002103c13b8bc8800300040328255144d00f6007800b000a009401b839d063e0d0c12f86cf0732005411e9693001202bc0298261164e053459f8bc90dbe278201bc00b002a0094005831f006e474401e85bf063e08041cc8208807b002c01286cf007a0c7c165908306820014950403d80160054005831f006e0d0c1088201073200942df86cf007a1d1c5b38070807b0094367803700160c7c1a185bf0d5e0b4c1088201083a001410c831f068608441cc85bf073a1b3c2f28421007a2c5401a403d863e0d0c35782d304220e641ce841f270e09fc01f403784a2002a012c03700160d040058025007a040441f86ec807b002c0128101073200dc00a839d000a29a409781290cb6179c1f594af07f218a4165803d098601848cd81af0462055c16e823906b9018631484c3024614c40ad82c300c201ac3d884f50ae203da035cfcf0f6e01ac68d8d5f252a320a035c7570e921b7432583a1074a1a5c1ae897f273901863148c4f19e233fc665827115fa0a8417a8cf7049a045c85886911aea167a01bc00b063e009400a803700c201ac1a182010422079400283f503ca1bb2035c31f068608441008399073a001426184610bca130c512833b211a06cc08b85ef0d2d0186025800a806f01840058025002a00dc18f8343073200145a5814d22fa01ac352820280d7002c18f8343000a2d2c0a48211002a00dc10083ed13e101860058025002a153c01bc31f068608441008399000a1074a9484ff0172052420f4025801e002c002802500c20de433e402580d6002c00a8005073220fc099839d004a00dc412951e804b003c01282ef06f2289c6ac8d11029e34dc17a90a1037e4a32035c00b000a188a032c379000101864b48571154100965248379161100365138c2f1a520cfc09d81771dd5002e03080770afe009403080770016003c032800d00d611c403080250aea01f2035c1510a9616fc36780b1267201ac0ff8b4b0ed619641a4955b0dc501de007802500ca003430c807680fb15940594077804a01840068077023a01f42bc8563016501f6005839b004a003403b811d0ade11c405b800f00ca16fc00593390176003c0128065001a16fc0058077023a15bc23893390d9e01f42b18165016502ee2df85e507f20084338866929e608242758ffd00fe1bfc01940b7804a01840e2800f00ca00342df800b267201fc0e186cf016e041c067807d254200cc15f80bb0c26114c2cf40cf8b7e1b3c2f280210646046a05bc1c302be16c402091d10042198c9504077801e01840128065001615342378bc101661594238400d801e01840128065001a152c0a883cb242613dc52f816d01c5003607d802500c201dc08e800b001a0bc423c400d804a03bc03b810314ca003408e8535252a1eec40991b10ae24eba03bc00f00c20094032800b0a9a2f043148b03073601dca7484c10d1e274c05b81b908ea167c92083ce80ef18a40818fd10a9a070c5e0800d01de105403b854d038627e40e288d12c2e26bc2d785df0b95)))) (q (q (ReplayFast.packedGroup 6 0xe34176822d1895023e03c809108aa11642ad80d7011e0074196940b00e202e40dd874f0d2e130c23b8b39076654fc5f8802081af0244353839703761b943a7861d01721a5c26180e12a7d023e30e93ad2d1a116422a8091088e1abc193832f011e15d46258020811f023c1ff849c811f019c06e80b30042130c2bc857b0e9e1a5c3258b930b7a2fbc3f087e30fb2208c2f686d901cd01e603c845d08b25a341c780d50c3a023c357920f0ba1023e1cd807908ba1154b46838b01aa035c30e901508b2023c35180df0af2163c3708697098e11dc144849d0041037e22a845d21ba1a5c26180df01c314649c8802081bf4054a9f8b8b0da5035e30e9015011e513c3a7920f0b1e06e42c5932281ab0e6403b40798722157c26f807909060346261802080f30e6c1c8838b00f2028c037801d098612fc347855f0d521a946ba86e924fe034c88540798722157c26f86a5071e01e2067c54f02d5032e2b9857101be284410340c9864a107c1c340c780022cac00080c7136a00042b885a917b1031e0008bfd0ada26d201ad38701464e3401a40c5800218fa061c66b0d2e17ec93640bd940e10544eb40318062007c10d40bb8a465762049c1b5012608a449e40b989521b9ca8b40a58b3a165204fc175214e4c6a023c00126f60014052403d874a17e2014c41f020100860008bcf02220da44144007800e170410288330042177c2da861f0c360014023864b0092022c01180b3007a027c36080290bd9011e1cd80070b820814419861b004202cc2da861f000a008c045804700024dec31f809f0a6a135c326813d0e4d011e00385c30c361a8c05c9513073617042e282d7040a20cc01080050166177c2da861f04920a6c2e980230092022c01e8fad1e8e3dcc02381cd03e61ce482f80290bda17c436192c5044500a63eb87d90fbe1fd42b88b93005233ea01ec03d016502e61cd820510660084002861b0166001c2e085b50c3e1554011808b01c21d5c05c86db10421f6401e85ec817300047524021800e170401c4007840a46d400384cb007208148da8005009200042b8937a800f008400080070c3e186c10282c11f8a0e6c25391b5049211b42e980b9004a15e4033867907763a942aa8f451efe39140e58f5a81730014167403d882a027a003c001040a46d42f380210046153c62182c1000e186ca57861f1f8a09cc01e80fd09a100f6002863f12e6022c04f82c9082a12cc7dc4007840a00841cd8023236a001406b80c501aa001c160803d053200b40c28a5f0002019c02480b9038e310c2a788408173035406b84a709e615dc578403d88ae440449e4007807a08142f3847d00420adc8da84cb01aa031406b861b004652bc1cd84a707f24ce430f8005017209a405d83b9017a071c0ae8583000d02f62d98166800f019c0038ea50aaa3afc7d08fa70a12027a05dc0d501ae12ecab0821d0e8e052436594b68173081430d8023000a09cc00080d7048e00b452f81aa807b08148da8023000a153c2bb8001059d008615e8021007a126c241403d840a46d430d80b90f56008c0c78005007902e610291b5000a02e40008c688173008410285e722a60af424187190b56538a010c30504ce08142f3915305fe0fe48da93390c3e186c0028091055e008401288cf0c86069416783b709764dc2010c61f0c36008425182de804308142f380230c3600840208091035212841b84021840a0abc1cd809105fe187c30d8021068e12840dd87aa8043179c23d809107f24ce401082db077606dc3ca40218bce11ec048933908da0a6c05c802100ce15547528f451c8a0bec6db40b9804602442f386af28aa0d7c275855d00ce28842aa8ea500923a1477a81951c8902ce00089730166001455f40b783060782059c001028d02360008a72801328640468008816318041748b68815f000441740ab80022c8a04fc001013314949ab8b728127156cad9408d888210e47ce408b8116023400083752c7902360008b16811700040458005105e2eea045c001000a20bc1b68a8c80fb00045dd8a8d06d62d0203dc001149901de0008a6280e30cbc1cb406b85a61c92032c61f00ca179c81c91530d2d019688b8ff30d2d018630f805d8002016e00a8a62809b31d4641865318f5012e5608abf152a4fda020c0010da500fe00081aa80730004033402b83a6086c00292e4802326d445c85710ada00445ec8bfd17e62eec22e85790aea15dc5f3802b180a105401f8c0d098605fcafe90130342120c0378adb07d6300423980f500721774298879c807f301460786850c0a17f42e08c00805715b45fe801117e615c45ec857b08ba22e48c18113109e13cc07f802b2026068404f80d08057171c45c857100222f645f991b508ba15e426f8d751802044c607864b0af600ac30784f301fe207c0d0809f0f960c0a01cc1ed03d22cac0028a74806f130c12c8696805715d435f86d880531a2481b8630804b13941fc861b0b82046419040118ace26d2007c1ed063609e48f487c90fa6424c3af8a1b070100362ff91f28017299c53f40099b6210d46d940018002002400591c5002a0512005c001001200141cc8015028a003c0059647073a0034014831f004a00440618b2723a204e426a83e080530de4430400daa7a023c4378955119221f400683a500b500460048005000202f40088015028a) (q (ReplayFast.packedGroup 6 0x2c0068619016600bc7e8861f007232dc560803f01522c3c04a8e23044200c201fc0190016006c1cd854d07e500e630c800d0166010c2de86530f8e17b2017ca3513ae28f41508a06804f006426f800d00161bb200fc0010da6568a00cc61f001a01dc00a8001264e002c00d86190096031a006c01b0071002e030800d0016466c30c90710a62130c00d8019014a009c0518741011e007c200861f094211ac2bd8013005e04040e782dd1d4a139c0268053177500be00d86190986009c0478019014a1284051801f009e11aa013c00701390066006861909863a0c00d848315e212842bd80190602161c34b4019944a130c00d8af10aea120c2ef801308020f64b468e830c320e7c0208724801b00342f28a24801b006c15f8018801701442f2800b06ca2892005c61f00a21fbc30c801b0016130426486950d1e0004531805b260a019c0e1820d0732009ca9683bb15e9002e30f805d0c3e01dc01780a10c321a5c00d863307320b7430f805101621fbc2f2833d001a139c03680010015003600691eb258500be30f805d005e16b430f80510fde186415c952f216217842cf8079073e0cf41a084e902de02ec29586ae805f16b4017861f00a21fbc15c953d01aa0e7c16983410b4a157a017c61f00a2006c3f780a7057254bc2339539232200bc1a085750b5a00fa028c051000a04040008333018e032c085404b86da012c562404f80260e7a021c6bb0d82346a019c001181d00c60008c08805300043fc401bac8e006c261802900d600cc014801b0b82130caa4861f203900a630f80290b82006c2619549258200a400d84c30b825524018830d00671704157853a8063006c261848308ba2894018805d293d00c6014830900360fe420085c10986591c01980c9049d00a600d84c30b66152c00d84c30d2e00c4014848308ba076c31e85c10bce0fe420091b51cb2187cad59647293e167cab8844d036a01c41cf8101055a03b400084508053006c2e080310bce0fe48da84c31cb21a5c2d986190c3e5524b23847b0996191c03792190182010ca4f8013117a00b40ef81870d4a013c014882b06be00441b68a7d092e2b12029c36d00a5013e00d85c1006246d426584c31cb2179c23d806f2a9216cc3238043293e004c34b88bd005a187c0788a5f009d014e546903d151d013e00094fe808700cc14b8519071e5792018c01b0986396430f85b30b82591c2f29011144a57f415f80530146116ca4f803329e20324109401b80be006c105821100ed006e02b964700361a5c1a7803100ae18642e095ab0856017c30f809b003a2e2405985e7009e006c048805500b2007cb2381050126010a00dc05f0b82179c02a8059009e015c30c809b0166007430f8b89016a006c01895ab08561a3c7fc85af0122010c1c882e10309010e021802b1add017e02b85c10c3e017c7f3807f00ca396407c94e9015e192c24085b2815f017c30f807f01f23f9ca7486ec80bf017c050c61f015e08d2034c36d018d017e02f861f0b5616b40508069041a01da034c0570c3200c42e095ab0856179408780690d2e591c0ce8105089a0f2427340a180ae017c2d586970b5a591c04d80b5033a04140508228816b187c04ec39d00ed02464b680bd0495017e02f80572c8e16bc035c34f0d2d017e02b86190c3e16cc3478ff9127a132401885c12b56591c030805f08c615ec06c9241051601ac0f2840680d71704b2385e7216a0104035405f8d1e24f47fc85c1022a11942cf85e701a60acc8068399276d015e0288057003a0e641ce80b480af0e643488ff9000a015c2e091ef0bce0f64203839d0a9a0b4202bc691127900c601880518c3e01da019c297178e16ca018c031000a152c01991170fde16ca019c57f000a0e6430c8031041a1704b23851f0a2a0eec2f2854b0066002c0f79506806715fc0028399006208342e096470a3e18640e885150bca080405a854b10d20eec5d8813503de02bc15140318a9617042f380310aea0452018c5c10732591caa48005073a16cc0d782d1038a07aa015c0b3155a105454640138732004c03b40198986179430c848700a60cea009c03307320e6c00c845d0122017c0158031277a004a00cc03307320e6c30f803100321154394968d0c3a098c1379315013a163c2c4857900a202dc0ea80d70056468c00d8057277a103c0aa80ce816f06b4353832d0712228c37495b50a9e07da04ec39b00660e6430f80b7065a027498b95b5144902de1cd80330732187c01880190e5209b430e968d08aa075406b838b01bd02761cd839900661a9c451802080330e6c30f801900660e64018861d04da098c00984df277a228c637855f00560e3404e868f05da2ce204ec4a5011d004e009935908fd004e9ac8013090900ce01980798c3e0352019c079012200cc06a409188ba215c25c82650c8a02dc0c0866504522ce404e40198032393c3bb408f8906029403740338c3a023c1cd8091090611fc02a80330146029607a94e4806700cc2bc80208067023c048847f0b1e120c02a921f0736137c2c683f70e82157c3a781830d2e00cc370903304e5024604780790736130c26386950d1e02442c4858f038e034472784df01862ce42af83b30306423c1768269045a02940b484fb0455029605f89c88123130c34786950042130c76884bf09be31bc2af80a51672) (ReplayFast.packedGroup 6 0x3601280830aea007c2b38011006221a41f5800700e2003401580470046021c007870300d500ae36684dd0b8e008c04b400d804a020c0058575003e159c04e8547017e001c3a89001001a2f140328a3300370da4035400b8016020a008c025010621a41fe800b8aea0112003c007010600ac00580110c5200140144011800e020c015800b0022022c059801b0ca21aec25884d2805700ac01e4049800a01a201ec007004a0114289808280570e640158573005f01ac1b4804a805700a4003c0830056001c1cf800500b500ae0128041004a020c0158575003e159c1cc9213265d00ae018808b000e02cc041802b002a15e400f8567010e019c03584db03da01541e8864b063252a4032402b811602cc0158047005e004c310402f803e159c03782a100cd00ae01880b3005e00ac00f8567013a0094045808300c6022401bc399007d00ae0128e4f005500be012809b00de159c00f802b802601cc3c28320800f0e6c0034011811215cc0484007800e004400dc083008a15e4037857300fd00460458007005600441ce801a805701ec2b980708037006c2b98028803702cc35d808d01121944258803c8023020c02280250016144a003c0070092007a003c08b0166020c2ba8579005e004403e8095082a00ac03c80070ca200c400d8001014500ae0bf8036802302cc04185790aea00bc0458001002205fc1ce806d006d00460418579004a000405280b300ae00440238621199e111c0154011813e004202bc0830af202040038620806f011c059800b0b4600c432586910de200dc3eb403b80020192012c001004a00ec2b893b280774e84012c057004a00140358571010900261dd80a500110096047857100c1001e0418041015215e42e98685016602ac12480a7004a011c33c85bd013215d409f802f0bda1f5c3ec87df0fea516c91f80ad0d16111c255848308fe17947a3803b1b86001c3a0403b8076418414e81cd0e21026605480830aea02640594025ac8e009409340a78c9609ec05340ab8d0a18a204cc0b10ae202d2020c0830132010402d409987fa020c30d8057011e15342b388d1003d020e0418057015d020e00280ab00020da4601406d882a0262024c567009101a602b806c808f0004041805706d201a400283bc802f005c0234021802e008202cc01700b1014e00b8052809f005c02740b5802e02f2059c0170165004600b80108163005c13840af802e0c52055c017280d011600b80448153005c1414049802e0122053c0170aa9029600b8ea48147005ca6040a1802e213204ec01710a5026e00b8954812b005c6124093802e2dca048c0171971023e00b896c811b005c4f44089802e28e2043c0171301021600b8b648107005c6044081802e359203fc017197901f600b8c3880f7005c60a4079802e30da03ac017174d01c600b89c480df005c51e406d802e2a62035c017133501a600b8ac080cf005c5034065802e26d2030c0171549017e00b8c09181a193c607405d802e2e9c03080c4802f000400b40478002504201fc54d00bd00c60468005006100864da86c5140d005e033806b00ca591c2e080170042026c02e803f0ade011a02ec1fd00ba0792010c01700d60194020806906ea0dbc58d85711309005e01080652c8e01ac00b8bc280d701ec034c00500d2011c2b8803880d3001402b80650202080410880eb14220794122406580ea019201fc029000a00fa032c0ab000a0232031c01b26c9018632783bc80b3192c328805880bf017c4a2401f80c2007a02fc39b01e6466c1a7805e80c3018c002806080c70004002805714e1018602b8ab280bf173c016801d132e17241cf404d8a9a25142e7802d003a16140268599034a017c06c405d8416017202fc28b04a501761a5809a8087010c82d405b8c4e002c3144059ac4a02ca02bc36d06e60de406340558d82036a029ca39146a193c51e40518b8e018a021c00100a2010c1ba83791102001442d405186de010a015c9cf0055010e021887b00a221442b6892d0af2254c2ba890f0d7a0214043839b070a231a021c05110a215b4496857912a615c447d857311c6010c4a680810112020c04382f923661d643af90930fba1fec02a8635118e252422e819f294a0682028c8510ace247a021c85100a2002c49b80431292014c8ce887b0fca0e6c3bd8055118d010e02b891f10a2010c02d839f0026016202dc057123e21440bf80598ae6238a02bc56710a101560428087234a4734452801512a5010e002804310d9014e8ce87e50ebe014c02a88a5000a21b202ac083010e0aa2029c083010e46a2028c56d125900c605580311729013e35f84d91a3500d65e08034809b071426294e8806b02fc14883fd0262234401a404b80021242021c37300d1010646f81b0807f00042cd40398002042a019c0010c4900c6000933c805f1ad4021402b91be2fd2013c1f9096d000e3378002803f0004395401b8b6e194440f882110461f2c3ec86f5253a4a1c217868880330e9c119400d89ba0334293400b803215e430c861f0016009c00f85750031002e00c8575001a002c376801b0056003430f807c8057217c00c401b8032003430c80b30c3e006c20a802b10be0dcc5b9401b8c3e00c400d839d14c9006e00d800d0062002c65e861f158a1864059802f1fa202a458980951c46088401940318036))) (q (ReplayFast.packedGroup 4 0x1cbc2128477088e013c0048163233600cc10b80c48003020c012854d000600d4006800b0ace019c03884db0002019418e80470062002c0108065004a020c5a383eb2a3e04cc00d4003801a0094045800701064524001854d009a004423981c9003e159c044807100de00ec005856700ce1af4050862d010616843cf83a9103e208c3ba86f52c06575c13a817900b217e434584b5095a0b1402181990ab1000e001800d000e020c245839e8007001c001800b004a020c00a854d10be003c886919a801f00940028a110c5500361cc8007004a01dc0078083001a171c8a4800b009a004400e802d004e0a3c2e480510c96007c2b38067011201bc04386bd0032012a007c083001a001c8a48025002600fa006c025010600340098e83006d00361cc8025001a0104018400d818a011c041800d0ace007c2bc80250016005c03a809300ba1af400783eb0a9a234200bc39b010600342b3801f0af2000401280470b72153491e88d102460fac2eb87cb0fe6005c9da831900be51a2008c54d12890036003806b001a4eccb0c8076801b022401280410062011c005806700de014c35e800d0fe21a2c1e282c6801b1af4006400f8b72175c3e4800d9f9e1b62005c007004a020c91585470ea2137443486cd001615d405f801f0ace0274006812b0929) (q (ReplayFast.packedGroup 1 0xc2b98048800700e4002802e8003000c023800d004a022c00580070106153401a80bf006216e4000801f1c9e137c2bc857710be48f446896170022) (ReplayFast.packedGroup 0 0x2000c2b980290002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36441 : (runProg 6 (evenMask 217) (s36441,get4 s36441 0) p36441).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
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
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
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
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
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
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h64 h76 h78 h94 h96 h100 h111 h116 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have good : Claims4 f s36441 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3839,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z899,(R Z5022 u78 78),Z899,Z899⟩,⟨Z1757,(R Z5497 u124 124),Z1757,Z1757⟩,⟨(R u116 Z2646 116),Z6924,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z194,Z4255,Z194,Z194⟩,⟨Z1050,(R Z5127 u100 100),Z1050,Z1050⟩,⟨(R Z1973 u118 118),(R Z5706 u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2876,Z7140,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z369 71),Z4590,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1212,(R Z5283 u124 124),Z1212,Z1212⟩,⟨(R Z2186 u122 122),Z5789,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3357,Z7419,Z3357,Z3357⟩⟩,⟨⟨Z641,(R (R Z4935 u78 78) u124 124),Z641,Z641⟩,⟨(R (R Z1469 u30 30) u61 61),Z5396,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u111 Z2434 111),Z6786,(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3614,Z7705,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,(R Z5041 u78 78),Z926,Z926⟩,⟨Z1802,(R Z5549 u124 124),Z1802,Z1802⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u124 124),Z6955,(R (R u116 (R Z2713 u100 100) 116) u124 124),(R (R u116 (R Z2713 u100 100) 116) u124 124)⟩⟩,⟨⟨Z292,Z4300,Z292,Z292⟩,⟨Z1082,Z5151,Z1082,Z1082⟩,⟨(R u111 (R u71 Z2018 71) 111),Z5729,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7198,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z436,(R Z4644 u124 124),Z436,Z436⟩,⟨(R u121 Z1268 121),Z5320,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u111 Z2226 111),Z5819,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3427,Z7469,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4954 u78 78) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1553,(R Z5413 u124 124),Z1553,Z1553⟩,⟨Z2454,Z6818,Z2454,Z2454⟩,⟨Z3663,Z7781,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4096 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z966,(R Z5061 u100 100),Z966,Z966⟩,⟨Z1836,(R (R Z5661 u100 100) u124 124),Z1836,Z1836⟩,⟨(R (R Z2766 u118 118) u125 125),Z7001,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4408,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1125 u118 118),(R Z5188 u124 124),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2064,Z5754,Z2064,Z2064⟩,⟨(R u57 Z3032 57),Z7265,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4703 u124 124),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u94 Z1331 94),(R (R Z5361 u100 100) u124 124),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2254,Z5847,Z2254,Z2254⟩,⟨Z3498,Z7531,Z3498,Z3498⟩⟩,⟨⟨(R Z780 u12 12),(R Z4974 u78 78),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1604 u96 96),Z5456,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u121 Z2538 121),Z6865,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3741⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4156,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z999,Z5085,Z999,Z999⟩,⟨Z1911,(R Z5679 u100 100),Z1911,Z1911⟩,⟨Z2853,Z7068,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z337 7),Z4535,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R Z5233 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),(R Z5772 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u111 Z3254 111),Z7309,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4911 u78 78),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1390 u92 92),Z5378,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5869 u124 124),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3545,Z7613,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z856 65),(R Z5006 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1700 65),Z5476,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2590 116),Z6900,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3858,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z905,(R Z5029 u78 78),Z905,Z905⟩,⟨(R Z1761 u100 100),(R Z5504 u124 124),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2651,Z6932,Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4274,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1060,(R Z5132 u100 100),Z1060,Z1060⟩,⟨Z1977,Z5710,Z1977,Z1977⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7153,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4604,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1224,(R Z5301 u124 124),Z1224,Z1224⟩,⟨Z2198,Z5795,Z2198,Z2198⟩,⟨Z3375,Z7437,Z3375,Z3375⟩⟩,⟨⟨(R Z649 u78 78),(R Z4941 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u94 Z1474 94),Z5400,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R u111 Z2439 111),Z6795,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3632,Z7713,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3927 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z942,(R Z5046 u78 78),Z942,Z942⟩,⟨(R Z1815 u100 100),(R Z5564 u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R u116 (R Z2717 u100 100) 116) u124 124),Z6971,(R (R u116 (R Z2717 u100 100) 116) u124 124),(R (R u116 (R Z2717 u100 100) 116) u124 124)⟩⟩,⟨⟨(R Z297 u78 78),Z4310,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5157,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z5734,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u121 Z2961 121),Z7237,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z469 76),Z4655,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1276 121),Z5324,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u111 Z2233 111),(R Z5826 u124 124),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3443,Z7479,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z733 71),(R Z4958 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1566,(R Z5419 u100 100),Z1566,Z1566⟩,⟨(R (R Z2479 u47 47) u64 64),Z6834,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3690,Z7798,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4108 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z970,Z5067,Z970,Z970⟩,⟨Z1879,(R Z5666 u100 100),Z1879,Z1879⟩,⟨(R Z2771 u125 125),Z7012,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4416 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),Z5198,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2076,Z5758,Z2076,Z2076⟩,⟨(R u121 Z3056 121),Z7273,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4715 u124 124),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u28 Z1347 28),Z5366,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u76 Z2272 76),Z5851,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3505,Z7567,Z3505,Z3505⟩⟩,⟨⟨Z811,(R (R Z4991 u78 78) u100 100),Z811,Z811⟩,⟨(R u32 Z1614 32),Z5463,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 Z2547 121),Z6885,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4179,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 Z1006 116),(R Z5090 u100 100),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1921,(R Z5689 u100 100),Z1921,Z1921⟩,⟨Z2859,Z7074,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z341 7),Z4560,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),(R Z5251 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2125 121),(R Z5777 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7336,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z4915 u78 78),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5382,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6715,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3564,Z7638,Z3564,Z3564⟩⟩,⟨⟨Z877,(R (R Z5010 u78 78) u124 124),Z877,Z877⟩,⟨Z1706,Z5480,Z1706,Z1706⟩,⟨Z2613,Z6905,Z2613,Z2613⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3862,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z910,(R Z5033 u78 78),Z910,Z910⟩,⟨Z1765,(R (R Z5530 u100 100) u124 124),Z1765,Z1765⟩,⟨Z2657,Z6937,Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4282,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1070,Z5138,Z1070,Z1070⟩,⟨(R u7 Z1990 7),Z5714,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 Z2911 116),Z7179,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4616 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1231,(R Z5310 u124 124),Z1231,Z1231⟩,⟨(R Z2214 u47 47),(R Z5805 u124 124),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3385,Z7454,Z3385,Z3385⟩⟩,⟨⟨Z654,(R Z4945 u78 78),Z654,Z654⟩,⟨(R u94 Z1481 94),Z5404,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u111 Z2444 111),Z6807,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3645,Z7726,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4062 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z947,(R Z5050 u78 78),Z947,Z947⟩,⟨Z1820,Z5576,Z1820,Z1820⟩,⟨(R (R Z2740 u54 54) u61 61),Z6978,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),Z4340,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1105,Z5165,Z1105,Z1105⟩,⟨Z2042,(R Z5741 u124 124),Z2042,Z2042⟩,⟨Z3018,Z7243,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z481 76),Z4675,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1282,(R Z5352 u100 100),Z1282,Z1282⟩,⟨Z2242,(R Z5833 u124 124),Z2242,Z2242⟩,⟨Z3452,Z7494,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z742 71),(R Z4962 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1592,(R Z5444 u100 100),Z1592,Z1592⟩,⟨Z2498,Z6849,Z2498,Z2498⟩,⟨Z3707,Z7808,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4115 u78 78) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z975 28),Z5077,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1897,(R Z5671 u100 100),Z1897,Z1897⟩,⟨Z2830,Z7042,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z329 71),(R Z4495 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),(R Z5206 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2081 u100 100),Z5762,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z3060 121),Z7293,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4730 u124 124),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1379,Z5370,Z1379,Z1379⟩,⟨Z2295,(R Z5858 u124 124),Z2295,Z2295⟩,⟨Z3521,Z7584,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4995 u78 78) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),Z5467,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2556,Z6889,Z2556,Z2556⟩,Z3782⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4192,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u116 Z1015 116),Z5094,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z1928,(R Z5698 u100 100),Z1928,Z1928⟩,⟨Z2864,Z7107,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z361 71),Z4571,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u32 Z1184 32),Z5268,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u46 Z2143 46),(R Z5781 u124 124),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3326,Z7362,Z3326,Z3326⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z4921 u78 78),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u28 Z1403 28),Z5386,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6720,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3586,Z7668,Z3586,Z3586⟩⟩,⟨⟨Z886,(R Z5014 u78 78),Z886,Z886⟩,⟨Z1726,Z5485,Z1726,Z1726⟩,⟨(R Z2636 u52 52),Z6911,(R Z2636 u52 52),(R Z2636 u52 52)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z914,(R Z5037 u78 78),Z914,Z914⟩,⟨Z1788,Z5543,Z1788,Z1788⟩,⟨(R u116 Z2693 116),Z6942,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z269,Z4292,Z269,Z269⟩,⟨Z1075,(R Z5146 u124 124),Z1075,Z1075⟩,⟨(R u71 Z2010 71),(R Z5723 u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2939 57),Z7193,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4631,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),Z5316,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2221 111),Z5815,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3415,Z7461,Z3415,Z3415⟩⟩,⟨⟨(R Z673 u30 30),(R Z4949 u78 78),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5408,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u111 Z2450 111),Z6812,(R u111 Z2450 111),(R u111 Z2450 111)⟩,⟨Z3654,Z7772,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4084 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z954,(R (R Z5054 u78 78) u124 124),Z954,Z954⟩,⟨Z1827,(R Z5586 u124 124),Z1827,Z1827⟩,⟨Z2757,Z6985,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z316 7),(R Z4364 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u94 Z1113 94),Z5174,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2053,(R Z5750 u124 124),Z2053,Z2053⟩,⟨(R u57 Z3022 57),Z7258,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z493,(R Z4688 u124 124),Z493,Z493⟩,⟨(R u28 Z1302 28),(R Z5356 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2247,Z5843,Z2247,Z2247⟩,⟨Z3488,Z7508,Z3488,Z3488⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z4969 u78 78),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R Z1600 u96 96),(R Z5448 u100 100),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u57 Z2512 57),Z6856,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3719,Z7823,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4128,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z982,Z5081,Z982,Z982⟩,⟨Z1902,(R Z5675 u100 100),Z1902,Z1902⟩,⟨Z2849,Z7059,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4508 u100 100) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),Z5215,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),Z5768,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z7299,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4905 u78 78),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1386,Z5374,Z1386,Z1386⟩,⟨(R u111 Z2334 111),(R Z5862 u124 124),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3527,Z7600,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z849 65),(R Z5002 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),(R Z5471 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6894,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3787⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4244,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1032,Z5105,Z1032,Z1032⟩,⟨Z1954,(R Z5702 u100 100),Z1954,Z1954⟩,⟨Z2872,Z7121,Z2872,Z2872⟩⟩,⟨⟨(R u71 Z365 71),(R Z4582 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u32 Z1197 32),Z5272,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2171,Z5785,Z2171,Z2171⟩,⟨Z3351,Z7378,Z3351,Z3351⟩⟩,⟨⟨Z615,(R Z4929 u78 78),Z615,Z615⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5391,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R u111 Z2430 111),Z6764,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3594,Z7697,Z3594,Z3594⟩⟩,⟨⟨Z891,(R Z5018 u78 78),Z891,Z891⟩,⟨Z1744,Z5490,Z1744,Z1744⟩,⟨(R u116 Z2642 116),Z6918,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3840,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z902,(R Z5023 u78 78),Z902,Z902⟩,⟨Z1758,Z5498,Z1758,Z1758⟩,⟨(R u116 Z2647 116),Z6925,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4266 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1053,(R Z5128 u100 100),Z1053,Z1053⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5707 u100 100) u124 124),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2877,Z7141,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z370 71),Z4592,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1215,Z5285,Z1215,Z1215⟩,⟨(R (R Z2187 u110 110) u122 122),Z5791,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3359,Z7423,Z3359,Z3359⟩⟩,⟨⟨Z644,(R Z4936 u78 78),Z644,Z644⟩,⟨(R (R Z1470 u30 30) u61 61),Z5397,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u111 Z2435 111),Z6788,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3617,Z7707,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z938,(R Z5042 u78 78),Z938,Z938⟩,⟨Z1805,Z5550,Z1805,Z1805⟩,⟨(R (R u116 Z2714 116) u124 124),Z6964,(R (R u116 Z2714 116) u124 124),(R (R u116 Z2714 116) u124 124)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4306 u124 124),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1088,Z5153,Z1088,Z1088⟩,⟨(R u71 Z2019 71),(R Z5730 u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),Z7203,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z440,Z4646,Z440,Z440⟩,⟨(R u121 Z1270 121),Z5321,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u111 Z2228 111),Z5820,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3428,Z7470,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),(R Z4955 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u32 Z1554 32),Z5414,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u46 Z2465 46),Z6831,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3665,Z7787,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4100 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z967,Z5062,Z967,Z967⟩,⟨(R Z1839 u52 52),(R Z5663 u100 100),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7005,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4412,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,(R Z5190 u124 124),Z1129,Z1129⟩,⟨Z2070,Z5755,Z2070,Z2070⟩,⟨(R u57 Z3033 57),Z7266,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4704 u124 124),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1338 u92 92) u122 122),Z5363,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2256,(R Z5848 u124 124),Z2256,Z2256⟩,⟨Z3500,Z7535,Z3500,Z3500⟩⟩,⟨⟨(R u76 Z791 76),(R Z4976 u78 78),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1605,Z5457,Z1605,Z1605⟩,⟨(R u121 Z2541 121),Z6868,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4168,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 Z1000 116),(R Z5086 u124 124),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1914,(R Z5680 u100 100),Z1914,Z1914⟩,⟨Z2854,Z7069,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z338 7),(R Z4547 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),Z5234,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),Z5773,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3255,Z7316,Z3255,Z3255⟩⟩,⟨⟨(R u76 Z583 76),(R Z4912 u78 78),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1391 u92 92),Z5379,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5871 u124 124),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3546,Z7634,Z3546,Z3546⟩⟩,⟨⟨Z859,(R Z5007 u78 78),Z859,Z859⟩,⟨(R u65 Z1701 65),Z5477,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2596,Z6901,Z2596,Z2596⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3859,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z906,(R Z5030 u78 78),Z906,Z906⟩,⟨(R Z1762 u100 100),Z5505,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2652,Z6933,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4276,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1062,(R Z5134 u100 100),Z1062,Z1062⟩,⟨(R u7 Z1981 7),Z5711,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7157,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4608,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1227,Z5302,Z1227,Z1227⟩,⟨(R Z2210 u47 47),Z5796,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3378,Z7440,Z3378,Z3378⟩⟩,⟨⟨(R Z650 u78 78),(R Z4942 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u94 Z1475 94),(R Z5401 u124 124),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u111 Z2440 111),Z6799,(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3635,Z7714,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3955,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z943,(R Z5047 u78 78),Z943,Z943⟩,⟨(R Z1816 u100 100),Z5566,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R u116 (R Z2718 u100 100) 116) u124 124),Z6973,(R (R u116 (R Z2718 u100 100) 116) u124 124),(R (R u116 (R Z2718 u100 100) 116) u124 124)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4324 u100 100),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5161,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2030,Z5735,Z2030,Z2030⟩,⟨(R u121 Z2962 121),Z7239,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4666 u124 124),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1277 121),(R Z5325 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u111 Z2234 111),Z5828,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3445,Z7482,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z736 71),(R Z4959 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1579,Z5421,Z1579,Z1579⟩,⟨(R u111 Z2485 111),Z6835,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3691,Z7799,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4112 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z971,(R Z5071 u124 124),Z971,Z971⟩,⟨Z1893,(R Z5668 u100 100),Z1893,Z1893⟩,⟨Z2825,Z7017,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z326 71),Z4420,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),Z5200,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2077 u100 100),(R Z5759 u124 124),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u121 Z3057 121),Z7277,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4716 u124 124),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u28 Z1349 28),Z5367,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u76 Z2275 76),(R Z5852 u124 124),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3506,Z7579,Z3506,Z3506⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4992 u78 78) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5464,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u121 Z2548 121),Z6886,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4182 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1008,Z5091,Z1008,Z1008⟩,⟨Z1923,(R (R Z5691 u100 100) u124 124),Z1923,Z1923⟩,⟨Z2860,Z7075,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z342 7),Z4562,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),(R (R Z5256 u100 100) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),Z5778,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3318,Z7337,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z594 76),(R Z4917 u78 78),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u28 Z1396 28),Z5383,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6716,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3566,Z7639,Z3566,Z3566⟩⟩,⟨⟨Z879,(R Z5011 u78 78),Z879,Z879⟩,⟨Z1712,Z5481,Z1712,Z1712⟩,⟨Z2632,Z6906,Z2632,Z2632⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3863,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z911,(R (R Z5034 u78 78) u124 124),Z911,Z911⟩,⟨Z1771,(R Z5531 u100 100),Z1771,Z1771⟩,⟨Z2658,Z6938,Z2658,Z2658⟩⟩,⟨⟨Z247,Z4284,Z247,Z247⟩,⟨Z1072,Z5139,Z1072,Z1072⟩,⟨(R u7 Z1993 7),(R Z5715 u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2914,Z7183,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z421 65),Z4620,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1232 u96 96),(R Z5312 u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u111 Z2216 111),(R Z5809 u124 124),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3386,Z7456,Z3386,Z3386⟩⟩,⟨⟨(R u46 Z656 46),(R Z4946 u78 78),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1485,Z5405,Z1485,Z1485⟩,⟨(R u111 Z2446 111),Z6809,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3647,Z7729,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4064 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z948,(R Z5051 u78 78),Z948,Z948⟩,⟨Z1822,(R Z5579 u124 124),Z1822,Z1822⟩,⟨(R (R Z2741 u54 54) u61 61),Z6981,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z308 7),Z4344,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u94 Z1107 94),(R Z5170 u124 124),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2047,Z5742,Z2047,Z2047⟩,⟨(R u57 Z3019 57),Z7244,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z482 76),Z4684,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1288,(R Z5353 u100 100),Z1288,Z1288⟩,⟨Z2243,(R Z5835 u124 124),Z2243,Z2243⟩,⟨Z3469,Z7497,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z745 71),(R Z4963 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1594,(R Z5445 u100 100),Z1594,Z1594⟩,⟨(R (R Z2506 u110 110) u128 128),Z6851,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3708,Z7811,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4116 u78 78) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z976,Z5078,Z976,Z976⟩,⟨Z1898,(R Z5672 u100 100),Z1898,Z1898⟩,⟨Z2836,Z7054,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z330 71),(R Z4500 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),Z5207,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2082 u100 100),Z5765,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R Z3069 u124 124),Z7294,(R Z3069 u124 124),(R Z3069 u124 124)⟩⟩,⟨⟨Z535,(R Z4731 u124 124),Z535,Z535⟩,⟨Z1381,(R Z5371 u124 124),Z1381,Z1381⟩,⟨(R u46 Z2304 46),Z5859,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3522,Z7587,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4996 u78 78) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),Z5468,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,Z6890,Z2560,Z2560⟩,Z3783⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4208 u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1017 u92 92),Z5096,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1931,(R Z5699 u100 100),Z1931,Z1931⟩,⟨Z2865,Z7111,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z362 71),Z4572,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u32 Z1191 32),Z5269,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u46 Z2154 46),Z5782,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3328,Z7366,Z3328,Z3328⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z4922 u78 78),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5388 u124 124),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6732,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3589,Z7672,Z3589,Z3589⟩⟩,⟨⟨Z887,(R Z5015 u78 78),Z887,Z887⟩,⟨Z1729,(R Z5486 u124 124),Z1729,Z1729⟩,⟨(R Z2637 u52 52),Z6912,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z915,(R Z5038 u78 78),Z915,Z915⟩,⟨Z1789,Z5544,Z1789,Z1789⟩,⟨(R u116 Z2696 116),Z6945,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z270,Z4295,Z270,Z270⟩,⟨Z1076,Z5148,Z1076,Z1076⟩,⟨(R u111 (R u71 Z2012 71) 111),Z5726,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u57 Z2941 57),Z7194,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4632,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),Z5317,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u111 Z2222 111),(R Z5816 u124 124),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3422,Z7463,Z3422,Z3422⟩⟩,⟨⟨Z705,(R (R Z4950 u78 78) u124 124),Z705,Z705⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5409,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u111 Z2451 111),Z6813,(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨Z3656,Z7775,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4088 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z958,(R Z5055 u78 78),Z958,Z958⟩,⟨Z1829,(R Z5653 u100 100),Z1829,Z1829⟩,⟨Z2758,Z6987,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z317 7),Z4368,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1114,(R Z5176 u124 124),Z1114,Z1114⟩,⟨Z2055,Z5751,Z2055,Z2055⟩,⟨(R u57 Z3029 57),Z7260,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z506,Z4695,Z506,Z506⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5357 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2248,Z5844,Z2248,Z2248⟩,⟨Z3489,Z7513,Z3489,Z3489⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z4971 u78 78),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R Z1601 u96 96),(R (R Z5452 u100 100) u124 124),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u57 Z2516 57),Z6858,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3722,Z7826,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4131,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z984 28),Z5082,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1903,(R Z5676 u100 100),Z1903,Z1903⟩,⟨Z2850,Z7060,Z2850,Z2850⟩⟩,⟨⟨Z334,Z4516,Z334,Z334⟩,⟨(R u71 Z1161 71),(R Z5220 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),Z5769,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7300,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4906 u78 78),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1387,Z5375,Z1387,Z1387⟩,⟨(R u111 Z2336 111),(R Z5864 u124 124),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3528,Z7604,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z851 65),(R Z5003 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),Z5472,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6895,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3789⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4247 u124 124),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1044,Z5106,Z1044,Z1044⟩,⟨Z1957,(R (R Z5703 u100 100) u124 124),Z1957,Z1957⟩,⟨Z2873,Z7123,Z2873,Z2873⟩⟩,⟨⟨(R u71 Z366 71),(R Z4583 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u32 Z1200 32),Z5273,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2177,(R Z5786 u124 124),Z2177,Z2177⟩,⟨Z3352,Z7388,Z3352,Z3352⟩⟩,⟨⟨Z620,(R Z4931 u78 78),Z620,Z620⟩,⟨(R u28 (R Z1418 u12 12) 28),Z5393,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R u111 Z2431 111),Z6775,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3596,Z7698,Z3596,Z3596⟩⟩,⟨⟨Z892,(R (R Z5019 u78 78) u124 124),Z892,Z892⟩,⟨Z1746,Z5491,Z1746,Z1746⟩,⟨(R u116 Z2643 116),Z6919,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3841,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z903,(R Z5026 u78 78),Z903,Z903⟩,⟨(R Z1759 u100 100),(R Z5501 u124 124),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2648 116),Z6926,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4268 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1054,(R Z5129 u100 100),Z1054,Z1054⟩,⟨(R (R Z1975 u110 110) u118 118),Z5708,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2878,Z7144,Z2878,Z2878⟩⟩,⟨⟨Z386,Z4596,Z386,Z386⟩,⟨Z1220,(R Z5290 u124 124),Z1220,Z1220⟩,⟨(R (R Z2188 u110 110) u122 122),Z5793,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3372,Z7433,Z3372,Z3372⟩⟩,⟨⟨(R Z646 u78 78),(R Z4937 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5398,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u111 Z2437 111),Z6793,(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3619,Z7708,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z940,(R Z5044 u78 78),Z940,Z940⟩,⟨(R Z1813 u100 100),(R Z5557 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 (R Z2715 u100 100) 116),Z6965,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4307 u124 124),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5155 u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z5731,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u121 Z2956 121),Z7204,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z460,Z4648,Z460,Z460⟩,⟨(R u121 Z1271 121),Z5322,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2230,(R Z5821 u124 124),Z2230,Z2230⟩,⟨Z3430,Z7473,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z719 7),(R Z4956 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u32 Z1557 32),(R Z5415 u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u46 Z2469 46),Z6832,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3670,Z7790,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4103 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z968,Z5063,Z968,Z968⟩,⟨(R Z1842 u52 52),(R Z5664 u100 100),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7008,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4414 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R Z5192 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2071,Z5756,Z2071,Z2071⟩,⟨(R u57 Z3034 57),Z7267,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z519,Z4707,Z519,Z519⟩,⟨Z1341,Z5364,Z1341,Z1341⟩,⟨Z2259,Z5849,Z2259,Z2259⟩,⟨Z3501,Z7538,Z3501,Z3501⟩⟩,⟨⟨(R u76 Z802 76),(R (R Z4977 u78 78) u124 124),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5458,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u121 Z2542 121),Z6874,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4172,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1002,Z5087,Z1002,Z1002⟩,⟨Z1919,(R (R Z5685 u100 100) u124 124),Z1919,Z1919⟩,⟨Z2855,Z7070,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z339 7),(R Z4548 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),(R Z5248 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2121 121),Z5774,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u111 Z3256 111),Z7328,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4913 u78 78),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1392 u92 92),(R Z5380 u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5872 u124 124),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3550,Z7635,Z3550,Z3550⟩⟩,⟨⟨Z864,(R Z5008 u78 78),Z864,Z864⟩,⟨(R u65 Z1703 65),Z5478,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2602 116),Z6902,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3860,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z908,(R Z5031 u78 78),Z908,Z908⟩,⟨Z1763,(R Z5506 u124 124),Z1763,Z1763⟩,⟨Z2655,Z6934,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4278,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1064,(R (R Z5136 u100 100) u124 124),Z1064,Z1064⟩,⟨(R u7 Z1984 7),Z5712,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7158,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4614 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1229 u96 96),(R Z5305 u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2212 u47 47),Z5797,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3382,Z7443,Z3382,Z3382⟩⟩,⟨⟨Z651,(R Z4943 u78 78),Z651,Z651⟩,⟨(R u94 Z1476 94),Z5402,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u111 Z2441 111),Z6802,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3642,Z7717,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4052 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z944,(R Z5048 u78 78),Z944,Z944⟩,⟨Z1817,(R Z5570 u124 124),Z1817,Z1817⟩,⟨Z2719,Z6975,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z304 7),Z4330,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1103,(R Z5163 u124 124),Z1103,Z1103⟩,⟨Z2036,(R Z5736 u124 124),Z2036,Z2036⟩,⟨(R u121 Z2963 121),Z7240,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z476,(R Z4667 u124 124),Z476,Z476⟩,⟨(R u121 Z1279 121),Z5326,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,(R Z5830 u124 124),Z2235,Z2235⟩,⟨Z3446,Z7485,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z739 71),(R Z4960 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1590,Z5427,Z1590,Z1590⟩,⟨(R u111 Z2487 111),Z6838,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3694,Z7802,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4113 u78 78) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z972 28),Z5073,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1894,(R Z5669 u100 100),Z1894,Z1894⟩,⟨Z2826,Z7021,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z327 71),(R Z4472 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),Z5203,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2078 u100 100),Z5760,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z3058 121),Z7278,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4723 u124 124),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1358,Z5368,Z1358,Z1358⟩,⟨(R u76 Z2281 76),(R Z5855 u124 124),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3517,Z7581,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4993 u78 78) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5465,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u121 Z2550 121),Z6887,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4183 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 Z1009 116),Z5092,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z1924,(R Z5692 u100 100),Z1924,Z1924⟩,⟨Z2862,Z7077,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z343 7),Z4564,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1177,Z5260,Z1177,Z1177⟩,⟨(R u121 Z2128 121),Z5779,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3319,Z7346,Z3319,Z3319⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R Z4919 u78 78) u124 124),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5384,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6717,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3568,Z7652,Z3568,Z3568⟩⟩,⟨⟨Z882,(R Z5012 u78 78),Z882,Z882⟩,⟨Z1723,Z5482,Z1723,Z1723⟩,⟨(R Z2634 u52 52),Z6909,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z912,(R Z5035 u78 78),Z912,Z912⟩,⟨Z1773,(R Z5540 u124 124),Z1773,Z1773⟩,⟨Z2659,Z6939,Z2659,Z2659⟩⟩,⟨⟨Z267,Z4286,Z267,Z267⟩,⟨Z1073,Z5141,Z1073,Z1073⟩,⟨(R u7 Z1996 7),Z5716,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 Z2923 116),Z7184,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u65 Z422 65),Z4624,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1233 u96 96),Z5313,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2217,Z5810,Z2217,Z2217⟩,⟨Z3388,Z7457,Z3388,Z3388⟩⟩,⟨⟨Z657,(R Z4947 u78 78),Z657,Z657⟩,⟨Z1487,(R Z5406 u124 124),Z1487,Z1487⟩,⟨(R u111 Z2448 111),Z6810,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨Z3649,Z7769,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4076 u78 78) u100 100),Z35,Z35⟩,⟨Z950,(R (R Z5052 u78 78) u124 124),Z950,Z950⟩,⟨Z1823,(R Z5582 u124 124),Z1823,Z1823⟩,⟨(R (R Z2743 u54 54) u61 61),Z6983,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),Z4360,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1108,Z5171,Z1108,Z1108⟩,⟨Z2049,(R Z5745 u124 124),Z2049,Z2049⟩,⟨(R u57 Z3020 57),Z7247,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z486,(R Z4686 u124 124),Z486,Z486⟩,⟨(R u28 Z1290 28),(R Z5354 u100 100),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2244,(R Z5837 u124 124),Z2244,Z2244⟩,⟨Z3470,Z7501,Z3470,Z3470⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z4964 u78 78) u124 124),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1597,(R Z5446 u100 100),Z1597,Z1597⟩,⟨Z2507,Z6852,Z2507,Z2507⟩,⟨Z3713,Z7818,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4120 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z978 28),Z5079,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1899,(R Z5673 u100 100),Z1899,Z1899⟩,⟨Z2839,Z7055,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z331 71),(R Z4501 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),Z5208,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R Z5766 u124 124),Z2083,Z2083⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7295,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z545,(R Z4732 u124 124),Z545,Z545⟩,⟨Z1384,Z5372,Z1384,Z1384⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z5860 u124 124),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3524,Z7597,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4999 u78 78) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1672 1),Z5469,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2570,Z6892,Z2570,Z2570⟩,Z3784⟩⟩,⟨⟨⟨Z164,Z4220,Z164,Z164⟩,⟨Z1023,(R Z5100 u124 124),Z1023,Z1023⟩,⟨Z1937,(R (R Z5700 u100 100) u124 124),Z1937,Z1937⟩,⟨Z2866,Z7117,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z363 71),Z4580,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u32 Z1193 32),Z5270,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2160 u58 58),Z5783,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3335,Z7369,Z3335,Z3335⟩⟩,⟨⟨Z599,(R Z4923 u78 78),Z599,Z599⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5389,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u111 Z2428 111),Z6733,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3591,Z7673,Z3591,Z3591⟩⟩,⟨⟨Z888,(R Z5016 u78 78),Z888,Z888⟩,⟨Z1735,Z5487,Z1735,Z1735⟩,⟨(R Z2638 u52 52),Z6913,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z916,(R Z5039 u78 78),Z916,Z916⟩,⟨Z1790,Z5546,Z1790,Z1790⟩,⟨(R u116 Z2699 116),Z6948,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z286,Z4296,Z286,Z286⟩,⟨Z1077,Z5149,Z1077,Z1077⟩,⟨(R u71 Z2013 71),Z5727,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2945 57),Z7195,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4642 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),Z5318,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2223,Z5817,Z2223,Z2223⟩,⟨Z3424,Z7464,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z707 7),(R Z4951 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5410 u124 124),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u111 Z2452 111),Z6814,(R u111 Z2452 111),(R u111 Z2452 111)⟩,⟨Z3658,Z7777,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4092 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z961,(R (R Z5056 u78 78) u124 124),Z961,Z961⟩,⟨Z1831,(R Z5655 u100 100),Z1831,Z1831⟩,⟨Z2761,Z6988,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z318 71),(R Z4376 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u94 Z1116 94),(R Z5181 u124 124),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2058,(R Z5752 u124 124),Z2058,Z2058⟩,⟨(R u57 Z3030 57),Z7261,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4699,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u94 Z1319 94),(R Z5359 u100 100),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2250,(R Z5845 u124 124),Z2250,Z2250⟩,⟨Z3491,Z7515,Z3491,Z3491⟩⟩,⟨⟨Z758,(R Z4972 u78 78),Z758,Z758⟩,⟨(R Z1602 u96 96),(R Z5453 u100 100),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u57 Z2518 57),Z6859,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3735,Z7836,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z87,Z4136,Z87,Z87⟩,⟨(R u28 Z987 28),Z5083,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1905,(R Z5677 u100 100),Z1905,Z1905⟩,⟨Z2851,Z7061,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z335 7),Z4524,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),Z5221,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2112 121),Z5770,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z7302,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4909 u78 78) u100 100),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1388 u92 92),Z5376,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2339,(R Z5866 u124 124),Z2339,Z2339⟩,⟨Z3531,Z7605,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z853 65),(R Z5004 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1695 65),Z5473,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6896,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3801⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4248 u124 124),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1046,(R Z5113 u124 124),Z1046,Z1046⟩,⟨Z1963,(R Z5704 u100 100),Z1963,Z1963⟩,⟨Z2874,Z7127,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z367 71),(R Z4584 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1205,(R Z5275 u124 124),Z1205,Z1205⟩,⟨(R (R Z2183 u110 110) u122 122),Z5787,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3353,Z7400,Z3353,Z3353⟩⟩,⟨⟨Z625,(R Z4932 u78 78),Z625,Z625⟩,⟨Z1447,Z5394,Z1447,Z1447⟩,⟨(R u111 Z2432 111),Z6779,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3610,Z7701,Z3610,Z3610⟩⟩,⟨⟨Z894,(R Z5020 u78 78),Z894,Z894⟩,⟨Z1755,(R Z5492 u124 124),Z1755,Z1755⟩,⟨(R u116 Z2644 116),Z6920,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z904,(R (R Z5027 u78 78) u124 124),Z904,Z904⟩,⟨(R Z1760 u100 100),Z5502,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2649 116),Z6928,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4272,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1056,(R Z5130 u100 100),Z1056,Z1056⟩,⟨(R (R Z1976 u110 110) u118 118),Z5709,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2888,Z7145,Z2888,Z2888⟩⟩,⟨⟨Z387,Z4603,Z387,Z387⟩,⟨Z1221,(R Z5296 u124 124),Z1221,Z1221⟩,⟨Z2189,(R Z5794 u124 124),Z2189,Z2189⟩,⟨Z3373,Z7436,Z3373,Z3373⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4940 u78 78) u100 100),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5399,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u111 Z2438 111),Z6794,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3620,Z7711,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3886,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z941,(R (R Z5045 u78 78) u124 124),Z941,Z941⟩,⟨(R Z1814 u100 100),Z5559,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R u116 (R Z2716 u100 100) 116) u124 124),Z6967,(R (R u116 (R Z2716 u100 100) 116) u124 124),(R (R u116 (R Z2716 u100 100) 116) u124 124)⟩⟩,⟨⟨Z296,(R Z4308 u124 124),Z296,Z296⟩,⟨(R (R Z1100 u30 30) u54 54),Z5156,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),Z5732,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),Z7227,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z461 u12 12),Z4652,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1274 121),Z5323,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u111 Z2232 111),Z5822,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3441,Z7475,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z722 7),(R Z4957 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u32 Z1560 32),(R Z5417 u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2472,Z6833,Z2472,Z2472⟩,⟨Z3689,Z7793,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4104 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,Z5064,Z969,Z969⟩,⟨Z1871,(R Z5665 u100 100),Z1871,Z1871⟩,⟨(R (R Z2770 u118 118) u125 125),Z7009,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4415 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),Z5193,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2072,Z5757,Z2072,Z2072⟩,⟨(R u121 Z3055 121),Z7271,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z520 76),Z4712,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u28 Z1346 28),Z5365,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2269,(R Z5850 u124 124),Z2269,Z2269⟩,⟨Z3503,Z7551,Z3503,Z3503⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z4978 u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z5462 u124 124),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R u121 Z2544 121),Z6884,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3764⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4176,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 Z1003 116),Z5088,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z1920,(R Z5687 u100 100),Z1920,Z1920⟩,⟨Z2856,Z7073,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z340 7),Z4556,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),(R Z5249 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2123 121),Z5776,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u111 Z3257 111),Z7332,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4914 u78 78),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1393,Z5381,Z1393,Z1393⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6713,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3563,Z7636,Z3563,Z3563⟩⟩,⟨⟨Z875,(R Z5009 u78 78),Z875,Z875⟩,⟨(R u65 Z1704 65),(R Z5479 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6903,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z909,(R Z5032 u78 78),Z909,Z909⟩,⟨(R Z1764 u100 100),(R Z5508 u124 124),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2656,Z6935,Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4280,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1067,(R Z5137 u100 100),Z1067,Z1067⟩,⟨(R u7 Z1987 7),Z5713,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 Z2910 116),Z7173,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4615 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1230 u96 96),(R Z5308 u124 124),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2213,(R Z5800 u124 124),Z2213,Z2213⟩,⟨Z3384,Z7453,Z3384,Z3384⟩⟩,⟨⟨Z653,(R Z4944 u78 78),Z653,Z653⟩,⟨(R u94 Z1478 94),Z5403,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u111 Z2443 111),Z6806,(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3644,Z7723,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4058 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z945,(R (R Z5049 u78 78) u124 124),Z945,Z945⟩,⟨Z1819,(R Z5575 u124 124),Z1819,Z1819⟩,⟨Z2735,Z6976,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z305 7),Z4336,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u94 Z1104 94),Z5164,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2041,Z5740,Z2041,Z2041⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7241,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4668 u124 124),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1280 121),(R Z5338 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2239,Z5831,Z2239,Z2239⟩,⟨Z3447,Z7490,Z3447,Z3447⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z4961 u78 78),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1591,(R Z5429 u124 124),Z1591,Z1591⟩,⟨(R u111 Z2489 111),Z6848,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3696,Z7804,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4114 u78 78) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z973,(R Z5076 u100 100),Z973,Z973⟩,⟨Z1895,(R (R Z5670 u100 100) u124 124),Z1895,Z1895⟩,⟨Z2827,Z7037,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z328 71),(R Z4484 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),Z5204,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2079 u100 100),Z5761,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z3059 121),Z7286,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4724 u124 124),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1378,Z5369,Z1378,Z1378⟩,⟨(R (R Z2289 u100 100) u124 124),Z5856,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3519,Z7582,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4994 u78 78) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1659,Z5466,Z1659,Z1659⟩,⟨(R u121 Z2551 121),Z6888,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3780⟩⟩,⟨⟨⟨Z141,(R Z4184 u124 124),Z141,Z141⟩,⟨(R u116 Z1012 116),Z5093,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1925,(R (R Z5696 u100 100) u124 124),Z1925,Z1925⟩,⟨Z2863,Z7078,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z344 7),Z4568,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,(R Z5266 u124 124),Z1182,Z1182⟩,⟨Z2131,Z5780,Z2131,Z2131⟩,⟨Z3322,Z7349,Z3322,Z3322⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z4920 u78 78),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5385,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6719,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3570,Z7659,Z3570,Z3570⟩⟩,⟨⟨Z885,(R Z5013 u78 78),Z885,Z885⟩,⟨Z1724,Z5484,Z1724,Z1724⟩,⟨(R Z2635 u52 52),Z6910,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z913,(R Z5036 u78 78),Z913,Z913⟩,⟨Z1787,Z5541,Z1787,Z1787⟩,⟨Z2665,Z6941,Z2665,Z2665⟩⟩,⟨⟨Z268,Z4288,Z268,Z268⟩,⟨Z1074,Z5142,Z1074,Z1074⟩,⟨(R u71 Z2007 71),Z5717,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7191,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4628,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1234 u96 96),(R Z5315 u100 100),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u111 Z2220 111),(R Z5812 u124 124),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3390,Z7460,Z3390,Z3390⟩⟩,⟨⟨Z663,(R Z4948 u78 78),Z663,Z663⟩,⟨(R Z1499 u125 125),Z5407,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u111 Z2449 111),Z6811,(R u111 Z2449 111),(R u111 Z2449 111)⟩,⟨Z3651,Z7771,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4080 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z952,(R Z5053 u78 78),Z952,Z952⟩,⟨Z1825,(R Z5584 u124 124),Z1825,Z1825⟩,⟨(R (R Z2744 u54 54) u61 61),Z6984,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4362 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u94 Z1110 94),Z5172,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2052,(R Z5748 u124 124),Z2052,Z2052⟩,⟨(R u57 Z3021 57),Z7257,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4687 u124 124),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u28 Z1291 28),(R Z5355 u100 100),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2245,(R Z5841 u124 124),Z2245,Z2245⟩,⟨Z3471,Z7503,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z748 71),(R Z4965 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1598,(R Z5447 u100 100),Z1598,Z1598⟩,⟨(R u57 Z2509 57),Z6855,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3716,Z7822,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4124,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z981 28),Z5080,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1900,(R Z5674 u100 100),Z1900,Z1900⟩,⟨Z2848,Z7056,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4506 u100 100) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),Z5212,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),Z5767,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3211,Z7298,Z3211,Z3211⟩⟩,⟨⟨(R u76 Z573 76),(R Z4904 u78 78),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1385,Z5373,Z1385,Z1385⟩,⟨(R u111 Z2332 111),Z5861,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3525,Z7598,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5000 u78 78) u100 100) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1689 65),Z5470,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6893,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3786⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4235,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1025,Z5101,Z1025,Z1025⟩,⟨Z1951,(R Z5701 u100 100),Z1951,Z1951⟩,⟨Z2869,Z7120,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z364 71),(R Z4581 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1195,Z5271,Z1195,Z1195⟩,⟨Z2164,(R Z5784 u124 124),Z2164,Z2164⟩,⟨Z3341,Z7377,Z3341,Z3341⟩⟩,⟨⟨Z609,(R Z4926 u78 78),Z609,Z609⟩,⟨(R u28 Z1409 28),Z5390,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u111 Z2429 111),Z6755,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3593,Z7684,Z3593,Z3593⟩⟩,⟨⟨Z890,(R Z5017 u78 78),Z890,Z890⟩,⟨Z1743,Z5488,Z1743,Z1743⟩,⟨(R u116 Z2640 116),Z6916,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R (R Z5040 u78 78) u124 124),Z917,Z917⟩,⟨Z1791,Z5548,Z1791,Z1791⟩,⟨(R u116 Z2705 116),Z6950,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨Z289,Z4298,Z289,Z289⟩,⟨Z1079,Z5150,Z1079,Z1079⟩,⟨(R u71 Z2016 71),Z5728,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),Z7197,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4643 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),Z5319,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2224,Z5818,Z2224,Z2224⟩,⟨Z3425,Z7467,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z710 7),(R Z4952 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R u94 (R Z1547 u78 78) 94) u96 96),Z5412,(R (R u94 (R Z1547 u78 78) 94) u96 96),(R (R u94 (R Z1547 u78 78) 94) u96 96)⟩,⟨(R u111 Z2453 111),Z6817,(R u111 Z2453 111),(R u111 Z2453 111)⟩,⟨Z3661,Z7778,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4094 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z964,Z5057,Z964,Z964⟩,⟨Z1833,(R Z5660 u100 100),Z1833,Z1833⟩,⟨Z2764,Z6991,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z319 71),Z4403,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u94 Z1119 94),(R Z5185 u124 124),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2059,Z5753,Z2059,Z2059⟩,⟨(R u57 Z3031 57),Z7264,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4702 u124 124),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u94 Z1320 94),(R Z5360 u100 100),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2253,Z5846,Z2253,Z2253⟩,⟨Z3495,Z7518,Z3495,Z3495⟩⟩,⟨⟨(R u32 Z774 32),(R Z4973 u78 78),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R Z1603 u96 96),Z5454,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 Z2535 121),Z6864,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4144 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z997,Z5084,Z997,Z997⟩,⟨Z1909,(R (R Z5678 u100 100) u124 124),Z1909,Z1909⟩,⟨Z2852,Z7064,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z336 7),Z4528,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),Z5225,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),Z5771,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z7303,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4910 u78 78),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1389 u92 92),Z5377,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5868 u124 124),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3534,Z7607,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z854 65),(R Z5005 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),Z5474,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2589 116),Z6897,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3803⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4254,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1049,Z5114,Z1049,Z1049⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5705 u100 100) u124 124),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2875,Z7137,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z368 71),Z4588,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1209,Z5276,Z1209,Z1209⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5788 u124 124),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3355,Z7414,Z3355,Z3355⟩⟩,⟨⟨Z638,(R Z4934 u78 78),Z638,Z638⟩,⟨Z1461,(R Z5395 u124 124),Z1461,Z1461⟩,⟨(R u111 Z2433 111),Z6785,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3613,Z7704,Z3613,Z3613⟩⟩,⟨⟨Z897,(R Z5021 u78 78),Z897,Z897⟩,⟨Z1756,Z5493,Z1756,Z1756⟩,⟨(R u116 Z2645 116),Z6923,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36441 ok36441)
