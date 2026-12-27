import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s35628 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539285) (lf 6125039690877872898070) (lf 57349)) (node (lf 12013854883) (lf 117653515763736) (lf 972886378143219782) (lf 12013854883)) (node (lf 13624729795) (lf 1080962874132299828) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941383) (lf 675614717875765256) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 79174032212100) (lf 1879244811) (lf 7010510430214329516058) (lf 79174032212100)) (node (lf 102816082665643) (lf 125351037141016) (lf 102816082665643) (lf 102816082665643)) (node (lf 99135754527523827993837576) (lf 9150611981338590085174) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 131407411994799) (lf 7674728314962298044424) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14026940557) (lf 98961684070411) (lf 7453277329477995986980) (lf 14026940557)) (node (lf 3959840803) (lf 109956800512028) (lf 3959840803) (lf 3959840803)) (node (lf 12396716465226540187664) (lf 9150548940839411433544) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2015422) (lf 7453205258689818394636) (lf 2015422) (lf 2015422))) (node (node (lf 48932092846101) (lf 1117002668079775816) (lf 828759095439196208) (lf 48932092846101)) (node (lf 66524279136281) (lf 9150485875051465343020) (lf 66524279136281) (lf 66524279136281)) (node (lf 136903762043081) (lf 1117010363385856086) (lf 136903762043081) (lf 136903762043081)) (node (lf 3162411) (lf 7010483405318030360596) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204357) (lf 3318163) (lf 7969741119849947774998) (lf 1204357)) (node (lf 125905692565637) (lf 819754091852234776) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907571876035) (lf 8634112153373526245428) (lf 125907571876035) (lf 125907571876035)) (node (lf 7584161895) (lf 7453205256490795139080) (lf 7584161895) (lf 7584161895))) (node (node (lf 24740957921293) (lf 125353386082328) (lf 7674728324857902694426) (lf 24740957921293)) (node (lf 1351104630041640972) (lf 1035953265466703896) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 972891882211819656) (lf 1035930175722324026) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16175186128) (lf 936823495592640520) (lf 16175186128) (lf 16175186128))) (node (node (lf 14161191059) (lf 100064886882358) (lf 7453250308979743342630) (lf 14161191059)) (node (lf 1387137825643986964) (lf 128649974677532) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430134467) (lf 6040485964) (lf 14430134467) (lf 14430134467)) (node (lf 3211529) (lf 7453232280287582666764) (lf 3211529) (lf 3211529))) (node (node (lf 86871821664394) (lf 126453166162004) (lf 1071953475720249392) (lf 86871821664394)) (node (lf 1414164371814563866) (lf 8412679162496524402732) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1777825) (lf 1117021358502264922) (lf 1777825) (lf 1777825)) (node (lf 3359031) (lf 7453232284685629177876) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409359877) (lf 3391851) (lf 882787997316579350) (lf 1409359877)) (node (lf 1035927981531652230) (lf 100061598367768) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 98531217821735768159698950) (lf 900819986669961270) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076604459) (lf 7231871349203642138632) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385055) (lf 109960223064092) (lf 7453250305681208459296) (lf 385055)) (node (lf 3154468903) (lf 963864884028997660) (lf 3154468903) (lf 3154468903)) (node (lf 1053955576127045770) (lf 1080966172667232314) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1728691) (lf 7453151215494289850380) (lf 1728691) (lf 1728691))) (node (node (lf 10000416900) (lf 900822189115768890) (lf 7969849215037097885734) (lf 10000416900)) (node (lf 93694038668630720082395158) (lf 1053968763756265500) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151126) (lf 1117018059967332428) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3358995) (lf 891789699013197836) (lf 3358995) (lf 3358995))) (node (node (lf 2080595991) (lf 1117010364392734806) (lf 909828286778523704) (lf 2080595991)) (node (lf 12819325111) (lf 819754093328646196) (lf 12819325111) (lf 12819325111)) (node (lf 15772442819) (lf 6272523563778688778248) (lf 15772442819) (lf 15772442819)) (node (lf 3350935) (lf 828743702276407316) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3375481) (lf 7010483408616565243930) (lf 11074183301)) (node (lf 7046733833) (lf 109957203165208) (lf 7046733833) (lf 7046733833)) (node (lf 57729796874311) (lf 1053942375477051446) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129856929895) (lf 7305703361494888349704) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695919) (lf 819749699509993516) (lf 936836690403262496) (lf 1695919)) (node (lf 1450033) (lf 1116991671687872540) (lf 1450033) (lf 1450033)) (node (lf 7449731147) (lf 1035937872303718472) (lf 7449731147) (lf 7449731147)) (node (lf 16577781975) (lf 6272586616372495335436) (lf 16577781975) (lf 16577781975))) (node (node (lf 7896026205551422750854) (lf 109956800512007) (lf 972868785957175334) (lf 7896026205551422750854)) (node (lf 105015642742935) (lf 819749695819005996) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106603593) (lf 131948912263252) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293467) (lf 675621314274443284) (lf 3293467) (lf 3293467))) (node (node (lf 10625473221738958618640) (lf 1117018061242564708) (lf 7674755369545411149892) (lf 10625473221738958618640)) (node (lf 12819308721) (lf 8412616116499787612212) (lf 12819308721) (lf 12819308721)) (node (lf 1892455) (lf 7453151213295266594824) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 7969930269934786052116) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548869) (lf 3227993) (lf 7305631311597431685142) (lf 548869)) (node (lf 1351717) (lf 128649974218776) (lf 936859780147445834) (lf 1351717)) (node (lf 15235375299) (lf 8486466143189543338036) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846534) (lf 6125012661583527231496) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 109960827576454) (lf 100064618266648) (lf 6789167515727921758234) (lf 109960827576454)) (node (lf 6862972516324592599178) (lf 136347495596056) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 110514274869385) (lf 8855491097756464660534) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911023) (lf 8781532959386884407304) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879587985) (lf 98962086723595) (lf 7453313358275015016484) (lf 11879587985)) (node (lf 12148170915) (lf 1035937872303685660) (lf 12148170915) (lf 12148170915)) (node (lf 16174948553) (lf 1080973869248626760) (lf 16174948553) (lf 16174948553)) (node (lf 25770786928) (lf 6125057699778824273932) (lf 25770786928) (lf 25770786928))) (node (node (lf 48932092846089) (lf 126452897726540) (lf 7674728336952530599984) (lf 48932092846089)) (node (lf 8120639513) (lf 1026915279751970860) (lf 8120639513) (lf 8120639513)) (node (lf 50033349713947) (lf 8634112172065223917654) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309867) (lf 7674566191972782178324) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204359) (lf 3391845) (lf 7453277321781414592534) (lf 1204359)) (node (lf 1026915284114751620) (lf 98961684070424) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026930679425286276) (lf 9150639001836842729524) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642341) (lf 6125057697579801018376) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 80999653353768227677749252) (lf 128652189450264) (lf 7969903251635556663322) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 1053968763756265496) (lf 95119232770189) (lf 95119232770189)) (node (lf 50032947060803) (lf 963872580610719802) (lf 50032947060803) (lf 50032947060803)) (node (lf 16174940336) (lf 1071931485487693832) (lf 16174940336) (lf 16174940336))) (node (node (lf 12013756563) (lf 1026920777309929483) (lf 7969786164642314584102) (lf 12013756563)) (node (lf 99517816152213) (lf 1026938369496236060) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972254741) (lf 131948912214092) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178765) (lf 7453250294686092181516) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236565) (lf 131948912214027) (lf 7453367412465659838520) (lf 18143888236565)) (node (lf 105015911211163) (lf 1116987273641672748) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859683) (lf 9150621013826612281444) (lf 1859683) (lf 1859683)) (node (lf 3522871) (lf 6789167512429386874900) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483134469) (lf 3244399) (lf 7674755344256643710998) (lf 2483134469)) (node (lf 2617548809) (lf 1116992771199516696) (lf 2617548809) (lf 2617548809)) (node (lf 127008023060679) (lf 8486403093894271664182) (lf 127008023060679) (lf 127008023060679)) (node (lf 1630363545428901930) (lf 7969741112153366380552) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1187979) (lf 9328820252) (lf 7969822190140798730272) (lf 1187979)) (node (lf 7449468967) (lf 1080958476085461020) (lf 7449468967) (lf 7449468967)) (node (lf 44535388872717) (lf 8855464078357723643962) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147479) (lf 666609717644263436) (lf 8121147479) (lf 8121147479))) (node (node (lf 12080816260) (lf 963872584167505978) (lf 7969876236634862157862) (lf 12080816260)) (node (lf 93696104730989123407757334) (lf 1117021358502264860) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415303) (lf 1080992560946430028) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211543) (lf 972854492306014220) (lf 3211543) (lf 3211543))) (node (node (lf 6375596055) (lf 126452897726554) (lf 7453367415764194721854) (lf 6375596055)) (node (lf 12819292335) (lf 8412535051706494795828) (lf 12819292335) (lf 12819292335)) (node (lf 57731139018789) (lf 630578721601978376) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227973) (lf 7453367392674450538516) (lf 3227973) (lf 3227973)))) (node (node (node (lf 188423) (lf 3473785) (lf 7674566195271317061658) (lf 188423)) (node (lf 7046897673) (lf 1080973869248479256) (lf 7046897673) (lf 7046897673)) (node (lf 57729259986953) (lf 8412679167994082541622) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503521126143398363182) (lf 792708308187611144) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 2214731789) (lf 94563637493771) (lf 6789149506826970382372) (lf 2214731789)) (node (lf 16174686383) (lf 963870381587218460) (lf 16174686383) (lf 16174686383)) (node (lf 14027448523) (lf 963880277192114248) (lf 14027448523) (lf 14027448523)) (node (lf 8121147497) (lf 7231817308207136849932) (lf 8121147497) (lf 8121147497))) (node (node (lf 48929945346069) (lf 963880277192015879) (lf 792726999885283370) (lf 48929945346069)) (node (lf 7010591510958326464662) (lf 8855256905078282829868) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106505241) (lf 1080989262411497556) (lf 48934106505241) (lf 48934106505241)) (node (lf 3490077) (lf 6272586620770541846548) (lf 3490077) (lf 3490077))) (node (node (lf 1297054836503805968) (lf 1080990363735162982) (lf 936856480941473860) (lf 1297054836503805968)) (node (lf 12752191664) (lf 9150485879449511854132) (lf 12752191664) (lf 12752191664)) (node (lf 57731273252903) (lf 666607518621007880) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457357) (lf 972858890352525332) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286731) (lf 3440987) (lf 720658410730946582) (lf 286731)) (node (lf 6778363941) (lf 900814488306286616) (lf 972891875701358672) (lf 6778363941)) (node (lf 55530505183301) (lf 1026919677798596660) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108016365720617126) (lf 7453178234893030866952) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 221195) (lf 109960491499544) (lf 7453277323980437848090) (lf 221195)) (node (lf 8633913991695749628042) (lf 1053959967663112216) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119311039013061) (lf 900822185693216826) (lf 119311039013061) (lf 119311039013061)) (node (lf 62129856913489) (lf 891787499318853640) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1204243) (lf 1035926879670681652) (lf 882795693897973796) (lf 1204243)) (node (lf 12282388627) (lf 6040420380) (lf 12282388627) (lf 12282388627)) (node (lf 1080978823360086160) (lf 8855464086054305038408) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3227907) (lf 7010501415318493364236) (lf 3227907) (lf 3227907))) (node (node (lf 1269787) (lf 136347495530503) (lf 7674737344151785357360) (lf 1269787)) (node (lf 16711622837) (lf 1116987273641558060) (lf 16711622837) (lf 16711622837)) (node (lf 1558295504352788506) (lf 9150639020528540401750) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522861) (lf 6125057704176870785044) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335435) (lf 3539301) (lf 7969822184643240591382) (lf 1335435)) (node (lf 1368103) (lf 1035926877187244056) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 837769591886659638) (lf 1630279) (lf 1630279)) (node (lf 8121032805) (lf 7453223270889304653832) (lf 8121032805) (lf 8121032805))) (node (node (lf 774698310208405636) (lf 136348502523928) (lf 972862188887408666) (lf 774698310208405636)) (node (lf 96768634470540) (lf 1117021358502264856) (lf 96768634470540) (lf 96768634470540)) (node (lf 99739700883462732043010058) (lf 1080966172667183162) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811059) (lf 6051198665889813790732) (lf 811059) (lf 811059))) (node (node (lf 29139004465171) (lf 1053942377423388726) (lf 7305739406784581795878) (lf 29139004465171)) (node (lf 828761849185206420) (lf 126450683035676) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1531270608053633044) (lf 1035945568885194828) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293453) (lf 7453277316283856453644) (lf 3293453) (lf 3293453))) (node (node (lf 1279039888305635348) (lf 136348770959444) (lf 7674737348549831868472) (lf 1279039888305635348)) (node (lf 102816283967642) (lf 8634112148975479734316) (lf 102816283967642) (lf 102816283967642)) (node (lf 7181492323) (lf 9150639029324633423974) (lf 7181492323) (lf 7181492323)) (node (lf 3473723) (lf 7453277320681902964756) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 8781559988681230073878) (lf 4630814725)) (node (lf 7046832167) (lf 1026922976333217816) (lf 7046832167) (lf 7046832167)) (node (lf 8486466157489772093574) (lf 100061195894838) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407411765419) (lf 6494019600652427411464) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695889) (lf 126453166161948) (lf 7674728328156437577760) (lf 1695889)) (node (lf 12819243183) (lf 98961147199516) (lf 12819243183) (lf 12819243183)) (node (lf 1495239061920055308) (lf 9150620990736868098106) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7986667575) (lf 6124994649384040972300) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517438318590189256710) (lf 1035930175722176523) (lf 7969885243834116915238) (lf 84023517438318590189256710)) (node (lf 105015777091751) (lf 7379508371979579588652) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116066455) (lf 1026938369496236116) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326231) (lf 6272568606372032331796) (lf 3326231) (lf 3326231))) (node (node (lf 12819112095) (lf 131950724382810) (lf 909831584642318398) (lf 12819112095)) (node (lf 1564831) (lf 9150404814656219037748) (lf 1564831) (lf 1564831)) (node (lf 1603336999258325028) (lf 6051198663690790535176) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211591) (lf 882786897804951572) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1237127) (lf 3219847) (lf 6125057707475405668378) (lf 1237127)) (node (lf 1400875) (lf 6040420376) (lf 1400875) (lf 1400875)) (node (lf 57730333745221) (lf 9150548930943806783542) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507192090831) (lf 7453313342881852227592) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3288473609) (lf 1035922481355735084) (lf 747687705076613156) (lf 3288473609)) (node (lf 16174686353) (lf 1080963973643681820) (lf 16174686353) (lf 16174686353)) (node (lf 16040714443) (lf 1053952271081701448) (lf 16040714443) (lf 16040714443)) (node (lf 136905775325369) (lf 7969687071156861091852) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 31337759301641) (lf 109960491647048) (lf 7453367404769078444074) (lf 31337759301641)) (node (lf 9076653869361651826838) (lf 8486340038001930223660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426865689) (lf 1117019159478976596) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244321) (lf 7305604288900155785236) (lf 3244321) (lf 3244321))) (node (node (lf 2617548835) (lf 1117021359777448042) (lf 1071964470836527172) (lf 2617548835)) (node (lf 1597507) (lf 1053941275965358132) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 6272568599774962565128) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 6125012669280108625942) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548899) (lf 3162463) (lf 738672809240461334) (lf 548899)) (node (lf 125905692565667) (lf 1026915279751708696) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042021381) (lf 1116991671688183860) (lf 55531042021381) (lf 55531042021381)) (node (lf 57731273498697) (lf 6493974564656153624584) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1269899) (lf 5637341195) (lf 7453313352777456877594) (lf 1269899)) (node (lf 24741897609229) (lf 126450683035672) (lf 24741897609229) (lf 24741897609229)) (node (lf 972891882211819716) (lf 8486403096093294919738) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7584161873) (lf 909801897828368392) (lf 7584161873) (lf 7584161873))) (node (node (lf 82814444134824463330082835) (lf 1116991671687872523) (lf 972867686445547556) (lf 82814444134824463330082835)) (node (lf 1482805) (lf 136347495530524) (lf 1482805) (lf 1482805)) (node (lf 5704933395) (lf 9150620998433449492552) (lf 5704933395) (lf 5704933395)) (node (lf 3350935) (lf 738667311682322444) (lf 3350935) (lf 3350935))) (node (node (lf 85231410240267290920763402) (lf 125351037141003) (lf 7969903263730184568880) (lf 85231410240267290920763402)) (node (lf 34638576050203) (lf 1035922479140995116) (lf 34638576050203) (lf 34638576050203)) (node (lf 1576312102422429726) (lf 1117018059967332442) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3424565) (lf 7305649324896429572116) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597603) (lf 3457383) (lf 7969849206241004863510) (lf 1597603)) (node (lf 127005875298467) (lf 837769590141796376) (lf 127005875298467) (lf 127005875298467)) (node (lf 98530627489893313900199942) (lf 8633913996089433210934) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584161865) (lf 6272640657369000624136) (lf 7584161865) (lf 7584161865))) (node (node (lf 253969) (lf 98965375057948) (lf 6789149504627947126816) (lf 253969)) (node (lf 3288719403) (lf 837764092583575580) (lf 3288719403) (lf 3288719403)) (node (lf 129206509461699) (lf 8634040099078023069754) (lf 129206509461699) (lf 129206509461699)) (node (lf 2023635) (lf 6789068428839538032652) (lf 2023635) (lf 2023635))) (node (node (lf 46732801187861) (lf 1080963973643681803) (lf 828753597209968678) (lf 46732801187861)) (node (lf 34638441930791) (lf 1035953265466703900) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232775720983) (lf 131948912263244) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244303) (lf 828739304229896204) (lf 3244303) (lf 3244303))) (node (node (lf 2214846491) (lf 1026938369496236043) (lf 8781541992974418231352) (lf 2214846491)) (node (lf 11732412989545260630046) (lf 9150638997438796218412) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15369789603) (lf 5534653800828964536328) (lf 15369789603) (lf 15369789603)) (node (lf 3244351) (lf 7453313349478921994260) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221568645) (lf 3473779) (lf 6125039693076896153626) (lf 13221568645)) (node (lf 3288637449) (lf 1116994970222805016) (lf 3288637449) (lf 3288637449)) (node (lf 48933166964805) (lf 963870381587464246) (lf 48933166964805) (lf 48933166964805)) (node (lf 130857655943338) (lf 7453250292487068925960) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1302663) (lf 131950724382748) (lf 891800694129475616) (lf 1302663)) (node (lf 16040452267) (lf 1026919677798285340) (lf 16040452267) (lf 16040452267)) (node (lf 6376005711) (lf 109956800544840) (lf 6376005711) (lf 6376005711)) (node (lf 16712130743) (lf 7674521151578461880332) (lf 16712130743) (lf 16712130743))) (node (node (lf 819742003734659206) (lf 1116994971229945914) (lf 7969903258232626429990) (lf 819742003734659206)) (node (lf 135802102669463) (lf 8486313016404165951532) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 1117010363385823316) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162395) (lf 7231799298206673846292) (lf 3162395) (lf 3162395))) (node (node (lf 855771900802187414) (lf 1035953265466703883) (lf 7969885260326791331908) (lf 855771900802187414)) (node (lf 12819325103) (lf 900818886621462580) (lf 12819325103) (lf 12819325103)) (node (lf 15369781412) (lf 6789068426640514777096) (lf 15369781412) (lf 15369781412)) (node (lf 3342663) (lf 891794097059708948) (lf 3342663) (lf 3342663)))) (node (node (node (lf 40133852209157) (lf 3342721) (lf 7453223280784909303834) (lf 40133852209157)) (node (lf 90067113590792198824411146) (lf 131948912148504) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933703852041) (lf 1080963973643976758) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175194319) (lf 7305766411889671651336) (lf 16175194319) (lf 16175194319))) (node (node (lf 5436219409) (lf 819754097556504628) (lf 7969759141945038684196) (lf 5436219409)) (node (lf 3959857203) (lf 1035930175722176540) (lf 3959857203) (lf 3959857203)) (node (lf 44535388905489) (lf 8412679177889687191624) (lf 44535388905489) (lf 44535388905489)) (node (lf 16711876792) (lf 6789122472035066576908) (lf 16711876792) (lf 16711876792))) (node (node (lf 31338296188949) (lf 1053952273296474184) (lf 909820589526040618) (lf 31338296188949)) (node (lf 31339772813337) (lf 7896107278036934131756) (lf 31339772813337) (lf 31339772813337)) (node (lf 12691900403601495359512) (lf 1026938369496268886) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3309863) (lf 6125039689778361270292) (lf 3309863) (lf 3309863))) (node (node (lf 11476967587) (lf 102258473926680) (lf 909835983359918150) (lf 11476967587)) (node (lf 13356277955) (lf 98962086985780) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118569510) (lf 7305586267904576503816) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3391829) (lf 7010456384819777716246) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 90117) (lf 3359063) (lf 6272613643467817746454) (lf 90117)) (node (lf 15235080355) (lf 6040027160) (lf 108858631241798) (lf 15235080355)) (node (lf 14161600707) (lf 1116991671688134708) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941351) (lf 8781325793804024987656) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 900799099506311300) (lf 9328361496) (lf 7453232287984164061210) (lf 900799099506311300)) (node (lf 129204227498147) (lf 126450682986520) (lf 129204227498147) (lf 129204227498147)) (node (lf 99135754527527676485861384) (lf 8634112154473037873206) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040943823) (lf 7969876220142187741192) (lf 16040943823) (lf 16040943823))) (node (node (lf 10805715081) (lf 98965375320116) (lf 7969786163542802956324) (lf 10805715081)) (node (lf 3959840787) (lf 963880277192015900) (lf 3959840787) (lf 3959840787)) (node (lf 14027448521) (lf 1026930672914874440) (lf 14027448521) (lf 14027448521)) (node (lf 1949886) (lf 7674566187574735667212) (lf 1949886) (lf 1949886))) (node (node (lf 31338296188937) (lf 9060384844) (lf 7453340386469849055280) (lf 31338296188937)) (node (lf 3825639449) (lf 94563637755948) (lf 3825639449) (lf 3825639449)) (node (lf 16711885001) (lf 8486529212276024311894) (lf 16711885001) (lf 16711885001)) (node (lf 3195179) (lf 7231844334202947633172) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335429) (lf 3342687) (lf 747680008495218710) (lf 1335429)) (node (lf 125906229436549) (lf 837768490630152216) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907571875973) (lf 8855473082258443518004) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500755017) (lf 7674566185375712411656) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 42333143965709) (lf 125353654517784) (lf 882790196339834906) (lf 42333143965709)) (node (lf 1351106279510409228) (lf 1053967664244621336) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 972891882211803272) (lf 1053944574500241466) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16175186096) (lf 936823496263729160) (lf 16175186096) (lf 16175186096))) (node (node (lf 10403111059) (lf 100061195714571) (lf 765703203097755686) (lf 10403111059)) (node (lf 1387139475112755220) (lf 131948912214044) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14430134419) (lf 125351037141068) (lf 14430134419) (lf 14430134419)) (node (lf 3227913) (lf 747674510937079820) (lf 3227913) (lf 3227913))) (node (node (lf 102265185853578) (lf 128651921014868) (lf 7453340390867895566392) (lf 102265185853578)) (node (lf 1414162721943142426) (lf 8855401020266358947884) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1712289) (lf 1117024657037197402) (lf 1712289) (lf 1712289)) (node (lf 3408183) (lf 7969741118750436147220) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483101701) (lf 3441003) (lf 7453376400973216923670) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 1026920777309929496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007083520195) (lf 7896107283534492270646) (lf 127007083520195) (lf 127007083520195)) (node (lf 58830516477995) (lf 7305658325498614562824) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 647199) (lf 109960491499548) (lf 7453277327278972731424) (lf 647199)) (node (lf 4228243499) (lf 94564040146972) (lf 4228243499) (lf 4228243499)) (node (lf 44535388921925) (lf 1116994970223067194) (lf 44535388921925) (lf 44535388921925)) (node (lf 135255098540210) (lf 7674512144379207122956) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 12080816274) (lf 900822189384204346) (lf 7305793449980110340134) (lf 12080816274)) (node (lf 93696104730989123407855654) (lf 1080990361923141660) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511405016791359471638) (lf 1053968763756265548) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195157) (lf 7674755338759085572108) (lf 3195157) (lf 3195157))) (node (node (lf 4228112411) (lf 1117010364661170262) (lf 936849884542795832) (lf 4228112411)) (node (lf 12819325103) (lf 819754093865517108) (lf 12819325103) (lf 12819325103)) (node (lf 15772442787) (lf 6493884492663606050824) (lf 15772442787) (lf 15772442787)) (node (lf 3547567) (lf 7453340371076686266388) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3408249) (lf 7231844337501482516506) (lf 13221666949)) (node (lf 3825606665) (lf 1026930672914726936) (lf 3825606665) (lf 3825606665)) (node (lf 44535120453641) (lf 1080963973643927606) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856897071) (lf 7453277314084833198088) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7600842271574581133446) (lf 837764098019508268) (lf 972865487422292000) (lf 7600842271574581133446)) (node (lf 7583703085) (lf 837769590141796380) (lf 7583703085) (lf 7583703085)) (node (lf 6375989319) (lf 1053952271081635912) (lf 6375989319) (lf 6375989319)) (node (lf 16577781943) (lf 6493947545257412608012) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619768341) (lf 109960223162440) (lf 91266445197350) (lf 18143619768341)) (node (lf 135802505322663) (lf 819749696221659180) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426882133) (lf 136347495645268) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326235) (lf 675621314945531924) (lf 3326235) (lf 3326235))) (node (node (lf 10625473221738958618640) (lf 1053968765702455398) (lf 909834883848290372) (lf 10625473221738958618640)) (node (lf 12819308705) (lf 8486403092794760036404) (lf 12819308705) (lf 12819308705)) (node (lf 65428391796839) (lf 7674512142180183867400) (lf 65428391796839) (lf 65428391796839)) (node (lf 3260747) (lf 936830092662407188) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 155655) (lf 3277145) (lf 7453205264187376533526) (lf 155655)) (node (lf 3557072931) (lf 131948911755288) (lf 972888576495386698) (lf 3557072931)) (node (lf 1613893) (lf 8634040095779488186420) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846502) (lf 6272586614173472079880) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 109960827576452) (lf 100064886702104) (lf 7010528444612839030810) (lf 109960827576452)) (node (lf 8633859947400709554314) (lf 117653784674328) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311039013063) (lf 9150639002936354357302) (lf 119311039013063) (lf 119311039013063)) (node (lf 8855513644349823500462) (lf 7453376393276635529224) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14027071633) (lf 98965375369268) (lf 828752498369429540) (lf 14027071633)) (node (lf 12148170899) (lf 1053952271081603100) (lf 12148170899) (lf 12148170899)) (node (lf 14027399313) (lf 1117002666804461640) (lf 14027399313) (lf 14027399313)) (node (lf 3162371) (lf 6272631652368769122316) (lf 3162371) (lf 3162371))) (node (node (lf 84626873552489231146975240) (lf 126450682920971) (lf 7969876242132420296752) (lf 84626873552489231146975240)) (node (lf 12416639157) (lf 1035922479140929580) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224275530) (lf 8855473100950141190230) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3391789) (lf 7969714097152671875092) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335431) (lf 3424613) (lf 7969786155846221561878) (lf 1335431)) (node (lf 1026919682161262724) (lf 963869282075574296) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1026930679425286276) (lf 9150666023434607001652) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454227529) (lf 6493992579054663139336) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 81000833945388945089052676) (lf 131950455947288) (lf 909811793433018394) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 1080990361923141656) (lf 97318390243469) (lf 97318390243469)) (node (lf 58829040083011) (lf 1026922976333430842) (lf 58829040083011) (lf 58829040083011)) (node (lf 974931) (lf 5534689831825006821388) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 1026920779927552054) (lf 792724800862027814) (lf 14161240211)) (node (lf 101716973625493) (lf 1080981565829988380) (lf 101716973625493) (lf 101716973625493)) (node (lf 1531272257522516036) (lf 136347495596108) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195149) (lf 7969759128750899150860) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236557) (lf 131950724382804) (lf 7674728341350577111096) (lf 18143888236557)) (node (lf 104466155454634) (lf 8486529189186280128556) (lf 104466155454634) (lf 104466155454634)) (node (lf 6913040483) (lf 8855491123045232099428) (lf 6913040483) (lf 6913040483)) (node (lf 3359035) (lf 7453250299084138692628) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3260783) (lf 7969903249436533407766) (lf 4630618117)) (node (lf 7046750245) (lf 900822184887795736) (lf 7046750245) (lf 7046750245)) (node (lf 7896134315035445444742) (lf 8633977046484216512566) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1630361895557480490) (lf 747672311242735624) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1187975) (lf 117657073008668) (lf 828750299346173984) (lf 1187975)) (node (lf 7449600047) (lf 1116987273641295900) (lf 7449600047) (lf 7449600047)) (node (lf 1495239061920104516) (lf 9150611983537613340730) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 8121147447) (lf 8781316788803793485836) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 102263910252602) (lf 882796793409601574) (lf 1237015)) (node (lf 105015777091763) (lf 1117024657037197340) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311441649815) (lf 1117021358502264908) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227927) (lf 5682272796012252938260) (lf 3227927) (lf 3227927))) (node (node (lf 6375858207) (lf 126450683035659) (lf 7453376422963449479230) (lf 6375858207)) (node (lf 12819292319) (lf 8486322028001467220020) (lf 12819292319) (lf 12819292319)) (node (lf 1603338648727339076) (lf 5534689829625983565832) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3260741) (lf 7674728321559367811092) (lf 3260741) (lf 3260741)))) (node (node (node (lf 319495) (lf 3506553) (lf 7969714100451206758426) (lf 319495)) (node (lf 10920724719606016802824) (lf 1117002666804314136) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 48933703852101) (lf 8486466144289054965814) (lf 48933703852101) (lf 48933703852101)) (node (lf 13503516619794991923246) (lf 8781442887394336833544) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3288473613) (lf 94567328809004) (lf 7305658340891777351716) (lf 3288473613)) (node (lf 11879686289) (lf 1026920777309929500) (lf 11879686289) (lf 11879686289)) (node (lf 14027448519) (lf 109957203263560) (lf 14027448519) (lf 14027448519)) (node (lf 8121032793) (lf 7305604284502109274124) (lf 8121032793) (lf 8121032793))) (node (node (lf 18143619768329) (lf 963880280480464968) (lf 7453313361573549899818) (lf 18143619768329)) (node (lf 9076653869361651925158) (lf 9150404810258172526636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882073) (lf 1117018059967332436) (lf 66526426882073) (lf 66526426882073)) (node (lf 3522845) (lf 6789095454835348815892) (lf 3522845) (lf 3522845))) (node (node (lf 1319071) (lf 1117019159478976519) (lf 936856481612562500) (lf 1319071)) (node (lf 12752191648) (lf 98961684267060) (lf 12752191648) (lf 12752191648)) (node (lf 61029808365607) (lf 5682272789415183171592) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490125) (lf 81370840547348) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548875) (lf 3473755) (lf 6272631657866327261206) (lf 548875)) (node (lf 6778429477) (lf 94563100622872) (lf 118754235891800) (lf 6778429477)) (node (lf 55531042054213) (lf 1035926877187555380) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870067985174806694) (lf 693629116385280008) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 352267) (lf 9060319256) (lf 792718203792261146) (lf 352267)) (node (lf 1417261) (lf 1080981565829988376) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 7896107285733515526202) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856913457) (lf 891787499989942280) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1543675923) (lf 1053941278180196404) (lf 891802892481642532) (lf 1543675923)) (node (lf 12550824099) (lf 125351037075484) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 9150611991234194735176) (lf 1728595) (lf 1728595)) (node (lf 3260675) (lf 7453223273088327909388) (lf 3260675) (lf 3260675))) (node (node (lf 32437673631771) (lf 136348770959436) (lf 7969885249331675054128) (lf 32437673631771)) (node (lf 136351858475188) (lf 963864884029325356) (lf 136351858475188) (lf 136351858475188)) (node (lf 52232909938767) (lf 9150666042126304673878) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326257) (lf 6272631656766815633428) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1597579) (lf 3359079) (lf 828744801116946454) (lf 1597579)) (node (lf 3691372583) (lf 1053941275965161496) (lf 3691372583) (lf 3691372583)) (node (lf 56629748359235) (lf 7896044233139708969014) (lf 56629748359235) (lf 56629748359235)) (node (lf 7047258185) (lf 7969732104954111623176) (lf 7047258185) (lf 7047258185))) (node (node (lf 79174300680324) (lf 136348770959384) (lf 6272631663363885400096) (lf 79174300680324)) (node (lf 95119165653132) (lf 1117024657037197336) (lf 95119165653132) (lf 95119165653132)) (node (lf 99740291179273090748661770) (lf 1116994970223018042) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 679987) (lf 6124985642184786214924) (lf 679987) (lf 679987))) (node (node (lf 29139004497941) (lf 1053942375476805643) (lf 7453313359374526644262) (lf 29139004497941)) (node (lf 99517749035156) (lf 128649974726684) (lf 99517749035156) (lf 99517749035156)) (node (lf 1531272257522401300) (lf 1080981565829988428) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3326221) (lf 7969786150348663422988) (lf 3326221) (lf 3326221))) (node (node (lf 1279038238836817932) (lf 117656804606038) (lf 7969885253729721565240) (lf 1279038238836817932)) (node (lf 855786745484361882) (lf 8855473077860397006892) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15504023779) (lf 9150666050922397696102) (lf 15504023779) (lf 15504023779)) (node (lf 3506491) (lf 792714905257377812) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9463472261) (lf 3359091) (lf 936831192845123606) (lf 9463472261)) (node (lf 3825524745) (lf 1035930175722176536) (lf 3825524745) (lf 3825524745)) (node (lf 8486466157489704943750) (lf 1053942375476985910) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 129207851638955) (lf 7010528434717234380808) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1302667) (lf 128652189450268) (lf 882793494874718240) (lf 1302667)) (node (lf 16040468655) (lf 98961684070428) (lf 16040468655) (lf 16040468655)) (node (lf 1695823) (lf 8855491099955487916090) (lf 1695823) (lf 1695823)) (node (lf 2040055) (lf 6789077436038792790028) (lf 2040055) (lf 2040055))) (node (node (lf 84023517546408279848181766) (lf 1035930178205564986) (lf 891803991993270310) (lf 84023517546408279848181766)) (node (lf 105015777091735) (lf 810742496027377708) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108004270019068102) (lf 1035945568885194836) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3408153) (lf 6493929535256949604372) (lf 3408153) (lf 3408153))) (node (node (lf 10671579287) (lf 136348502523994) (lf 909831585313407038) (lf 10671579287)) (node (lf 105015911309487) (lf 8412553066105004310580) (lf 105015911309487) (lf 105015911309487)) (node (lf 1603338648727093284) (lf 6124985639985762959368) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3227975) (lf 7674737328758622568468) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1368199) (lf 3416479) (lf 6272631660065350516762) (lf 1368199)) (node (lf 58827831877675) (lf 125351037075480) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933166948361) (lf 1026920777310224438) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507192090799) (lf 7674674271766769500168) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5435957257) (lf 1053936880133685292) (lf 6494019616045590200356) (lf 5435957257)) (node (lf 1080961229026328720) (lf 1116992771199516700) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16040714439) (lf 1080973869248577608) (lf 16040714439) (lf 16040714439)) (node (lf 16712122584) (lf 693631315408535564) (lf 16712122584) (lf 16712122584))) (node (node (lf 48929945346057) (lf 1035937874518523976) (lf 7453376411968333201450) (lf 48929945346057)) (node (lf 9076653868811560468630) (lf 9150422824656682041388) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426767385) (lf 1080992560946430036) (lf 66526426767385) (lf 66526426767385)) (node (lf 3277089) (lf 7453178241490100633620) (lf 3277089) (lf 3277089))) (node (node (lf 2885984291) (lf 1117024658312331376) (lf 7674755370644922777670) (lf 2885984291)) (node (lf 4765294659) (lf 1080962874132234292) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 6493929528659879837704) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260753) (lf 6272586621870053474326) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211615) (lf 6789149499130388987926) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 1035922479140667416) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926090784102505085681668) (lf 8486529193584326639668) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274597) (lf 6789122469836043321352) (lf 7047274597) (lf 7047274597))) (node (node (lf 1400971) (lf 9328820248) (lf 7674674281662374150170) (lf 1400971)) (node (lf 26941055082509) (lf 128649974726680) (lf 26941055082509) (lf 26941055082509)) (node (lf 7969930299079227113608) (lf 8633977048683239768122) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7584161841) (lf 909801898499457032) (lf 7584161841) (lf 7584161841))) (node (node (lf 10134659219) (lf 1116991672963498036) (lf 90166933569572) (lf 10134659219)) (node (lf 1387139475112869924) (lf 6040485916) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 6107619411) (lf 8855491107652069310536) (lf 6107619411) (lf 6107619411)) (node (lf 3514795) (lf 6272640659568023879692) (lf 3514795) (lf 3514795))) (node (node (lf 85232590831888008332066826) (lf 125353654517844) (lf 909823888060923952) (lf 85232590831888008332066826)) (node (lf 32439015923739) (lf 1053936877918912556) (lf 32439015923739) (lf 32439015923739)) (node (lf 1576312102153994270) (lf 1053968763756265562) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3473717) (lf 7453223277486374420500) (lf 3473717) (lf 3473717)))) (node (node (node (lf 7158066364012550996100) (lf 3539303) (lf 7305793441184017317910) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 900819985864507416) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217785703672605851654) (lf 8855274924974350483510) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032777) (lf 6494001586253917896712) (lf 8121032777) (lf 8121032777))) (node (node (lf 385041) (lf 100059182235659) (lf 7305658338692754096160) (lf 385041)) (node (lf 3288719399) (lf 900814488306286620) (lf 3288719399) (lf 3288719399)) (node (lf 113263322349706) (lf 8855401027962940342330) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023603) (lf 7010429357724455305228) (lf 2023603) (lf 2023603))) (node (node (lf 83417800140907063963435012) (lf 1080963975456096310) (lf 828753597881057318) (lf 83417800140907063963435012)) (node (lf 34638441930775) (lf 1053967664244621340) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106488855) (lf 136347495645260) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260687) (lf 7453340366678639755276) (lf 3260687) (lf 3260687))) (node (node (lf 2214846487) (lf 1035945571099918422) (lf 7674755362948341383224) (lf 2214846487)) (node (lf 1432179320012783646) (lf 9150666019036560490540) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 15772475619) (lf 5682227753418909384712) (lf 15772475619) (lf 15772475619)) (node (lf 3277119) (lf 7674674278363839266836) (lf 3277119) (lf 3277119)))) (node (node (node (lf 10000375941) (lf 3506547) (lf 6272613645666841002010) (lf 10000375941)) (node (lf 7046832165) (lf 109956263641112) (lf 7046832165) (lf 7046832165)) (node (lf 57729259987013) (lf 100061598613558) (lf 57729259987013) (lf 57729259987013)) (node (lf 129207784521898) (lf 7969759126551875895304) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1695879) (lf 136348502523932) (lf 7674755349754201849888) (lf 1695879)) (node (lf 12819226791) (lf 1035926877187244060) (lf 12819226791) (lf 12819226791)) (node (lf 7449747535) (lf 963880277192048712) (lf 7449747535) (lf 7449747535)) (node (lf 2023655) (lf 675616916899020812) (lf 2023655) (lf 2023655))) (node (node (lf 963857191810515078) (lf 1116994971498381370) (lf 909818390502785062) (lf 963857191810515078)) (node (lf 105015642841255) (lf 8855247897879028072492) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108004270018969750) (lf 125351037190228) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3195163) (lf 7305586274501646270484) (lf 3195163) (lf 3195163))) (node (node (lf 1318945) (lf 1035953267949748324) (lf 891820484667686980) (lf 1318945)) (node (lf 12819325087) (lf 900818887158333492) (lf 12819325087) (lf 12819325087)) (node (lf 125909249589412) (lf 7010429355525432049672) (lf 125909249589412) (lf 125909249589412)) (node (lf 3408201) (lf 7674755343157132083220) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1677860873) (lf 100064618266635) (lf 738675008263716890) (lf 1677860873)) (node (lf 90068884478223274941366282) (lf 136347495530520) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874249) (lf 1116992771199811638) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175194287) (lf 7453340364479616499720) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731940489) (lf 837768496066019380) (lf 765702103586127908) (lf 9731940489)) (node (lf 3557187619) (lf 1080966172666970140) (lf 3557187619) (lf 3557187619)) (node (lf 12396576851988690042896) (lf 8486466154184659615816) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577847487) (lf 7010483400919983849484) (lf 16577847487) (lf 16577847487))) (node (node (lf 48930482233365) (lf 1080973870792310856) (lf 909820590197129258) (lf 48930482233365)) (node (lf 66524279136309) (lf 8412616112101741101100) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691900403601361141784) (lf 1035945568885227606) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3408169) (lf 6272613642368306118676) (lf 3408169) (lf 3408169))) (node (node (lf 12013838499) (lf 109955994845208) (lf 7969930297422576746566) (lf 12013838499)) (node (lf 13624713411) (lf 1026919677798547508) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526599) (lf 7453160220494521352200) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424597) (lf 7453178242589612261398) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 155653) (lf 3490135) (lf 6493974572352735019030) (lf 155653)) (node (lf 12013887651) (lf 125351036682264) (lf 7969930299621600002122) (lf 12013887651)) (node (lf 15235342531) (lf 963869282344288308) (lf 15235342531) (lf 15235342531)) (node (lf 131407143297191) (lf 5903651732698609958920) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 900799099506311300) (lf 94567328481304) (lf 747682207518474266) (lf 900799099506311300)) (node (lf 129205167038635) (lf 128649974677528) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455614661) (lf 8855473083357955145782) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943791) (lf 882780300064096264) (lf 16040943791) (lf 16040943791))) (node (node (lf 11879456905) (lf 963869282075574283) (lf 792723701350400036) (lf 11879456905)) (node (lf 12282405043) (lf 109957203165212) (lf 12282405043) (lf 12282405043)) (node (lf 132505178595529) (lf 1035937872303833160) (lf 132505178595529) (lf 132505178595529)) (node (lf 16510730430) (lf 7969714092754625363980) (lf 16510730430) (lf 16510730430))) (node (node (lf 48930482233353) (lf 9328869452) (lf 7305793455477668479024) (lf 48930482233353)) (node (lf 8120639541) (lf 963864884029259820) (lf 8120639541) (lf 8120639541)) (node (lf 136354006221000) (lf 8855464093750886432854) (lf 136354006221000) (lf 136354006221000)) (node (lf 3244331) (lf 7305631310497920057364) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597573) (lf 3514795) (lf 6789167513528898502678) (lf 1597573)) (node (lf 810742502000967812) (lf 900818886352863256) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125357748953282) (lf 9150620987438333214772) (lf 125357748953282) (lf 125357748953282)) (node (lf 8121032807) (lf 7969714090555602108424) (lf 8121032807) (lf 8121032807))) (node (node (lf 42333143932933) (lf 126452897726488) (lf 7453376403172240179226) (lf 42333143932933)) (node (lf 97318390292645) (lf 1080989262411497496) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663051) (lf 1080966172667117626) (lf 1663051) (lf 1663051)) (node (lf 132507124760752) (lf 972852293282758664) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 12013723795) (lf 100064886947894) (lf 6789194543922755797030) (lf 12013723795)) (node (lf 101716973740197) (lf 136347495596060) (lf 101716973740197) (lf 101716973740197)) (node (lf 117661905731730) (lf 126450682986572) (lf 117661905731730) (lf 117661905731730)) (node (lf 3260681) (lf 6494019602851450667020) (lf 3260681) (lf 3260681))) (node (node (lf 102264984453258) (lf 128652189450324) (lf 7969849224932702535736) (lf 102264984453258)) (node (lf 105015911276715) (lf 9150548925446248644652) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564335777) (lf 8634112179761805312100) (lf 14564335777) (lf 14564335777)) (node (lf 3424567) (lf 747678908983590932) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3457387) (lf 7674737329858134196246) (lf 4630585349)) (node (lf 3288653861) (lf 1053942375476805656) (lf 3288653861) (lf 3288653861)) (node (lf 118211393167559) (lf 900819987072614454) (lf 118211393167559) (lf 118211393167559)) (node (lf 1630363545429098570) (lf 7453232278088559411208) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 647215) (lf 9328754716) (lf 792721502327144480) (lf 647215)) (node (lf 7449468971) (lf 1026915279751708700) (lf 7449468971) (lf 7449468971)) (node (lf 44535388921869) (lf 8486529196882861523002) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023543) (lf 7969660049559096819724) (lf 2023543) (lf 2023543))) (node (node (lf 98966046916740) (lf 102263910137914) (lf 7453367402570055188518) (lf 98966046916740)) (node (lf 93696104730989123407855638) (lf 1117019159478976540) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 1080990361923141708) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227925) (lf 909804097522712588) (lf 3227925) (lf 3227925))) (node (node (lf 6375596059) (lf 125351037190155) (lf 972878681561825336) (lf 6375596059)) (node (lf 12819325087) (lf 7896026217641687826484) (lf 12819325087) (lf 12819325087)) (node (lf 8634112179769926238370) (lf 7305541231908302716936) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3178821) (lf 7969849205141493235732) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221798021) (lf 3424633) (lf 7305631313796454940698) (lf 13221798021)) (node (lf 7046897713) (lf 1035937872303685656) (lf 7046897713) (lf 7046897713)) (node (lf 57730333745223) (lf 1116992771199762486) (lf 57730333745223) (lf 57730333745223)) (node (lf 61030076833839) (lf 7674638242969750470664) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187857) (lf 900814492802809900) (lf 6272640672762163413028) (lf 1187857)) (node (lf 11216124826914795126800) (lf 900819985864507420) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7449731143) (lf 1080973869248512072) (lf 7449731143) (lf 7449731143)) (node (lf 16577650871) (lf 6789095450437302304780) (lf 16577650871) (lf 16577650871))) (node (node (lf 13745439023113) (lf 109956800512011) (lf 7453277332776530870314) (lf 13745439023113)) (node (lf 135802505322647) (lf 8412535047308448284716) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106603545) (lf 1035953265466703956) (lf 48934106603545) (lf 48934106603545)) (node (lf 3375389) (lf 5903651739295679725588) (lf 3375389) (lf 3375389))) (node (node (lf 1297054836638056464) (lf 1053968763756265483) (lf 8781560013969997512772) (lf 1297054836638056464)) (node (lf 12819243169) (lf 8633977045384704884788) (lf 12819243169) (lf 12819243169)) (node (lf 61029942616135) (lf 7969660047360073564168) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342667) (lf 936830093333495828) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548871) (lf 3359067) (lf 7969714098252183502870) (lf 548871)) (node (lf 55528894275619) (lf 136347495137304) (lf 972888577166475338) (lf 55528894275619)) (node (lf 55530505150531) (lf 8855401024664405458996) (lf 55530505150531) (lf 55530505150531)) (node (lf 1071983720075411622) (lf 7010456377123196321800) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1138699) (lf 102263909990424) (lf 7453250302382673575962) (lf 1138699)) (node (lf 8633913991695816810634) (lf 1026938369496236056) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912455614601) (lf 9150666024534118629430) (lf 114912455614601) (lf 114912455614601)) (node (lf 1974385) (lf 7674737322161552801800) (lf 1974385) (lf 1974385))) (node (node (lf 14027202705) (lf 1026919677798285323) (lf 7453340379872779288612) (lf 14027202705)) (node (lf 12550856883) (lf 1080973869248479260) (lf 12550856883) (lf 12550856883)) (node (lf 132505178546321) (lf 8486529204579442917448) (lf 132505178546321) (lf 132505178546321)) (node (lf 3187075) (lf 6493992581253686394892) (lf 3187075) (lf 3187075))) (node (node (lf 84628054252200188107210772) (lf 128652189450316) (lf 882802290967740464) (lf 84628054252200188107210772)) (node (lf 136901614297269) (lf 1053936877918847020) (lf 136901614297269) (lf 136901614297269)) (node (lf 1558297154224275482) (lf 9150621006130030886998) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3440941) (lf 720657310548230164) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597575) (lf 3457381) (lf 7231952421693516349462) (lf 1597575)) (node (lf 8412526040113556504708) (lf 98962086723608) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125357547602052) (lf 7379535399074901999670) (lf 125357547602052) (lf 125357547602052)) (node (lf 7584161893) (lf 6789140484234552836104) (lf 7584161893) (lf 7584161893))) (node (node (lf 81000834017446539126980612) (lf 131950724382744) (lf 909811794104107034) (lf 81000834017446539126980612)) (node (lf 96768634470564) (lf 1117019159478976536) (lf 96768634470564) (lf 96768634470564)) (node (lf 58829979623499) (lf 1035930175722389562) (lf 58829979623499) (lf 58829979623499)) (node (lf 974899) (lf 5682263784414951669772) (lf 974899) (lf 974899))) (node (node (lf 7748434236364146507923) (lf 1035927979182309430) (lf 7010591501604692099110) (lf 7748434236364146507923)) (node (lf 101167217918116) (lf 1117010363385823260) (lf 101167217918116) (lf 101167217918116)) (node (lf 1531272257522515988) (lf 117653784674380) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3244301) (lf 765688909446594572) (lf 3244301) (lf 3244301))) (node (node (lf 15944730714125) (lf 136348502523988) (lf 882806689014251576) (lf 15944730714125)) (node (lf 104466155454618) (lf 8855464070661142249516) (lf 104466155454618) (lf 104466155454618)) (node (lf 7181475939) (lf 9150639028225121796196) (lf 7181475939) (lf 7181475939)) (node (lf 3391803) (lf 765693307493105684) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 909809594409762838) (lf 2483200005)) (node (lf 3825606695) (lf 102260219002904) (lf 3825606695) (lf 3825606695)) (node (lf 8486430125394151096454) (lf 8855337975369133785142) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407411962059) (lf 747672311913824264) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1302673) (lf 9328869404) (lf 7453340377673756033056) (lf 1302673)) (node (lf 11879702699) (lf 819754091852234780) (lf 11879702699) (lf 11879702699)) (node (lf 1495239061920104460) (lf 8634112156672061128762) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7986798679) (lf 5682272791614206427148) (lf 7986798679) (lf 7986798679))) (node (node (lf 47832447000599) (lf 1026922976333217803) (lf 7453376409769309945894) (lf 47832447000599)) (node (lf 101717107957927) (lf 6715425585324827770924) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415255) (lf 1117024657037197388) (lf 135804250415255) (lf 135804250415255)) (node (lf 3277079) (lf 5903633724897170210836) (lf 3277079) (lf 3277079))) (node (node (lf 10805829787) (lf 128652189450330) (lf 7674755366246876266558) (lf 10805829787)) (node (lf 1564855) (lf 8633895980591412068404) (lf 1564855) (lf 1564855)) (node (lf 1603338648727339044) (lf 5682263782215928414216) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3342661) (lf 7969876226739257507860) (lf 3342661) (lf 3342661)))) (node (node (node (lf 581639) (lf 3539321) (lf 720660609083113498) (lf 581639)) (node (lf 10920940896786848202788) (lf 5637767192) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 57729796874309) (lf 8634040096878999814198) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507192090855) (lf 7231952413996934955016) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5435957261) (lf 963864887586111532) (lf 7453232293481722200100) (lf 5435957261)) (node (lf 16174686381) (lf 1035927976698888220) (lf 16174686381) (lf 16174686381)) (node (lf 16040730831) (lf 1026930672914825288) (lf 16040730831) (lf 16040730831)) (node (lf 8121032761) (lf 7453178237092054122508) (lf 8121032761) (lf 8121032761))) (node (node (lf 31338296188951) (lf 963880280748900424) (lf 828755796904312874) (lf 31338296188951)) (node (lf 9076653869361651925142) (lf 837764094328520748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426865737) (lf 1053968763756265556) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178785) (lf 7010456383720266088468) (lf 3178785) (lf 3178785))) (node (node (lf 1319057) (lf 1117019160754192486) (lf 972885278631592004) (lf 1319057)) (node (lf 12752126112) (lf 963869282075770932) (lf 12752126112) (lf 12752126112)) (node (lf 56631493189671) (lf 5903633718300100444168) (lf 56631493189671) (lf 56631493189671)) (node (lf 3178833) (lf 5903651740395191353366) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286739) (lf 3490139) (lf 7453223278585886048278) (lf 286739)) (node (lf 55528894341157) (lf 94563637493784) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042086981) (lf 1053941275965472820) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243941) (lf 6125039683181291503624) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 614411) (lf 9328754712) (lf 7010591495007622332442) (lf 614411)) (node (lf 26941055131685) (lf 1117010363385823256) (lf 26941055131685) (lf 26941055131685)) (node (lf 119310502109321) (lf 900822186095870010) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584211025) (lf 7674755336560062316552) (lf 7584211025) (lf 7584211025))) (node (node (lf 1812111379) (lf 1080962874132037643) (lf 891802893152731172) (lf 1812111379)) (node (lf 12550824083) (lf 128649974611996) (lf 12550824083) (lf 12550824083)) (node (lf 5839167571) (lf 8634112164368642523208) (lf 5839167571) (lf 5839167571)) (node (lf 3318163) (lf 7969732107153134878732) (lf 3318163) (lf 3318163))) (node (node (lf 32437539397651) (lf 117656804573268) (lf 891809490222497840) (lf 32437539397651)) (node (lf 1531963) (lf 94564040474668) (lf 1531963) (lf 1531963)) (node (lf 52232909938719) (lf 1035953265466703962) (lf 52232909938719) (lf 52232909938719)) (node (lf 3375413) (lf 6493992585651732906004) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335443) (lf 3408231) (lf 828744801788035094) (lf 1335443)) (node (lf 6912663591) (lf 1080962874132037656) (lf 6912663591) (lf 6912663591)) (node (lf 56630687899719) (lf 8412553067204515938358) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642313) (lf 738665112659066888) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 94567664820362) (lf 94567328481308) (lf 7453223284083444187168) (lf 94567664820362)) (node (lf 96768634421388) (lf 810742494416699420) (lf 96768634421388) (lf 96768634421388)) (node (lf 99740291233317385855918090) (lf 963872580879171642) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1666396739890462770) (lf 6272559594774731063308) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 46731190542357) (lf 1053942377691824182) (lf 7674674288259443916838) (lf 46731190542357)) (node (lf 101167217803412) (lf 131948912263196) (lf 101167217803412) (lf 101167217803412)) (node (lf 1761367) (lf 1117010363385823308) (lf 1761367) (lf 1761367)) (node (lf 3162383) (lf 792710507210866700) (lf 3162383) (lf 3162383))) (node (node (lf 1279039888305586188) (lf 117653784674315) (lf 891813887597920312) (lf 1279039888305586188)) (node (lf 1564735) (lf 9150620983040286703660) (lf 1564735) (lf 1564735)) (node (lf 15772459235) (lf 9150666053121420951658) (lf 15772459235) (lf 15772459235)) (node (lf 3522875) (lf 7010591491709087449108) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000343173) (lf 3391859) (lf 972859989864153110) (lf 10000343173)) (node (lf 7046897703) (lf 1053944574500093976) (lf 7046897703) (lf 7046897703)) (node (lf 1646665) (lf 1080963973643862070) (lf 1646665) (lf 1646665)) (node (lf 130857656139978) (lf 7231889363602151653384) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1433739) (lf 131950455947292) (lf 7453376406470775062560) (lf 1433739)) (node (lf 11745452199) (lf 963869282075574300) (lf 11745452199) (lf 11745452199)) (node (lf 5436465227) (lf 9150639005135377612858) (lf 5436465227) (lf 5436465227)) (node (lf 16712130791) (lf 7231799293808627335180) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546408279781031942) (lf 1053944576715079738) (lf 891803992664358950) (lf 84023517546408279781031942)) (node (lf 101717107859607) (lf 810742496564248620) (lf 101717107859607) (lf 101717107859607)) (node (lf 972895731106496662) (lf 1053959967663112276) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3490073) (lf 6789077440436839301140) (lf 3490073) (lf 3490073))) (node (node (lf 12819095707) (lf 136347495645195) (lf 972881980096708670) (lf 12819095707)) (node (lf 105015911309471) (lf 8855274923874838855732) (lf 105015911309471) (lf 105015911309471)) (node (lf 125909316706469) (lf 6272559592575707807752) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260743) (lf 7969885233938512265236) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1630343) (lf 3383707) (lf 6493992588950267789338) (lf 1630343)) (node (lf 58827831894059) (lf 126450682920984) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729259970569) (lf 1035927976699183158) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194343) (lf 7969822176946659196936) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288604689) (lf 1080958477897957420) (lf 7010528450110397169700) (lf 3288604689)) (node (lf 1466419) (lf 102260621656092) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 1117002666804412488) (lf 1712209) (lf 1712209)) (node (lf 16712122552) (lf 6125039685380314759180) (lf 16712122552) (lf 16712122552))) (node (node (lf 48932092846103) (lf 1035937874786959432) (lf 7674755355251759988778) (lf 48932092846103)) (node (lf 1515577) (lf 900814488574951468) (lf 1515577) (lf 1515577)) (node (lf 12691900403601495457864) (lf 1117021358502264916) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3227943) (lf 7674539170375017906196) (lf 3227943) (lf 3227943))) (node (node (lf 2886000675) (lf 94560953008152) (lf 7969903275824812474438) (lf 2886000675)) (node (lf 5033730115) (lf 1116991671688069172) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118798886) (lf 6789077433839769534472) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342673) (lf 6493947550754970746902) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1106053) (lf 3244383) (lf 7305658333195195957270) (lf 1106053)) (node (lf 99517413499013) (lf 1080958476085461016) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 8855464075059188760628) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642343) (lf 7231844327605877866504) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1663115) (lf 117656804573208) (lf 828747000140202010) (lf 1663115)) (node (lf 1351106279510458404) (lf 131948912263192) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 936859236700815496) (lf 8855337977568157040698) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129454063665) (lf 8781559980984648679432) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403094675) (lf 837769595577647158) (lf 1071946878650482724) (lf 10403094675)) (node (lf 1387139475112869908) (lf 125351037141020) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 6107586627) (lf 9150639012831959007304) (lf 6107586627) (lf 6107586627)) (node (lf 3547567) (lf 6494001588452941152268) (lf 3547567) (lf 3547567))) (node (node (lf 85232590957989897477251082) (lf 126452897726548) (lf 909823888732012592) (lf 85232590957989897477251082)) (node (lf 1414164371814629418) (lf 1080958476085788716) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12913148743045081579550) (lf 1117019159478976602) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3506485) (lf 6494001592850987663380) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1089541) (lf 3228009) (lf 7453367393773962166294) (lf 1089541)) (node (lf 1035923583015338118) (lf 100061195714584) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821732469624815622) (lf 9150422830154240180278) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205487820872) (lf 6789149491433807593480) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 647185) (lf 100064886702108) (lf 7453232291282698944544) (lf 647185)) (node (lf 4228259887) (lf 94563100622876) (lf 4228259887) (lf 4228259887)) (node (lf 128656686538890) (lf 9150548933142830039098) (lf 128656686538890) (lf 128656686538890)) (node (lf 1859795) (lf 7231790286609372577804) (lf 1859795) (lf 1859795))) (node (node (lf 83418980732527781374738436) (lf 1116992772206690358) (lf 8781478932684030279718) (lf 83418980732527781374738436)) (node (lf 31339772698647) (lf 1080989262411497500) (lf 31339772698647) (lf 31339772698647)) (node (lf 47834326425623) (lf 1035953265466703948) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293455) (lf 855760901994168332) (lf 3293455) (lf 3293455))) (node (node (lf 4228128799) (lf 1035945571368353878) (lf 7969903268128231079992) (lf 4228128799)) (node (lf 1432179319744348190) (lf 6863008549512073887796) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15504007363) (lf 5903588682303826657288) (lf 15504007363) (lf 15504007363)) (node (lf 3309887) (lf 7969822183543728963604) (lf 3309887) (lf 3309887)))) (node (node (node (lf 11074117765) (lf 3539315) (lf 6493974574551758274586) (lf 11074117765)) (node (lf 3825508361) (lf 109956800512024) (lf 3825508361) (lf 3825508361)) (node (lf 40136939708425) (lf 1026920777310175286) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071985919098699946) (lf 6789194527430081380360) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1433759) (lf 136347495137291) (lf 909815091967901728) (lf 1433759)) (node (lf 16040452263) (lf 1053941275965161500) (lf 16040452263) (lf 16040452263)) (node (lf 5302214727) (lf 109957203198024) (lf 5302214727) (lf 5302214727)) (node (lf 2023639) (lf 6051225687487578062860) (lf 2023639) (lf 2023639))) (node (node (lf 963870385950048390) (lf 109956263641095) (lf 909818391173873702) (lf 963870385950048390)) (node (lf 105015642841239) (lf 9150395803058917769260) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108003719927611542) (lf 126450683035732) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3244315) (lf 7674521155976508391444) (lf 3244315) (lf 3244315))) (node (node (lf 18144022470681) (lf 1053967666459263076) (lf 891820485338775620) (lf 18144022470681)) (node (lf 12819292335) (lf 7896107282434980642868) (lf 12819292335) (lf 12819292335)) (node (lf 125909249589412) (lf 7231790284410349322248) (lf 125909249589412) (lf 125909249589412)) (node (lf 3457353) (lf 7969903248337021779988) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4899151881) (lf 117656804573195) (lf 6272640667264605274138) (lf 4899151881)) (node (lf 90068884532267570048622602) (lf 117653516222488) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 57730333745161) (lf 8486529194683838267446) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943847) (lf 7305793433487435923464) (lf 16040943847) (lf 16040943847))) (node (node (lf 10805715085) (lf 900818890580885556) (lf 6789194542823244169252) (lf 10805715085)) (node (lf 3557187603) (lf 1116994970222805020) (lf 3557187603) (lf 3557187603)) (node (lf 101553901283135817486237712) (lf 8634040106774604464200) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2015470) (lf 7231844329804901122060) (lf 2015470) (lf 2015470))) (node (node (lf 31337759285257) (lf 1080973871060746312) (lf 972870984980430890) (lf 31337759285257)) (node (lf 3825655833) (lf 8486403088396713525292) (lf 3825655833) (lf 3825655833)) (node (lf 14564384969) (lf 1053959967663145046) (lf 14564384969) (lf 14564384969)) (node (lf 3457321) (lf 6493974571253223391252) (lf 3457321) (lf 3457321))) (node (node (lf 15235063971) (lf 5100503064) (lf 936857580453101638) (lf 15235063971)) (node (lf 14161584323) (lf 1035926877187506228) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526567) (lf 7674521149379438624776) (lf 131407143526567) (lf 131407143526567)) (node (lf 3473749) (lf 693636812966674454) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 286725) (lf 3178841) (lf 6789122477532624715798) (lf 286725)) (node (lf 15235113123) (lf 126450682527768) (lf 936859779476357194) (lf 15235113123)) (node (lf 14161633475) (lf 8412679166894570913844) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 6051225685288554807304) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 109960357789828) (lf 98965375057944) (lf 6494019610548032061466) (lf 109960357789828)) (node (lf 129205167022243) (lf 131948912214040) (lf 129205167022243) (lf 129205167022243)) (node (lf 119310502125765) (lf 9150620988537844842550) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911055) (lf 882780300735184904) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940553) (lf 963869285632622644) (lf 8781442902787499622436) (lf 14026940553)) (node (lf 12550840499) (lf 1026930672914726940) (lf 12550840499) (lf 12550840499)) (node (lf 16174948559) (lf 1053952271081750600) (lf 16174948559) (lf 16174948559)) (node (lf 991345) (lf 720652913172807692) (lf 991345) (lf 991345))) (node (node (lf 48932092911641) (lf 125353654517836) (lf 7453367408067613327408) (lf 48932092911641)) (node (lf 66524279119897) (lf 94564040409132) (lf 66524279119897) (lf 66524279119897)) (node (lf 52232909840411) (lf 9150611998930776129622) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260715) (lf 7453205263087864905748) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1138823) (lf 3375461) (lf 7453250300183650320406) (lf 1138823)) (node (lf 1026919682631049378) (lf 98961147199512) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 109964384813188) (lf 8855491096656953032756) (lf 109964384813188) (lf 109964384813188)) (node (lf 7047274569) (lf 720650714149552136) (lf 7047274569) (lf 7047274569))) (node (node (lf 42334217805837) (lf 126453166161944) (lf 7674755346455666966554) (lf 42334217805837)) (node (lf 97318390292621) (lf 1117018059967332376) (lf 97318390292621) (lf 97318390292621)) (node (lf 50033081294923) (lf 1116994970222952506) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507124760752) (lf 74773770780680) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14161207443) (lf 100064886997046) (lf 7453277330577507614758) (lf 14161207443)) (node (lf 101716973740181) (lf 117653784674332) (lf 101716973740181) (lf 101716973740181)) (node (lf 46734814781461) (lf 128649974677580) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326217) (lf 6789167508031340363788) (lf 3326217) (lf 3326217))) (node (node (lf 837756402512576650) (lf 131950455947348) (lf 855785091249979448) (lf 837756402512576650)) (node (lf 105015911276699) (lf 1035922479141044268) (lf 105015911276699) (lf 105015911276699)) (node (lf 14497218720) (lf 8855473108646722584676) (lf 14497218720) (lf 14497218720)) (node (lf 3473719) (lf 6494019607249497178132) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1409392645) (lf 3506539) (lf 891795196571336726) (lf 1409392645)) (node (lf 3825524773) (lf 1080963973643681816) (lf 3825524773) (lf 3825524773)) (node (lf 127007486189767) (lf 8412616117599299239990) (lf 127007486189767) (lf 127007486189767)) (node (lf 1630363545429098538) (lf 7674593206973476683784) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 81605370723245044590002182) (lf 5637373963) (lf 7453313356075991760928) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 1035922479140667420) (lf 4228243495) (lf 4228243495)) (node (lf 42336231399437) (lf 8634103149472806371386) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 666609716973174796) (lf 8121147495) (lf 8121147495))) (node (node (lf 98966046916740) (lf 102263910203450) (lf 7674728331454972461094) (lf 98966046916740)) (node (lf 93696104703966975552176150) (lf 1080992560946429980) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441748119) (lf 1117019159478976588) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162391) (lf 8781559983183671934988) (lf 3162391) (lf 3162391))) (node (node (lf 4228112407) (lf 125353654517850) (lf 101162049847352) (lf 4228112407)) (node (lf 1564859) (lf 819754094268170292) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 7453115184498247565320) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 7305793440084505690132) (lf 3195205) (lf 3195205)))) (node (node (node (lf 73735) (lf 3449251) (lf 7453205266386399789082) (lf 73735)) (node (lf 7046832137) (lf 1053952271081603096) (lf 7046832137) (lf 7046832137)) (node (lf 48933166964745) (lf 963870381855916086) (lf 48933166964745) (lf 48933166964745)) (node (lf 110620845065368920025317422) (lf 7969786148149640167432) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1140957193) (lf 94567328743468) (lf 6494001601647080685604) (lf 1140957193)) (node (lf 11879702701) (lf 100061195714588) (lf 11879702701) (lf 11879702701)) (node (lf 7449862223) (lf 1117002666804346952) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 7010456379322219577356) (lf 2039929) (lf 2039929))) (node (node (lf 31337759301653) (lf 109960491597896) (lf 7969786166841337839658) (lf 31337759301653)) (node (lf 135801968320663) (lf 8633895976193365557292) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426882121) (lf 1053967664244621396) (lf 66526426882121) (lf 66526426882121)) (node (lf 3440925) (lf 6125012668180596998164) (lf 3440925) (lf 3440925))) (node (node (lf 1297054836638023696) (lf 1053968765970890854) (lf 7969930296323065118788) (lf 1297054836638023696)) (node (lf 12416589985) (lf 8855337974269622157364) (lf 12416589985) (lf 12416589985)) (node (lf 61029942616103) (lf 666607517949919240) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391821) (lf 972858889681436692) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 155659) (lf 3391835) (lf 720658410059857942) (lf 155659)) (node (lf 3557138469) (lf 810742494416699416) (lf 111057654497354) (lf 3557138469)) (node (lf 46734412161093) (lf 9150548929844295155764) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108012517094375590) (lf 7305604282303086018568) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 106507) (lf 109960223064088) (lf 765696606027989018) (lf 106507)) (node (lf 8633913990596238000266) (lf 1035945568885194776) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119310502125705) (lf 900822185156345914) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584211049) (lf 7969885227341442498568) (lf 7584211049) (lf 7584211049))) (node (node (lf 7674638256168252833928) (lf 1026919680415924276) (lf 855774096133701668) (lf 7674638256168252833928)) (node (lf 12282388643) (lf 1117002666804314140) (lf 12282388643) (lf 12282388643)) (node (lf 16174948497) (lf 8634103157169387765832) (lf 16174948497) (lf 16174948497)) (node (lf 3195139) (lf 6789140486433576091660) (lf 3195139) (lf 3195139))) (node (node (lf 84628054252196339615170568) (lf 131950724382796) (lf 7453376415266868084784) (lf 84628054252196339615170568)) (node (lf 16711622839) (lf 1080958476085723180) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224209946) (lf 8855491115348650704982) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3457325) (lf 720657311219318804) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204363) (lf 3506533) (lf 7453313350578433622038) (lf 1204363)) (node (lf 1026919682631049348) (lf 1026919677798285336) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125357748953220) (lf 837769591349788726) (lf 125357748953220) (lf 125357748953220)) (node (lf 66527500738633) (lf 7305649318299359805448) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81000834017453136398098442) (lf 136347495104519) (lf 8781559990880253329434) (lf 81000834017453136398098442)) (node (lf 792728653582860428) (lf 1080992560946429976) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 58829979639883) (lf 1053944574500307002) (lf 58829979639883) (lf 58829979639883)) (node (lf 811091) (lf 5903624713299868942348) (lf 811091) (lf 811091))) (node (node (lf 1220629) (lf 1053942375476805639) (lf 7231952430489609371686) (lf 1220629)) (node (lf 101167217918100) (lf 125351037190172) (lf 101167217918100) (lf 101167217918100)) (node (lf 12544182333624451366932) (lf 1026938369496236108) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3260685) (lf 7010555458514021908492) (lf 3260685) (lf 3260685))) (node (node (lf 18143888187405) (lf 136347495596043) (lf 7453376419664914595896) (lf 18143888187405)) (node (lf 104466155389082) (lf 9150611975841031946284) (lf 104466155389082) (lf 104466155389082)) (node (lf 6778806307) (lf 9150666049822886068324) (lf 6778806307) (lf 6778806307)) (node (lf 3440955) (lf 6789194534027151147028) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630683653) (lf 3309935) (lf 909809595080851478) (lf 4630683653)) (node (lf 3288653833) (lf 963872580610506776) (lf 3288653833) (lf 3288653833)) (node (lf 8486466154191170060422) (lf 9150485880549023481910) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407411962027) (lf 8781397851398063046664) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433745) (lf 125353654517788) (lf 7305793446681575456800) (lf 1433745)) (node (lf 11879702695) (lf 900818886352863260) (lf 11879702695) (lf 11879702695)) (node (lf 1495237412451287052) (lf 8855473085556978401338) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7986798647) (lf 5903633720499123699724) (lf 7986798647) (lf 7986798647))) (node (node (lf 84022336846697872777953286) (lf 1035930177937129530) (lf 7674737338654227218470) (lf 84022336846697872777953286)) (node (lf 101717107957911) (lf 6862999537914772619308) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 117653784674388) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293463) (lf 6124994653782087483412) (lf 3293463) (lf 3293463))) (node (node (lf 10805829783) (lf 131948912263179) (lf 7969903271426765963326) (lf 10805829783)) (node (lf 1564847) (lf 8855256909476329340980) (lf 1564847) (lf 1564847)) (node (lf 13134550210374361710628) (lf 5903624711100845686792) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3162439) (lf 882786897133862932) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122439) (lf 3187075) (lf 720660609754202138) (lf 1122439)) (node (lf 10920940896786177097736) (lf 117653516156952) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 44535120437257) (lf 8855401025763917086774) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175194347) (lf 7305739390291907379208) (lf 16175194347) (lf 16175194347))) (node (node (lf 2214731785) (lf 94567328858156) (lf 7969741127546529169444) (lf 2214731785)) (node (lf 132503030833297) (lf 1053942375476805660) (lf 132503030833297) (lf 132503030833297)) (node (lf 13893198023) (lf 1035937872303784008) (lf 13893198023) (lf 13893198023)) (node (lf 13872496543862660726840) (lf 7674539165976971395084) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 48930482233367) (lf 109960223211592) (lf 7453340383171314171946) (lf 48930482233367)) (node (lf 9076626847213796245654) (lf 8412553061706957799468) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48933972287513) (lf 1080990361923141716) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211553) (lf 7231817312605183361044) (lf 3211553) (lf 3211553))) (node (node (lf 1335331) (lf 1080992562758418538) (lf 107759119614020) (lf 1335331)) (node (lf 12349472928) (lf 1035926877187440692) (lf 12349472928) (lf 12349472928)) (node (lf 65428391780391) (lf 6124994647185017716744) (lf 65428391780391) (lf 65428391780391)) (node (lf 3211601) (lf 6051225692985136201750) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548883) (lf 3539291) (lf 7969732112650693017622) (lf 548883)) (node (lf 99517413499043) (lf 963864884028997656) (lf 99517413499043) (lf 99517413499043)) (node (lf 55530505150469) (lf 1080962874132348980) (lf 55530505150469) (lf 55530505150469)) (node (lf 66527500755045) (lf 6272613635771236352008) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1155211) (lf 9060384792) (lf 7231952423892539605018) (lf 1155211)) (node (lf 26941055131661) (lf 125351037190168) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311039013001) (lf 8412616119798322495546) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129856716849) (lf 7969903241739952013320) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1812127763) (lf 1080962875944468532) (lf 909817291662245924) (lf 1812127763)) (node (lf 6863008549520194945170) (lf 131948912148508) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107603027) (lf 8855473093253559795784) (lf 6107603027) (lf 6107603027)) (node (lf 3326211) (lf 738667311011233804) (lf 3326211) (lf 3326211))) (node (node (lf 50031738724379) (lf 9060434004) (lf 7674755358550294872112) (lf 50031738724379)) (node (lf 34638576115755) (lf 1026915279752036396) (lf 34638576115755) (lf 34638576115755)) (node (lf 12913148743045081579550) (lf 1080989262411497562) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3391797) (lf 7231862348601457147924) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597587) (lf 3424615) (lf 7453340372176197894166) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 1116991671687872536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630151012419) (lf 8486340043499488362550) (lf 56630151012419) (lf 56630151012419)) (node (lf 8121098345) (lf 8781388844198808289288) (lf 8121098345) (lf 8121098345))) (node (node (lf 94567463469188) (lf 98959536390155) (lf 6494001599448057430048) (lf 94567463469188)) (node (lf 1433647) (lf 819749693805658140) (lf 1433647) (lf 1433647)) (node (lf 99740291233317385788735498) (lf 8412679170193105797178) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023651) (lf 6493920523659648335884) (lf 2023651) (lf 2023651))) (node (node (lf 46732801155093) (lf 1080963975187660854) (lf 7969822193439333613606) (lf 46732801155093)) (node (lf 1499191) (lf 136347495645212) (lf 1499191) (lf 1499191)) (node (lf 52232775721031) (lf 126450683035724) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211535) (lf 7453313345080875483148) (lf 3211535) (lf 3211535))) (node (node (lf 1302559) (lf 117657073041494) (lf 891813888269008952) (lf 1302559)) (node (lf 34638576148527) (lf 8855491092258906521644) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369789635) (lf 5460866824533992112136) (lf 15369789635) (lf 15369789635)) (node (lf 3211583) (lf 7305739396888977145876) (lf 3211583) (lf 3211583)))) (node (node (node (lf 11074084997) (lf 3424627) (lf 82470352175126) (lf 11074084997)) (node (lf 7046750217) (lf 1080966172666970136) (lf 7046750217) (lf 7046750217)) (node (lf 44535120453701) (lf 1116992771199696950) (lf 44535120453701) (lf 44535120453701)) (node (lf 130857656139946) (lf 7305676339897124077576) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1695883) (lf 131948911755275) (lf 7674737335355692335136) (lf 1695883)) (node (lf 12819226795) (lf 98962086723612) (lf 12819226795) (lf 12819226795)) (node (lf 5436465223) (lf 9150666026733141884986) (lf 5436465223) (lf 5436465223)) (node (lf 16712130775) (lf 7453160222693544607756) (lf 16712130775) (lf 16712130775))) (node (node (lf 118209782145171) (lf 1080966174479351866) (lf 7674755353052736733222) (lf 118209782145171)) (node (lf 135802102669479) (lf 7896017206044386557996) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108004270019068054) (lf 1080981565829988436) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3522841) (lf 7010438369321756573716) (lf 3522841) (lf 3522841))) (node (node (lf 12819095703) (lf 136348770959450) (lf 7674737355146901635140) (lf 12819095703)) (node (lf 12819325111) (lf 9150422829054728552500) (lf 12819325111) (lf 12819325111)) (node (lf 15369781444) (lf 6493920521460625080328) (lf 15369781444) (lf 15369781444)) (node (lf 3293511) (lf 891794096388620308) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122313) (lf 3244417) (lf 7010501423015074758682) (lf 1122313)) (node (lf 58827831861283) (lf 128649974611992) (lf 58827831861283) (lf 58827831861283)) (node (lf 57730333810761) (lf 1053942375477100598) (lf 57730333810761) (lf 57730333810761)) (node (lf 132507192058063) (lf 828737105206640648) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5436088337) (lf 1116987274916986924) (lf 7453250307880231714852) (lf 5436088337)) (node (lf 3691421747) (lf 1026922976333217820) (lf 3691421747) (lf 3691421747)) (node (lf 62127843418185) (lf 963880277460566088) (lf 62127843418185) (lf 62127843418185)) (node (lf 136905708208312) (lf 6272613637970259607564) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 18143619751945) (lf 1053952273028038728) (lf 7969903260431649685546) (lf 18143619751945)) (node (lf 3825655861) (lf 900814489111822380) (lf 3825655861) (lf 3825655861)) (node (lf 12691760790363645214744) (lf 1117024657037197396) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3260711) (lf 7969687075554907602964) (lf 3260711) (lf 3260711))) (node (node (lf 11208532131) (lf 100059182235672) (lf 909835982688829510) (lf 11208532131)) (node (lf 5033746499) (lf 963869282075836468) (lf 5033746499) (lf 5033746499)) (node (lf 108203214755541699262988326) (lf 7231799291609604079624) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375445) (lf 6789095455934860443670) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138821) (lf 3277151) (lf 7453232285785140805654) (lf 1138821)) (node (lf 125906229502117) (lf 1116987273641295896) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943860034904068) (lf 9150611980239078457396) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 62129454243913) (lf 7305631303900850290696) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1155085) (lf 9328869400) (lf 7453340374375221149722) (lf 1155085)) (node (lf 1351106279510458380) (lf 136347495645208) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 972888033719779464) (lf 9150485882748046737466) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507191877809) (lf 7969930263337716285448) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013707411) (lf 900819990092513334) (lf 6789167522324991524902) (lf 12013707411)) (node (lf 11363446580124630417428) (lf 126450682986524) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 6107586579) (lf 9150666034429723279432) (lf 6107586579) (lf 6107586579)) (node (lf 3178761) (lf 6789149493632830849036) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957989897410068490) (lf 126450682986507) (lf 972874283515314224) (lf 85232590957989897410068490)) (node (lf 1414164371814629402) (lf 1116987273641623596) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1777873) (lf 1080992560946430042) (lf 1777873) (lf 1777873)) (node (lf 3522869) (lf 6789149498030877360148) (lf 3522869) (lf 3522869)))) (node (node (node (lf 872488965) (lf 3359083) (lf 7674728322658879438870) (lf 872488965)) (node (lf 1035927981061849222) (lf 963870381587218456) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821735768226848774) (lf 900819986133090358) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1925227) (lf 7010510420318724866056) (lf 1925227) (lf 1925227))) (node (node (lf 385031) (lf 102263909990428) (lf 747685506053357600) (lf 385031)) (node (lf 7449485359) (lf 94563637493788) (lf 7449485359) (lf 7449485359)) (node (lf 128656485138570) (lf 1026922976333479994) (lf 128656485138570) (lf 128656485138570)) (node (lf 1859763) (lf 7305577262904345001996) (lf 1859763) (lf 1859763))) (node (node (lf 98966046916740) (lf 1116992772475125814) (lf 7453340380972290916390) (lf 98966046916740)) (node (lf 34638307581975) (lf 1117018059967332380) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 1080989262411497548) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326223) (lf 7453376395475658784780) (lf 3326223) (lf 3326223))) (node (node (lf 6375612447) (lf 1080981567373705302) (lf 909828286107435064) (lf 6375612447)) (node (lf 11732412989545260630046) (lf 7379517383576880857140) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504007331) (lf 6124949611188743929864) (lf 15504007331) (lf 15504007331)) (node (lf 3326271) (lf 828743701605318676) (lf 3326271) (lf 3326271)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 6789122479731647971354) (lf 13221601413)) (node (lf 7046897701) (lf 963880277192015896) (lf 7046897701) (lf 7046897701)) (node (lf 48933703852103) (lf 1035927976699134006) (lf 48933703852103) (lf 48933703852103)) (node (lf 1957999) (lf 7231916385199915925512) (lf 1957999) (lf 1957999))) (node (node (lf 1695903) (lf 136348770959388) (lf 909815092638990368) (lf 1695903)) (node (lf 16040583343) (lf 1080962874132037660) (lf 16040583343) (lf 16040583343)) (node (lf 6375989323) (lf 1026930672914759752) (lf 6375989323) (lf 6375989323)) (node (lf 2023607) (lf 6125012663782550487052) (lf 2023607) (lf 2023607))) (node (node (lf 963870386419851398) (lf 109960491532360) (lf 7969930279830390702118) (lf 963870386419851398)) (node (lf 100617327796375) (lf 819749695282135084) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 128649974726740) (lf 1777753) (lf 1777753)) (node (lf 3277083) (lf 7969669061156398088212) (lf 3277083) (lf 3277083))) (node (node (lf 18143888220177) (lf 1080989264223535204) (lf 8781541999571487998020) (lf 18143888220177)) (node (lf 12819292319) (lf 900818887560986676) (lf 12819292319) (lf 12819292319)) (node (lf 15369535652) (lf 7305577260705321746440) (lf 15369535652) (lf 15369535652)) (node (lf 3162443) (lf 909808495569223700) (lf 3162443) (lf 3162443)))) (node (node (node (lf 79791760533807327459983364) (lf 9059926040) (lf 6789149501329412243482) (lf 79791760533807327459983364)) (node (lf 90068884532267569981440010) (lf 6040485912) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99135754527527676485877828) (lf 8855464076158700388406) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 131407411994831) (lf 7453367386077380771848) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 11879456909) (lf 98965375254580) (lf 7010555471708161441828) (lf 11879456909)) (node (lf 3959873587) (lf 109956263641116) (lf 3959873587) (lf 3959873587)) (node (lf 12396716465226540220432) (lf 8855401035659521736776) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16510730430) (lf 7305631306099873546252) (lf 16510730430) (lf 16510730430))) (node (node (lf 48929945329673) (lf 1117002666804314119) (lf 7453313364872084783152) (lf 48929945329673)) (node (lf 8120639543) (lf 8855337969871575646252) (lf 8120639543) (lf 8120639543)) (node (lf 16711885015) (lf 1080981565830021206) (lf 16711885015) (lf 16711885015)) (node (lf 3522857) (lf 6789122476433113088020) (lf 3522857) (lf 3522857))) (node (node (lf 11476983971) (lf 5637373976) (lf 936857581124190278) (lf 11476983971)) (node (lf 15235326147) (lf 1053941275965423668) (lf 15235326147) (lf 15235326147)) (node (lf 127008828350631) (lf 7969669054559328321544) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490133) (lf 6051252714582900473878) (lf 3490133) (lf 3490133)))))))
set_option maxRecDepth 524288 in
private def p35628 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9349c85397a27e4e568c19393849e39ea9c8c2531cc54e3e8bf824f1ce14e369c5901f067644ca9c5c33f067240ba3f2c7c10fc94e26394875990de1d629c3c11302c6053a9c2c03708594e0e0e780e2a70300e421652a9820a4aa297ad2f504fd0a3604d828ca6ff01bc02b8084a6fb213440f8598a6f703e426c80c6810701bc041473b8e76031a9bcc05324694dde029806f25614dd602b9234810715f4041525580ae49529b9c05324a94ae603592b8a6e3043427580e2805700ac0118080a6df4b84056536ba6d605629b6c07102b64dae01092928117016404553698a6a166a9b3c5090d514d963e7871ea6c74b043e8536190aa20d29a4c3f726914d7e08687d2a59f1f443f0c8710fc11f4e04d82cd01c512f604e84bc8e73031c96781508e6b031c39a873910de217c38f87d300fe002421c44c1813a13029aec6970a014d6e03982cf01c54d6623784faa6ab070c0489354a6af0bcc3468500a6ab045c19f92eca6a709fc00a8198a6a300fc056534f80ce118c21d534da4ce1aa239fc73f018d4d2e033816b02a14d2632084b6a68f1c8c3f853458e6a031a99cd339018d215643988550d691d1e3a3886f0eda079a91ec06124794d0e3b881e6a6830e641dc533f90e21dbc0f1533d909a1dcc0f1533b80ce011423a807ea6731cec3ddc84d0f754ae608b81c101260e6419f8199264a4b443ae470f8036031c95c870ea66f20843c452bf81364afa3e4c85f0f914cd60fc82b0a667046c11747d98f821f62998c7bd10421d82945d28b25fd4b8697080c6a65f07e4112532d8e6e031a95dc399018e4aec0cc5227818e14049138734a6570b4c35052efa5de0782964c1f725914a7608d807125394ca603380e7015201fc993c7230e594c9608b814e84f30e6413c529f80e64a7a6cacd95095a34f23cbc8730f2d1eb643987aca6474b443b85321909a1e1a98fc06f263b0154949530180de4c0298dc7f50f821cca98cc27b262f02a498ac78910421cc2989c09701fe0aac97347198e321fd2988d311026604dc5905311950a04e4504530f859e08ea986c79b0efb21443be530b819a036496b471b8e361ffa94fc2cf253d203e439880ea6134b443c2486590ce2192983c73d018d1fe643987f8a60b0be418e530385f20e7a980c10525ad4bfe17c831aa5fb0fbc951c0fd25451d0e3a188710e414bee27680e2a5bf03ec96f52f9832e4baa117c07103ae08ba97bc32b04494bae17c92eaa5eb031c95c87828f0321bc3c052f383ea17c411b52f190be1dd2977c7710e47217c39152ed80d2031c9678154a5d70c6c940839e8f5721d43d547978f2e0c6a395c8710e554ba62e687798d6a1de441352e780ba02c2972c8710f054b8e0dc81ab018e02ac970c73510de1ca296fc09700a602c238cc0c70e321cfa96ec739018d4b6e42f87d2a5b30fdc29f8440a5af015404052d580aa4922969c09d09d2038a966d2cd018d4b4642f874aa59f1d2c42f8738a59b1cec921814ea547025c95152cb90de1d1a95bc069256d4a9606392a50e3d4b2616d92c780e60d4411d52c5909a1d7a961c1c1029d4ad695a8746a58321c43ad52bf83f20a423e7c86f0f9d1c3626b806d038a031c39a870d257b1fb427d52bb8eb64ae64388736834702640d152b7818e1cd495ac70d25671db40f152b181f602023bbc11b02b11d363a6884d0eed4abe3a3886f0e3d4ab60f0813b0ede4aae43887428ef321d442947158e2a1de2954c053010121064398840845f0d4c0ac4227844e008c11752a7892a4a6a0d3c0990246069a952c86f0e694a8e02d80b0a54301cc16d929f83ee08ea94ec1d702b14a6e0378086a533009494bc03904494a5602c8492a527040c04052918132069a3d4c6750dfd1c7638e87a8a5034a043d5528f8402080c361471b8e3621aa946c19703614a2e431928990e61e5a943c305065d4a160fd803aa507017411447a190ea1e82940c8750f2949fe28b852ca4fb05341a2485790ae1ad2406c7670ff7219c3fd4765901a21d43b2527b8da61bfa93cc6d30de91d5638d8754a4ef1b4c3795275902a20943d952738fee49c643a880ca4df1fdc401c875100549b61d683af06260a2a935c31d24d31d9c3ccc8670f31499e17882e901c5499601a80370b89498e16b8288a4c30b54145525f8ac2497628a852aa4b7008401b8426a4b30eb41d8809b03f20b5c1455257878e0eb292ac06f020a0202929c329023e04fa2adc4010ab5494692886150c52351a928cd4d0c2e3512927d24f1d3e1184747524fa49a3a8c2328e8ca49b11dc22f8e92a49701d422686e10895492603781030105491e00480050002135c22f853b08720544922c7d5248721343a65241860e0cb206dc0d701b600ea0fdc1fb03fa1b0a91fc07509de112a91ec32b027d48ee03a86f30daa1b5c22952398242149291bc6b70d7a155a91ac103246701bc0405231820601bc24a8082903321bc40c522f8236050237cc5830df148b636986f6a45701bc0828084a45313ec3e7922790de1fb22adc09d09de12ea2aac55b0d721552911c09d07f6488a912c06f09d61234226449380de041c2498082a44713a425d52218446086c01d428d85b20a3290fc4ad0c9120a64398828a43b12b42c8521b8a06142c07152198d7a1ae4307860905ba08ea90bc1ff05aa090a90ac43508fd) (ReplayFast.packedGroup 6 0x26c148428981360a22145c09b05150a3e04d828e889b01d4226415980e205620afc07102bd05860388160811301bc04440b1812e02c205ac09701690576038815c82b701c40ad408580de02120d0c0990341069604c81a4889f01d4227445180ea1142225c07508951d8636a86f28e6f100491f473180ae48aa0f7c0592461031e0399216810f0b7c97d4081810207bc89f9183213e45bc03582bb012207d43b090cd037203d43de8f3b052e06ac13d87830f1221c441087370e62031c054803d007e012c0438e7a8f7b460c3de93928ec345bc0fa909f0122460c15d93a11f861d8479d80eb052e011c0d693188ec30ef49ca4493838a47421dec071077907be0408493239207bc8488e63224e4594798809103860b1c1cc81f501ce09fc3c488210ec24e4498e917f267e430c0d593a922f23ec414c910125630cac9d641efa6424d4c0f792b126614eb6030811b02894ac60fa824f057a38849588dc683df024415e91211c8a42f4790839901e206ac01f829703dd4c869d3932126a74d4c8415321a742073c15e807103860e649908159057a07d40889173049e4eae6f081ad1b8d4c860498f211f420a5c08a81ad04fa4c840cc53a1839e1dde0388776a39302048e49091224e459404881c307320b1c0fa827f0f1220843b0930b21864ea47d8811b00e24e840ac53a9812204540d48198a393124c8e493a7a66244829d2c5c100754e5e15093418f361e3e428878ea393124c0409341272e47249a953a1819a4e7e02d80b2a72f024c15e80711c8a420c85e80f103860e649b58fa1023605640ae80cd22b64e5c438878325cd4e5e03387370ede031c271914d03ce152c0c29158a6d705dc0d4875b8eb607829a9c24f1c214d06040930b839e01c40ac802101fa02ce04b80b28927020403884932122449c8b2809103860e6416381f504fe1e2441087610f7a3cc498e933f218606ac8b9811526163ec299fc071039e056298ec0910222046c0cc81ad1f61124e0408493263a4c92985d30b02b14c96128917a8b03160436b86f2a63b472498bc25121594ac60758297035645e2951c111023645cc949d293035606a476052939e0206b47c351c9857a024c0fa839904fe1e0c43887b703860eea8bcc093073209fc3c488210e6245cc00280a8a2e7024c0e1839926820662249c2bd2242420c04981c30732124c85e80f50f7a3c8414b81ab04fa1e2441087310ec24a8a3adc0930ee61dbc42688710f0e1d6c9a947bd80a601c4958449380e2073c9b541efa62e09f2040c1ef010244fc8c1909f22de40dc03582bb012207040fa87bd219a03d49bb8f3b052e06ac13d87830f1221c441087370e62031c054803d0096021e8e4806f010e124c24491cd09ae472a3dec2450eeb4dd488643bd80a64a4a040c0812122449c8b290290122070c1cc82c703ea0cfc3de4081857a4ddc3ba806b077a42348138f2901d6091487b805726ea43040d5917902de45dc048806f0102021c0838495091e45d48b891730992012c26b92e2a2f3070c95a875e877b0af404981f5077a3fec76b81c3073203ac14b827f0f122084398876122f2402c0d592a3815200140cc5179a6ea091480a43bd83ea024c15e81c7067e45e4776829704f61e0c43887b7077945e619f81c703ea024c15e83990f791dd615e806f2242420c80f8f210126070c1cc8117052e09f43c488210ec206640d581ad217a4c747d0475f838601ac19f932483df07bc9cb474ba67e1e0a21bc091274907be21b9179224e44847229083203e024c1cc80f10386045c951938d0ebe067c0cc874b217a05ac0d48fa103de1e0c438876f03cd07be02d8093057a09fc13e81ef03e60a4c97b90ec8e97024c15e80fd25ce456c3c188710e6e1e1442f874b0ee94b9e049809704fe09f40f9829325ce43b23afc1c301e20e6404982bd0eb61d7c438884d0ede1e1c13f827d03de07cc14990ed00ba4e7c85e816b03c206a497b8fa0a73f017404b80fd01614a8e08b81c301e2019c1cc8093057a4a8c0cf915b273b4dec0aa874f27320efa9bdc59326734ce41df52a380ce024c3ae875f10be21343a58787264a09f40b58165052642f49518fa0a2f34e749cf82c70122070c8bc91652663093c72c4437a72e4cc421b939d224e44847229083203e3c8415e8093073203c40e18117007e0a5c13e87850f061e2442f887110421d2c39b8731015206ac85e915b0eeb03c403382bd018e4dec2c9915702a205cc39ec5a522b110de9d09397266202440e18437224e448479082bd07320a5c3dc827c886f070c048806b058e1cf4731916520523cc41cc81f5022e039c01f827f0f0a1e0c42f88710e221d2c3ba87370036055411b80c707e210dc29a85e109a6463c229c07508a51cf616381c301221cf48bcc39903ea1ef613f87b98f0621c43db83be8e7b409c72c80f122f2045c163806b038602441de87b90f7a217c410874b0e7a05542c980c6a6634cc49d0d083273f38441279090a6634e8404881c3273e070c04882c726624594814839903ea045c9d2c19f26834c8413f5331858e093c0e180911cb237ec1cc9341022e4cc40cf53a38cde1c0a9d0d3a121060cfc7fd53a18122070c9ce939fa24e448480f8f21057a0e6408b8297033e09f4990d3210ebd4e7619f9029049e37ea9cdc10b0a214e6641087bca723)) (q (ReplayFast.packedGroup 6 0x1d2e0d581e28e5f093484c4593800e02049a9824d1e6d020604093870e96449c8b283e31cc63cc489382c12122430c0d580e9263a4404048806b00ae164c999832b205248cc94d8107232e1cbc0b79199092a123c8c3918f00964d52397c0572466041c8cb929b01d206ac0dc872f1f62012c8c3849509124664923918e9f6302a41498225006a05122c9cf31224e0b0484890c3035603a498e910100ae02440358fb1008e164c0bd9233253646640838495091e465c8c3918f26ab132426b923e8b27449c16081b9022a440402b809100d64acc96587590fbe066c9aa859302a240a40eb815f14124a6c4fb8235140e1b74224867d0c21164e2c9919aa6ab0cdc1a9814f20514c7614c931ca6331cec40f859aa62f00fc07393188e974e1c040800726aa4c5c127874aa64b0be41ce474b8e964c929a4c4c901551d2e3a5939326924e4402382511fbe4ccc8275349a72600f40fa81b9012203d415d806b02c605bc9ca8dc71bc23a5c14b81ab263a012c13d8e311cfe4b94195932d028a00dc213849126923a529cac16f007a4e4402582512536483424a91e2a7270aec0fa938f272309447a2474b857607d412881b901ea3d1414b81ab0e9609ea9c7c0f503560a5c98c535581024d54040880507c64302003d083000e44829c3d37726a6398c893537189d6112a9acd2430e254d4e9bb93a726ee4d649a9536f820202ca9b5c3f9084d4d6612782511d354d561f19066a64714e40f1932302a14d4e0039082a6a314fc0aa534f8a5204f20f0c1e10eda1f7c9a4c4d91d312016003808104a2201486f8251049e09340fa9349263e3a6a9a5c3f908a54d2615c83e31e6e3ee414b80eb035a011c98c4805849e20141f1824d26f24e3a9a2c5350bc2114a99fd0db09b2437299ec4f307f21132998c7170f294ca68e085e9235d4bde1f9843aa56f13ac229514589e6038a402d3771c41001e04092f7217a001c95b470d900a214a003c007226609948ae400781ea06e415c93771e420a5c0d5931d21da015c003929b2466041c8ab870d1f424ccc80f806902de456424a848f228a453402584c909ae4932386c45502f6456424a848f228a456c8a684c90e19001e15c80f526ee3c8414b81ab263a43b402b81b901264ca4999929b2466407c083806922ae1cbc0548007009609ec8a292e509124cb426b914c8e5f06e4397532981ea3c8414b81ab03723e84023932181521cbe99e872ea63b01240f9931981524c5413d52f785724bdc790829701d64adc081931f1f4206b402380a90e521e0413d81f325ce43b21ffc3ff07fa1b0a987c1c50fbd4bde9bb92b79c8a099c8ae51838dba1bf213ec7a10f290206040833704fa4adc8c1909122ca0b0c1cc81c303ea1ee2979c05524654b8e0d69260a56f09f4992827d04a242b413e8081066e07d415d92b725c609443c387bb2456474a971c27b25c60a5c77652c3a586056a973c05724654b8e13f827b07320a5c79d52b784fa4ddc95b8e639cc6095c8ce52d982d6472295bd37704fa4cc413e9377256e020296bd2e50f6d4b0e372836aa56f4e4c19b81f50576093c708839903861ee63dc827ea4c304548b9437189ae1cea1b4c3690d760dc213ec081066e420c89f9121224e0e6416181c324c23c8414b87b904f94986841913f038644841618399224e020419b93771c8a03c495b90bd077249843db8fa125ca016c13e8293016d4ade84181c3073203f416187b925cd498e0e5939ca4c306e49b55253838a4ada386c0910e194936047936ea47f03a49715173858645ca13cc09304f148c6079935890f313642804877812a4d2243ac4e70b3921ce163935490e301b4979486f89be4b62433c08f2651217e0dd938690bb01d49b8485b83764d2a42bc4d7269d21460479350909f018497b484d88f2493203fc06700fd06660488198815b023c056427b812609ea0cdc0910335067e048819e887b01b421e443b80da10ea054c08f015112ce04a84b2887301b421c444180da110221fc06d087d0676048819c846f01ac11b415580d205520a8c06902a1054e0348152829f01a40a744b1812a12c225ac095096902ae04780aa815f023c057427f812609fa25bc095096d09f6049827c908b01c496b483d90ce215a41bc867106d1e9643387a49057219c41547e790e61f9a3c5c8730f151c4642f8710904b217c41e480990be20223a2c85f0e891f7e43793448e1721bc38547c390de1f7a3dac7c30f691e7e3e1879e8f231f0c3c8477f8f861dfa3b5c7c30ed51d5e3e18756902b209440a4805904a20123ffc8250ffd1fae41287ea8ed320943b4483f90a2211241cc85110711fa642887e88fbb21443ee482d90a220b238bc8750e2d046643a8118906721d441f47c190ea20ca384c7c10e11208e3e088228feb1f043fa47cd8f821f32410c821109d207e426881e901721344054773909a1dca3e3c8710f8d1c2643c870890b321dc38446b590ba1ad2429c85b0d691d0642c86b48e2f214c35a41198e82046200dc71700351c4e389801a8e231c4400d470b8e16006a915c39903860b0c1dc521785ae19bc1e38290a393045c03492c2a2f301cc98747bd813649823c4c09b24c51e0e03092528977027425d40b7812e02da11dc073047512fe04e84be848701cc121423f80e608fa11ec0730479090603982408523) (q (ReplayFast.packedGroup 6 0xdc2984c3ff084d430e0f083bd01de3ec400390c32626092485a50c3877a3ec4003824904a60f9c98991088f0313ac22643bd83c23ec400383bd1c224dcc77680e920ce4dd48619078877b07847d88007077a1e041f083e525734e0c07492b8a1b7436c07480f71e85436e78080ed21b51e069bb87809e8f20f4408858a877b078400383bd1e8e4c249808dc701d23882984c3bd1f62078405e80b90176001c9b981f51cf60e6413f8787103e1eec9de811b24560cdc0ae93691d313d1e1de80071f6207d40f080bb07ce4c7c73d93871ce10ef67d881f503c202ec00383bd1e7e3d1c9b99261a4c204548b98f3b01d24332930cf8701d23b027a3cfb103ea001c0f080bb077a3cfc8e492551c6204548b991a3048e443279fce7b24c237821dec3bd277538c67cd82471f710ef60fa8f4707ce3cfc1de8dc71e763cdc91a824700ae4e321ded313077a38c279fc1f5277a4c240fa931325be0a4c13d878525a23cfc3af9014a6133cec9848ed6a77b07d473d8dfb26130e643af930904fd4eee9499373277337840d48e20892719e437e41e183c23ec4249917b84ae45ea9dbc3050659124e00381e11cb23ec424993b5849645ea9d9c20f02754ec64228faa8927495487b41e19f62001c0f0849304ae094c1f091c0a75f13643ef53ad805e0562249c1e109263ec4856c25721594eae1f3825321314ea636e8700a3a7095c8e9539d807e11bc264807f264f4c9c0555317a7224c5a991d293273a3b5c0d5900a89274c8c0e18492a74f1fd4280539da73a4ac479b81ab218d4e7678981ab21694c8e7d881e104ae4c8a1b8c3711e6d4e3678992e31f354c8e8e9931785824ace0fa83bf873209fc3c387bb07320eea1b8d2e31f7107867d88007077e07841b852538d061bf2904c33d21310dc61f0909904aa42b20f0c371020a03fc084810d1b8e388474a81ab03720b04049806b03c10dc61b8878187c239c412a8e9a86e30b44160931707ca0dc40eb8e6324124c743c081b924aa42d23c0c2c1263a01bc0fa806b24a6015c9c192b301261e043ef827b09a60a4c071803111a620141145253a212095488b5209813e21149494e63845e2956010923286e30f941608a5507c24e3498e8371205e09548274371822e4e9c398938306e24e748de9323237d0dc6160809300d6125c24792531cc6095492191f906e24822929d1bf235e138c92953a7a16a44249ced2b51cc54e5600f9232a71f16d42eb538d83564e0e863825521bd4d4e3378658a62f4dcc1f092b99e6e09547a25015a05e091c80a4a5583720704805475b852609ea1dfcfb10582001c1df810501fe04247088e7b1c42371c9c8839903561d6a1dfcfb1000e0efc7088a552187092c8564a55a4aa41e23bad079048e42621dfcfb10582001c52a83bf0eea4ae473d90c31c414ae6160931d2572495488652b985824c740fa92e325724c5c42292551f354c5e92a90148eeb027c16081f503564a4c71090cd073209fc3c292d10ebe211480543bf858207d47a387751cf60e640e192e3257209fc6f08dfb0f0e4e843dd8337077d1dd6160931d0eea07d49719255263e3e6a7a3c09f058207d40d68f471cf64eac977c39904fe4d4c3c34f479e8e4c7c7e14f47858207d41cc81c304fe1e1c3dd83e7262e0ee419c8fb894ab3ec41608a5525de4e447a38e7b1c420e643ad52ef94aa3ec416081f5000e4bbc73d839922e609fc08a878726a63782977ca551e8f3ec40fa93771e7645cc95c81151dae21147604a55800e3ec452a8f471b8e38840d4939f1bc13d1e16081f526e64e3c79d4a5594aa3ec416081f5012601ac7a38e7b1b8e0e640e1809704fe1e1497292d1265a1d7c2698dfb248f01c49c14f479f620b040fa809300d601bc9bc8f3b0732070c13f878525ca4b44996875f09a63b5c0e780e3075e223279fd0371cc6468a52acfb1000e0b4c9778f3f1cf60e641d78a549e7f4e4416982c103ea024c0359247271a3cec7a392930732015413f92e5265a139479f9393891a0212923c2d3058207d4035938d248e3d0a9c8c1c3037243329c7d2930732211413f8ed70f0a4b443af52efa5de001a9c6c05301654bbe16081f505ce0f9c9778f3b1e6e4e1e1cc81c306721ee2977d31325be38c671882471ce1491e0498f3b1e8e0e640e184db25e94576977807e9f63001c7d88e45248e0f848ae5355858a4b729a9c7bb262d491e8419121227e491c1cc83af13f1491e7d88e45248e420c7908007035642f41f3915da26609a48ae531787ce48ac19b93a12719430e1cc90c294ab196452a52479f623914003931321da09848ae51c987ce001a8cec46922b946661f2913ea32f3e848c7c05b26dd3ec6841800726ee3ec485e91992266463c8cb51999e4203a40d5912123320f8489f519985864c748cbd25521d93ec61f391331f62463e12f915ca2ff0f1407151658282052408f832ca20316ec32d50c383721d6a848c3f3087140a633880e29f634dd4876408780ca109a040c1d700e2021a003c007224e02048bf825523391dbe395876e9e6306b498e459387fe10aa003c0070102164c126916a9cc70cf48e448058b6a196a397c7450e59164e00380810e5e001c0fa82bb0b260a5c13d933701d6024c0358081100a06e40d5938f260e4c5c01e804b049a39c48d492952376135c8d784892535) (ReplayFast.packedGroup 6 0x4ddc86d434f869e0e5e00a8397000d0d3e13f8007069e09fc00a81e1000e0d6407683e707ca42b492a901526ee3b040b383b8872f0f9c1f28396877346ec0768f36872f4c7c856434f9c424dcc86d427f802a0b040fa806b0126078400383bd07720efc833818302ee06140b590991ee642a47fd811b2666427c85581bd04fe429c1cb80dd069e429427193070e2a4cdc13d8293086e0cdc3c3815c886f043416088711e7e42ba1a7c54b091605741a79370872f046c85582c103ea01ac049815b0a9642942719307266e1d6c21b427f830642640bb8f7302d63fec999909f037a061485490ab058207d4035809309b24c1c3ef873b266e20843f6881f04fe09ec1cb82930bde42bc1698437019a3e1a21bc11b02b2056c372854704923cc483c43bf87720ef400a82c103ea01ac04981e1000e0efc21b82531f36046c99981d702b2056c8df90c71d3a0cdc2a581bf235e138c9838715265208da21bc00703c200541de83b923a639ec1df843703b2046c3ba8185272207d403587850f720cdc0ae870d0f0f1534380470da416138c38691f48eeb4e4416081f500d6433486e83990f0a138c13f90d50f0e1eec915833702ba1c362a88700886f4e4416081f500d6024c21b811b02b2056c19b86e50e1a060c0c287750f0a4c1c8e791a3266e151c13d824905264434798c1fb109d1dd63dc91cf23a2152c27191ca8e1b4e4416081f500d61c348664437a72204340fa806b0eea1e142698437030a05ac825904d09ce138c82890430d3e122c288443787320b040fa806b0126402c21b90dc9d2f170c9d24e7b9cf6094c74b81d71e613a5e73d8253077e0b0403580931f36046c999815b237e431c8dd8535037e3a5a7cdc2531e633cc40b583e1205d3cc61f090c69d3b431c0c291bc9cf70efc16081f500d6024c9c88e7b01ba033474e811b1e6247348e884d9260e1f7c99b87ed04f60a4c7c3c07d26ad3cc60fa806b0f0a1ee499f8337030a0574798854b1e873d0c26c84e323e53d0e90384d723ed3cc690284d924153a761df81d91cf518062fd86010d8539ee9c882c100d6024c73d811b02b2056c19b85350f7247348e88e9789b24c623dcc2c103ea0e643dc4e7ba62e1dd6866816b206d0efe0fa82c10eea0f841df47758eea05f40bb90c68eeb3e1c0c18fb8877f4e441df87749ce31eec1dd47759f8605dc866470d80e20e643c2827f09a61e1c3dd922b066e05640178021254603fc07182e701610ee61de8015000e0ee49d545ef839619ac2f885eb0bde16642cd851b0e1a150a1dcc007077a00540f083b9058207d41f283e725de094c8d143b987ca0f9c0fa877526d20f9c3ba81f505820e6413f87870f76070c1dc833726164e2a3bad1a302fa3f0a1dec015058207d4035809303c2001c3ba83bd1c2238840dc873d1cf604347988e71215a061c0b682d11d2e37ec08d81d702b2056c74c83370a963a2c271932d260e4b9438a827b10e20a4c74e8f3f8d3e0bca798ce111e7e0b040dc92b29cf706e416081f500d6024c74a8f311cf63d0c738816d1bf6046c0eb815b1d3214d426c932d0fbe1cec972876d103e09fc2cb819703c93d0e74a8f311e7f0f8473d4f3b88a61272798c1b903ea01ac7a1473d9c4237849dc817922ae3cfa1dec007020a00540f092f305820ef492a90671ee641e49b98eed035e4c721ded255058207d41de937725261cf498e8f9b216a05e4884473d9d823cdc0bc8f00877b495403792a925260ef41f0873c8eeb005416081f503c2001c3ba8f3b1e6110de08b833f24c610da798cf31229a38428abc3e11ce145361f383e521593cc67988f7307ce42640c085a5215144fe36f86fca17b468c0c091ce8eeb001c00a82c103ea1dd479dd31f1e763842856ce71058207d49c38e7a9e770f949778e7a8eeb001c00a81f500d60d643ba8e111d320f940e284d90f0a39ea3bac007002a0f9c92a8f3b0ee9407e12390789e77001c00a8f3187ce49549bb83e5058238c41b88f3b1e6244321b8c1f506e2091c9c64f43a15a3a6239ecf3b263a44321ded173271a045498e8ec086b307d474a90a71fb64de41f28f4325c6473200ac1e1000e420c1de8e4500ce1cf485e818301de05dc0c2816b22663e848ac901f02364ccc89f915b002a134c26c84e322ae45342a5848b02ba112c1a7c34f06b23ec620284030d85005685e81b90f0a00540f98e6321da4c4c991473d877a39140f08fb101e6039c8ab8f21232e05fc39e4fb1800e0ef472281e11f623e848e49133031205c48ac901f0236073c0ad854b229a46740f083bd1c8a4724899818922b205c480f80071f623e8408d915b039e056c2a5914d09c6420c0e2853500ce4664861c09305861e1439f80190fb210e2856c4d90f093ec60be83e72265398e04982c325751e1604982c307324bd21dec007020a4bcc00381e124aa43b40f9810521063e8408a83bd217a05e40b181a92266407c8b98e63227d0ef6003925521da3e8484181f326ee3c84971919883c3001c7d881e1077a1e1472c80e71e52092498990f68f0b0ef40f080070f0a430407493731e511e161de8fb10ebf4dd49da90f6877b3ec41de90ad03c20ef407380ef01763ec400390c31e024e0c9dd81f5073209fc3c292d10ebe3b5c12482531e264ac479b5383a7064eee1f28f3aa70707d41f3936984a6)))) (q (q (ReplayFast.packedGroup 6 0x4ca69968f569f8b376c0b98fc4920f0bfc04d8099120e0c743ca9329265a053419f89b7032e3d9a996cf5107323d2a483c0991216241c0cb814d1e954ca617f87a10f560e7c0cb89b724fb1b4493e52eb85fe0264443889f063a065c3ca8f4b1ece1eac19f839ea4df14542b2852c9bd74c8c4ad8deb11be45be0cb89d68a831b440a68565026a1504890d26f0a59422e017801f0281409e13984ad22de409c19f9120a0eb16b413984ad0c9541762968fef863a38363cf88009c0f025c04d80991dba41cc14b90749bd7237c1ba809d003e026c01880991c1a0a4c6f58e0704124bac48d832b045220144f8827321160f8c7b44e079bd6383406a80310476032404b801f01360264459923326523b7483b8fef20e6381c14b83e107c605ac82e5329813a026c04c821113c220144f882731feb382c124907c9bd7383449f80d50192027400f809b006202647fa823b20e208444f08805246627c46f5827320f9383647b93291c1941c6838833f1fdd4ca647b893f01aa032404b801f013600c404c88b31fea0abc1f39233047637ac82c8e0902d63fc26f5c33f1bd609247f74ff581aa00c411d83b5127e025c04c839306563fd41f39061a63a0cfc7a58fed035e3b327fac0c9003e48cc45980992752270c0a68ff11bd6093c7fa4e0d8192025c00f809b013222cc70682b09ff318b42e64e0d87c20f9c7fc923320c205ac706532381a64eb298ec097013241647b381af1dbd4c6613983a30c8e20fc3d85317905a172a985c2112155416e1398197211d3da604b809b01323b8482d81af1ed14bd61da93a8a5df065c4e652e9813a026c9a94f6d812e026477dcefb1ed94ac61bf838511f13bee9588f81035a3bea7b6cf6d20c14b8e04b809920be3b940d78f6aa5771c7443652b98e620fba36bc6d70ded3bbe0d781a91ddd4ace38389569edb3db40d78ee6a56306a40d58eba9e0b06b478252a985aa07fc11e52a3a55e053a931d26103ee45e4371822507ca0c14197922f06d94986167920a840b081410386c2a47f024c15c9306a41707dc11e52078be210fa902c1170e7147de04a84df0fbd47d6133824d227547ce07f82a70161474e0ea83a92521474608491cf83a2038a8e6c4f308a1472e16682a5239307e4144424d849a39a4129912aa37f3ce40238fc0849b099412682631c9946f631786291a2d46ee30e86230c2e34428b8c07122e1468e2d685d0a33b13142618ebca3331fec4214437886e10e28cbcec502e63aaa8bdc6d722e715fc379517180ea15528adc4f30df90d2608580fd1d850d061a086ad0691456620286fd0bf611328abc463087d45362c384b0a21b12b47765109809e4d3a87bc09b05ae038a86ec5290aed1d0e23985290e8601fa86dc113022e3ab23a1c74302791ce60348738a1ab019401d50cd8dc61b0a85ec4e50bca10ea85ac0e101a208f40118084a15f074c0918160a0f313bc83c50ad87820c341d5433ba26e0cec81050ab8b561732854c7c1104d42962d58716a13f16ac9744149823a4a420a1c1490042050a846c80d036541e6200844ca0a3172c4158842a09b0c8435885d0885f16e410c85d8884b1094012842ea0970fec21350438de61adc2ec50378f3e0c6a817c6bf0bb9407e40987e9099d405618383b0a0171fe441485cb0d5e14aa7e1c21f06650ff635e85d90bae01941fe842686630c141984f9ba5024c124f2c7fb0f5d27662da86549397024404a885f0a2e20443fd852c933f1f1c3f7498b8b7216dc01d43a18742272c409883f0fd20254047865f1f3627944c584cf0816267c20a938f13b13e6e04a80930c910e864e588170f6a0e843814f878cf6038a79fc2df0d153cde09c81b29397024404a89cb10be267a798c2ed07d93c06142865692a316d42ec43a18122024c1da83a1078e254274ec28507553a5617c83a29cf70b64718c1f9051538461e3870090e316b4325485f8a2e16423ddc02104491ee61fc848708951e1e9b085f48f0b017c05947758e561f423afc0690a7e21bc92281548eb7011c03480e90eb6217c96587288eb706bc054473d8b761952386c2bd267117be022845d087610de9b2807e877f01349d943b9877238840738f00877303bc0748dc6872f0b4c34f84ed0d15069e0e981a686e31a442f2866686b304a41839290869f074c0ac427f838e0cfc0a741e1823a0734948407b844e08a4184832e802b03b402584c90159001e00381e1002a448403d917b1cb101ee84681050ebe430403d916b02da05e49d8902680f7495487b810500de0244035930125523eac91980891e5205ec0b1804d004201648bb9027045e45c424b848f22de3d0c8ba82c7099248fa00ac1e104fe01ec13f800706b20054708906700de03a49548eec802b0d6413f801503c2001c1a7837126023884074918f1b8d0dc60fa873d06e24ddc95c437180de4aa494983e124c10d3e1ac827f002a0784003834f06e20ee41cb8e2087730394422439781ee3a521b8d0db03ea4ddc39e435986b20dc498f8e1086e30e5c1acd1c9002a001c1ac8e112132495480f4359a39200540f0800706b20f942d290ad24aa4ddc1b890bd1c610d6600383e504fe001c00a835901da47248569255077e0ee41238f12877f00548e4937721590ef624b8088869f09fc003834f03b603dc86d93731d290d3e13f834f1c42) (ReplayFast.packedGroup 6 0x7c215859f136e261444f814d124d3c36017801f0da61bdc2d081411ded3b8e1da8ee18da61c0246cc13524dd196645e8659031623dc46f932301aa027404b809b006202644c980a71dc209cc4f889d7032e236488082429dc3025c04d809922de3b823d4c6db0f513b6610885d29dab026404b88d9263a4b8c19e8ee31e95249e4938ed909863b52493c4c5098e40fa492c2c10fbd248636a86f4920f0fdc38748e581aa2386018823a917b249c45e819711c2027404b8033003e026c04c89251242029c7708273126a2014495842d120d1b5e2bf86d68cb3239432c88bd124e065c04b809b01321c1c49d92e9126a09cc77080a71241263e32f87028cb3062c472809d01361964139898f119a2314256837f22d5263e139809b0132263c7ab837f2111263e04b809b014e0dfc79346598cb2239246ccee51d9a0cf476f4659813a025c019801f01360264383865911b227bc4d589d1131e20140cb80a7085a277c483c4151dd1196632c92e9120d19660c592e9131a0dfc32c4edd882a394e4298e178ffe14aa6f5c7ff10a52396470818b06fe23926e0c7b5032e0e7a472c8e51169239e7bf8f6b03563ae2472c8e70e0e23d432c819711dd196604e80970066007c04c8ee52132131c262909721361424213418ba646062c6f586591b82394c4708e170d9623ac45a88e50ae22212472c3751dba1ffc43587070dde23d431d86a90a12239276ec885026a14b428b88ee9c2f394c06a83e707c200c411d88e1116a422c70b4e539c161c1c06a803104760f9c1f089031276422c46c8e179dee3db41cc8f0c9c17025c04d82b09c0f20b43cd4dc18cb2062c6f588e32566240e04b809b05da0ac247dc2f702660c72445c2f70639196632c88bf2116251c4a58293003e00c44a280a71206089447d820f1115240e04e8097120622344aa8135095a3b02445c09d012e026476e8f130b0e3c5a427c66910424c1a3d8c4a709521c3a32cc18b1bd64c8c32c888b013a026c40280d5006208ec1498375012e381c70b884f1e161ec41f383e31c16241c7ab8e53014e3c946e0824f1e35394e04e809b117a409c46647b181363bdc45e88830f624bd4465814d1ea237c40bb90028f630bfc365839d0f5e1ec443287a50f1e0d0c14e8251119215c43774e179c0e0354018823b0136439470b90f304a243ea70bc099013641cc06a803104760f841f38f809c0f0354018823b0136381c7858e171c7209848914e17812e026c1248fa31be237041f083e71ca6385c19f81ab11793c2e06493949c0f026c04c907d0496423a445c6592646062c6f580d5006208ec14980c9003e026c04c82291c0e233c495888b2466271c0cb8ff49c0f0a4c018801f0452381a445c09b013241cc78583e31115381e04d8631042243ea32cd323031637ac06a803104760a4c064809d012e007c04d82731c0e0f841f382f31e22201432c82290cda3cbc1cc8f3d0c4a18c44ed4f3d9e7a0a648874f2f852600c400f822901aa08ec04b80991e5e24ac318821120f53cbe773829920e241da773cecd1dbe0cfc7734f11926a234c483908b1e1b025c04c90611ed93b8e0d78fec9c0f09cc0c58deb01aa00c411d8293013a007c04d8f111e1a3b8c7038229109e201449a88d3263a08d44f3870713de19d43514f0d84e60a4c04e809b1e5e241c40292e91e1a3d5a797c09d003e026c0188229100a241a788c2730526025c017801f00620f8c7e283991e5e3c4491e82251206241a7e2c293012e00bc00f803101323b8c703923d044a240c46988a9134a263409a80a71d59382e06a80310476026c04c907d210e093c7054fa3849209147284f25812e026c79281ad1f4d3cbe14c82951e5d3e064458f0b11793d5e462819713093c367ab8f0d138d3b8e04b809905320a547714f119e220a5c87f4f7b84223da62d685cc9def026c7b48ef7035606b47bd4ef79ed2025c04d8eb503523bda785c09701363c2c0d590b29e1b025c7ab88cd13a2029c17182111e193d5e7ab870711b13d5e04b809b0132065c0538e071dc60a547704ddb8e0e277a483d2ef11a5240e04e801f013600c4402865b04521afc199489b895a1912445d0f520260cfc872458b8b5a09cc32341b1895a162a0c5c02f003e0e4409f80c924660dd49918097013602641a2818b123a222c45e88f9124a0be418e879d0ed21ffc44d81b1266e145c49341b1917a076c0d88197124d226e99692eb07c63d5a1a2c3451206221c09c889a920704d40998902868b220c45c81371191062e0c5802f003e0e4409f8947120e23220c5c02f003e0e4409f80d5006208ec064923306ea4c8c04d80991f4622fc44188b905fe0c743ca879d0f421ffc0c58ddb068a372c0b7852d0a2e23321a2c2ff02d6061499683450d5614b26edcf791b9e3d3419f824f1f020f847be418b85fe0dd41c888b9063a1e743aa8883005e007c09f80c92466026c04c81db07c6062c03e88c30b06376c9944fa3805e007c1c8813f01aa00c411d80c924660dd49919333111a23ec17b831d0f3a1d543ff933903b60f9c1f1818b00fa250c2c18ddb1e9e093c7a94ddb9f8a05cc19f8fa28317062c6ed833f1ba54ce604b809925d6252c28b93378a5a05bc0b98dcea66700bc00f8391027e241a975cf4b1d5606ac7a64907a6460dd41c880d5006208ec975917b120d)) (q (ReplayFast.packedGroup 6 0x4d3c6f1452f9bba167c9bc847508de14bc03a91fea3af0a6c05650d1a1a2475a9bcc075274a14bc039914304ae4de2450c6230c5e229478988a0a6f34e94297807523b914be234846308ba4e948f5846908ba4e949bc8ddd08ba4e9423485a50a5e05ac869511382d64102297d3a508ba118c234852f23d601d4039914b049e463434f860d271247c2297d3a508ba11a48898ddd09c64de429f889d0392157c2bf88b1112e3f1c43187f90a5e146428b81512757165c4118750a6f301c482047198e3213fa7e9d3791fa54e9622a93849fab20043cf83229f9b1d44411859a9f8f1aac3774ddd88aa00b4014801d084e37740a08fcc9bbb00a400e814100ea01bc6ee8ddf08e63f1a6eec46708b237727e6c07500de37947ea845d1f994e56127919ea40311942388e7ca3b348048ec847d23b948062399200a7231174234846723d94e3670385d2a717119c234846324214e262f888a4a70f3a4c22c8e86a6e74e0c74751b58cfa1bfa889c45500ea01bc016801d22263a44753845b084e3a128a9c06f1d45440636f9100a227444c22e847500ea480a889d11326e5434623d91dca19f433c23190d0a22701d40398029003a4e1c8da9153028a0cac1249112a70f115423491ef270b00b400e8426a7073a0c22d8ea4a40311d490050ff8dca43fa8fdd1fb08f211ec90051fba3f611f48ff53799bbe11ec7ec5373a6e601d47eb5373a6e611a47f5537380de379a977c6ef0e2e218238dc71b0ddd46ce22d8e80a0cb16cc2ec4611a5de3932306c6110d6e183277fceff08fa119c8db4effa36611a48e2472f835e1cba775ceeb20ca06b477f4eeb835e06a477552b78db64ada902c3f7096138160e092049b7736ec6e78db7035637326ddcdbb1b7a06b47024dbb835e06a46dd472f81561cbc09e536980ea01c40378e0108c237e29b0c5ab0b954d5e17683eea69f01d49a7846308de3f1a9a7c07500de4cfe6ef84571bb94ce63ba80aaa66f1b641c786f4a1671b641c690b28bdf0fcc2f75331a6620c6a733c2450492399a461c8c321554cce17b82130b5642ac3678778a65b37b40ba8e1aa65305b46e5531d82c637d27bfcf7f030605ac0bb8f549eff4c747bf81711e994c760b2817d200d4bd611b874d02a94bbe1228e68a5d74a2418e52e382d605dc7ae52b780ea01cc33a8610a56711a482952a780ea01cc2348257229d38ae1288e2a9c3338541288e18a16f095c13390b6a2df0f1c1f6516b826e4c143ce87ff24dd3ece7d98dd704ae3e72887ce0d26094406039807107ae43fe1868372a1fb0bb411250f5849e092487e50f3843e40bc19650b380e601c4182836ea13716cc307509980e601c41e68368a12f48cc011823aa11f1c943ea84630872002403f50898ca2194c304508785220c341d6507d83a6152c0ad504b81da07140d6858726924e24825507787e6116421c4fc580a63f12839c059254d036e06d844ca0e313cc22650618b76197282ed0c5049e42fa828c3fb0975412e08a81ad033540de947823a833f161c0cf502d8382045c0aa50258a42404e20486c2a007047c0118309027d3fd616082369fdb071c0aa4fc581f60212326c4f10c9a10242604fa3907e1912409c83f102537060ad83728d571b1c36486cb0d5a1aac3838dc11e2e31ba6e0d3a923063f1478b8af11e2e0f1c61d83b51f46370440b4fc5a7520f3463c4fa39e2e0f1c6428c3b0cfa065c644921d18a92b6656c8fa3140a04dc58e4fa3826604e45404ad9945e2b6409a8bfa9f03029c4a94f6d8cea3d5e36d86fc893f127c95b84a29ea3015494d4f3d882614cc3fe8801105a1e7c2e8831f8d620c7a797c4131e4b16b42e54f1b8d561ab482e4f178dbe0f343804f138b66175a788c4cb0fd620ba786c5d90bae01948254ed58dca154a4dbc5ad20a219124c2c6610b6219124bec421084600ea4a9c1b5101a14c24a4c0212709251e02f80b69287027404d9100923b38f4897845d2261238e0c588e30dea1b4c47148eb846a09b2471c8e301aa00c411d86591206062c475893b13d223b44f948eb8e0e23aa476c37f046a44ea475c8e301aa00c411d818b13da24fc11a913b06fa22ca472c62113d9238e47186591206062c47289e90c4a189c4f986f912f9239631b88e3031618e431089ed0df225d2471c6db01aa00c411d86591206062c019802f0dea23944f9863b0c6225f447189de91cb1c1c0c586f501aa00c411d8659006600bc316863913c22604471c8850b660c5c30786c308921492465c5ad0b9a230e81b8830910b025c04d821f0565196632c888512b64acc32c888512b624741bf818b11c6025c45f8945014e3ce4312863b12a6250c45ec5090cea1a82442c659123a062c9918097005e007c04c86d7117e252444289470282232c4464885831648b232cc18b264622f432c86d7118623b491688b5012e00bc00f8099028223ac44288cb826a05342d092ea9187062c36b932311ca232c46188d304e648b4064802f003e026c2c18141110602140a68f51204a05f46f848c38dae232c064809d006600bc00f809b100a1b4c46786f70b0623240a0888311860214215814d08263d646fb817d205923960c588e5264626140cb922d005e007c0a085a11da926160c588e50dae027404d80991e1a09cc00389cd0da61bdc2c1809d0136201499180970066) (q (ReplayFast.packedGroup 6 0x50f617b837b0635404e2039012a877419430686a7274a4a7aa1cc0a7099d50de28486a0a86b029c1505433861a0f041d653e1a7c20a2aa18c05d016550be1a1827d111550b641788310f3e1ffc190942b8d6614c2a14c7ff0a65509e10990aaa84b1aec92b53e982724fa2a11c41524b950863708608a83f100427784c0a83b126402c84a0a7a74f4c380541b87620eac0ea81a0840f081c14847658eca217aa0cc6dd0d85505e36a8612a82b18a43158d1ca827210c4158f24a82349d41d1540f820e0212a06c83f10e1502e012822aa813148401d54078a6250163ff882ea7ff13c416c93fea80710241fd85d6840f081c0fc85d8a803065c42f53ff852200e426053fd8d7a1adc2a953fb83a64fe609181a0a7ef218c94487f9063a4fd6359852ca7e7102c2ee53bb878e4eea9f8c5b30daa18229f7d2390d8547ee29186c2909b47ec42652738a2e217c939852a8ecb1d9479b53e1859a4f82940ce9525024bfa9f6c83d1086192a9f5c41324bd37ae2d58deaa7d31e7c44553e7907a210a9f2c1cd01c54f8e7ea8532a7c30b6435153df83fe0b5414853bb8e061c0436d93baa757185446151f580ee47d28acc54922b1398e0e18e62a0d71b24835487f81ea21fa847c0f3211d42de0818088a0bb42dc82e48ed8c4a23b23afc1c90ebd0dc62728370a72313d49d55389822a4e228ebc04923ad43d612990f4a36711a48d951d9a72247620cfc1c5033d481e2729206a37b185c8de534981da4d228e8c2d123a1150628a8540a73b03b49ce4279858609e243cc0f710f121de26e887690eb072c43a486f80da21ba433c03f10cd4f1610093c489631354258487b808e21ea9eec1cf02b541f6091907ca7b71854855434f82460d3a428c0e710a14f6618383aaa7af0a2c16c82cd0d4d4f561d483eca7a71aec1d553d183ee08ea9e7c58324ed4f3609b926e9ff3084c7fc53cb878e1bfa985c61b26154f261678240a78f00d4010822a8e6b1cd40018013086d4f161a6823ea78707dc11f53c18d7e183a9dfc307075910f61f9843ca77b040405a53bb89e20b64328868a9feb07d47fa512180c2051a835c51520d6158c89053b98c52187466253b5882a468a835c5630a2a150a782c9ff13f615b45064e8f9d1e3c1483541818302372a9d9caa514f2105454353b1821a04242d353ad8c56187c31a8da8a757118c73c53a58dc616cc304524f8c6e188468c51fba3f6493a9c5c3b1054a4962426d1fb1d46213475251fba71647ea9c2c6390c6e344a9c1cd71082a351a9b4c6150c5618a468c51bb9a2646ec6865321892e3f12959c055245d4a9e55e8ac5082a2afa2dfc5bf0075484e1fc937089630fd426184b08f7b07fc3de5025804a40941828144a32b183430483670dc205828c9c2850559454e167823ca1770af407c869d244d37766f281711ebd224e23584c901da135c1f98893245241da4cfc7f109f5224e23584c9009603b42b2841b133e13ea3a3c08925360344297c025089500b6038802d0a5e1d1c449846708d24152449c07100de37fc2328e0090ff06bc85d47478b3e01c4037852f0e8e4da46fe4747805a14bc0388463256514be016889308ba118c23493a523d621fc2d2852f11260594016846908ba4e9408984550e8e434a449d3a510fe14bc016806f1126058c6ee48a188ae3a82449d3a510fe00b40378893116215fc44e853f1d0a116c753489390fe11543738585274a228443f855f0a5e044c016889722a6218c3fc889308ae135c87f853500de3a140e493ab10e5224e43f855f274a22848a988690fba225c241840f1125454e37786cb27520f3444450ff8a2e14aa868c1bb01ea1ce277fc0e926411d1e0dd80ef270a1d1c43991ee9de311748f54e8f835e06a4778487f805a21fc297816522e2227429f802d08d2119c909487f8a5e21fc01681690a7601d4038915290ff01bc01693a5270521ce0e4853f02a100b6747802d00ea21fc43991b708f616948d84e8f805a01d477f887f90e600b403a83e71d1e21fc8c9847d232921fe747802d00ea01cc868847d10fd434603a8073049e4542747c02d10e6169474750bb853602a2747c3e700ea01cc7479155049e4652747c47b254d39e6868846f08ea47fa439c02d10e601d403990bb04ae436243fc24f22a921ce016852f02ee21cc43f487d81de079a439c0d9005201d4297887303423baa439c0cb003a02ca016c07500de14bc737802d275a3a3c4398e1f10fa167c746487d80de01d40388df90376044c0b1815125a21dc4065801d01ee078c0d780b31b8921ee0d780e9015521ce03a806f275a3a3c0388df9022601cc03a806f1c8601c46fc80d900523a441f383e30b4a07247308e791d1a0aec07c833f09b221cc9768e0f10f621f487f9290a75b01bc03a80711bf205a42af91538aaa2272016c06f00ea454c746802d109a3a3a9c4c047035a04f29a7c7450eb900b603780750a5e01c46fc802d02c6168470f504b809e412a8a9c06f00ea01c46fc852f22a6387c0b1802d912e115403a806f005a00744498427081e39f2397c04701d21cba8a9c06f00ea01c46fc85a51d2214e47474e1d9c3a388c22b8e1e9bbb377470e85a523663a1a6eec06f08b637742d28e269bbb116c22b91528a5f14bc9d28ddd005200742cf8141269d4de622b8dfca36711848d9534f80de) (ReplayFast.packedGroup 6 0x56b61e883cf01c556ae3838c8aab530ad415982e705215656aca82f2a6e747649b955a78d721aec0965571aae2177aad2c17702c637caad1c6bf0d6e0db2ad0d2c10e41567e30186c2ab3b145c298559b8dc6183aaccc0630289565e2dc85d8ab034464752824922c14c76139829ca3f7442c79c829922d9386e7bf8e1b263a37628b3c79f10da1bba87cc66d0cad3cce37091fa9e570274ac04f159e2a459c799829922053c5678a829505363caa78acf15052e43e2acac2cd05a6195aac9cf0d13b146468c88950ab230b3414452979e264a5c832558f80b24a6aac6c1d302b54a5e0329297084d4d260259348ab1707e4147558987062f42ac3c307065d3776a1983e3277e0e4a0becddd02fa059c6ff51918b6a3c348c8558583aa4a423ddc0350f75549e6c095271b21560e03285d6ab030fec01d557f8d7e1762abec4bf0b6e0fec2ee5577aaee3e2c6f2816b1ebd55ee0898150aaf30bb415a5577aaea37fc0bb900caaeb058c0b28e24a3174524741824f23153d0e26f8f42aae70e4c9ab5571884e16dc2ec556f85da0ab41f6956d85ae0a4213dc64104f555ae20384baaad301c40eb812728120582ab3c2db04794b0e29f8e04a32316d44ec865b03f255628c4d2c306d13996732918908ba4642a35d50f28d6358a87ac04100fd397672e8e2d21ea43a2ab2c20f04d9558e10792feaac3049c361555f88c211ec737555d8dca47eaaadc5d90d7e0cb2aacc65b0ce60a22aa9c309061600ea72ed5531cb9555e700853f1d25555616e823caaa709641228e3caaa339dc8c0824f22753b5676a86e50d820daa72ed12521ea3972aa7c3170d851cd60368734849b0934134826504aa38ea08fc11f02421b0a8bfd17f224a095c72e4559824a15628bfc25104ce38f21e1c3c322fd5506aa085630ae22a2aaa6c2cd05e5551636983910ded2a46aa285630ae22a42aa1c56b150d550653f856b1a9d54feaa19540aa7b54fca9e856f0aca3402aa5cd77156615946c955498ada15cc53e5547aa8e158c2b88a16aa8f2e4c2b58a14aa8b35542b58a84aa87550c548856114cd550e2b7856519f955066aa8a850ad233c2a9fcd59151215a467a553d94d6158454a553b9c624f62a9ccb9f174a159450f5537a71a0c6aa8cd519104d37de81f8df708c640eaa9ac383149154ce30b8629184554c65da8215184954be1fc844eaa5b16b4322552b8c3236caa94c5090941549e2568d34aa4b218c37755238a36355aa90c5170a2a35faa8fc14d2061544620a9510aa3b04dc79e551b878e3b82a8cc51b0e2d504e1389412aa2f1b64a2055158daa510270bc4130c56385aa89c77927b554462098ce6a8e3145ca38550f8a2e146c6ac548187b252041d5550d90264872941c1f92505542e359947ea9f353e418d5509a4ce0fba2dfc6e10d8616f42df5507a63613eaa82c7c30e51504ea0994e8a6630bdc1bd9330a9d720a43fc8f6929d614b2a81c31b2a03383429854ff85ee0de4a2453b5a80a4ed213ec27d063953f693b882f29f7157c3ff90fea9f3381c8d154f78e76207c2cb54f585ee0de409b831ca9e70bdc368883ca9e316ac42a54ef8db253b61c686f4a9d704bc1048332a9d316b432354e7977e0df451254e58b621b3c33094e3846a17d2a70c4450aa9537e42f88130c89451603a9144a9bb00e429254db888a1a2aa6cc531280a3c92265c4ad0995535e411801aa9ab16ac5d854d398ba2a040a68d50a9a33ec422954cf882a43fca66d4050ba5532e20a8e16a9930b7481b54c78d9a145472954c5872249e2a61c5212831530695587d0a8bf0bdc107945ea97f1914a5ec65f288925de0168976a977108c2ed5449826e5122a5cc40b0bbd49b61e3926ca96f103c92f54b58cbe1bf2a59c6790a0a1a82a58c1f9290552be2d985daa95b1b747085497a92e1642a55c4cb29531fa43fe54a78a2e4872a52c0230072109a866c5b32199528e312863b19dd528636586c718bd527e171829ca93b18945f1488f805a223a47ec02d11f9526e18983aaa93312f42789444a92f0644a1254958b62198432354938d961b245e254918c6e18ec5f3548f8c6e1894611548d875a0ebc04d8312a917026404d83ae86270c4c18a803aa4db0ebc1d6809b0d7649b2a44c0e101a20bcaa12d4251c21521e1e383ea94df2a442568a6ea90b0ed43805483859a0a2a936c3c724da0ebca40c2d90dfd37061e0830d1b8151fe107831aa8b7183c30593bb89e6112a8fec3fb097d18d68fe86290c6a343a8fecdab0c5e346a8f4d3bb28b53a868f491fd08ba3a82a3ec4e928061302a3dc0a724d551e616786a2a8ef00dc012813ea8eb0ec41d682d7051551ce35f83aaa4d70bdc099837924d606ca388c2fd0e2151c628d8b9287670c341d95469878e51a43814e179c2e3c92797c4131e5e385e70b882ea8df1054a2c546d8a2e51ae28a8d80a8d313c425e5467882a49caa32c6bb0de9518e41087d6a8c310542098ce2a8bf0ddc18d500b882a402aa2ec53f1d8d516e1e393d29fdf3fbc2995459827250b48d15429a85220ba9f1c20908164f8aa2bc55f24ed515617b86cf0e2d514e358864492c700b44b1545185ee0c6aa27ce0706454cae99586a8a89b1b8c1b7544b826e27eaa24cfef2799511e37084490aa5511636986fca8870dd493c54418b061bcaa1fc05d016d))))) (q (q (q (ReplayFast.packedGroup 6 0x23b2b10c1cd2849587e17b86cf046a0ddca3f85f50f821e52b0ec21306ee0bdc465561b8c26585c1ad86c2ac330b6c950823b04020cb2b0bc2db206d58561e383e8ac274a3c16d835b0475584602d80b6ac1f19f489f560d843e4192b05c67d2889582636d867d0c15581e11a82ff06851846b0386111c69581eb03824f04924412b03d0f104b244aa807c1c103720714807560580ce01a40368df8a1f318a459c41b18a3606c282fc5bb21f13b96b028ee5035a417ab02c1af1dc9580e0d781a91dbd58066c68aad0aca35c2affc2db047557f616c8290abf713ac2285063849a397277ec4110b953ba677481ad03523bf2774cee9035e418a7b3cf671d7d3be677c8eb2abef4dc47bbc02501093dc67628f7703563e2a7b7cf6f03563e0a7b3cf8503563dc277ccf6703563de2772cef903523b92afad5f72be941be0d781ad20dd57e61078211183d2d96afc8bc9041e2d92afcc21304222d32afbc6250c6218dc6d355f5abea36bc3108da8abeb186c3168db28edf18cc6d741e981d206bc43d876f03d1238647080e2abe7093c7914df5849e40820c3d5f3030e05bc0b68e74830f57cc6fa81871bfd57ce0c2818302d640c2af8c241047a0d5c94755ef8e0e2b22af6c11702a157ae74885871d1557a67f284631fb1579e0b58f629fd73d8c7f5853f1fb157961028788a427121490955e3807e01faaf0c6cb0d92310aaefc0cd01be1442ad2c4ad1ee54ca60538a1e9ea70bfc1cf417982f24ca26ebcf532b4a375aaeecf4b02d63732994c1db1efe4ca470d55db9a6a053462b55d7807200dcaeb55d9941a1c1c50555d7862e0ffaaeac16302da3ae2904d20921051f363e68732877b041c1de55d380ae175c11555d183fe0b5411d558d82465632ae7c15f02ba03340108084ab9b13bc2008452ab970c141c58061065d199e2f2844128c6199aaa3c4e70cd5540e034806b068d4d661a3953900d24d629c0c11b02b94bae16e8240a52f075c0af4b8f826e4baa5c5c13911152e1617b837b289108b603293810459284e5098b910c4a18dc5c78b8a96bf135427e4a1394262e142c0929694274a5c509951716bd284e94b8a1328814a5e45e8b750c4e18cc5c592971711284e45e8b5317061454ae583750d6e1b545c5861b1712175c2ec840b0412540c09b8a12aa070bdca8148bdaa8e22f45c88637171f3db45c748bd917a572e4909546917b22f45c7863707222e4245ed54707222e4431d88bd16e9551e5c586250c4e2e449e78b74aa730d0c1a381c702a1206eaa395388337165c0cd92c1103557261c59286a76f0e2c9db546980ca3caa389c58720fd01461fa80510e2524d6328946912695686947823ea9a3010408a81a901de066cad0807ea78b4f1422994d100720d5c11f55c5839214e4abd507789c641daadcc4dd07ee10e2adac1150372066a3a1c0410e854d460e49350ab6314a420d4f5382ee05ac7a94ed19db636e412b8ed0a9f316d432b54d78cde1a8a9ffc66f0cad4d3611a85f88fb71fe43ed51a5867e4692966c21329f1485610993aaa3af1c9403f515d8b763c02861c65109814286077915ca11f44c4702c53f2271320e0b281631c4d31de17a871684fb0bdc13e834698db01c40378f6304ae372a629c829108242aca74820904e20ab261cc2ed0d452d9e16c8205210d2bbe302955490ff011c43f4a4589ae423a42dc16310b524d632893fe81d703ac8eb493382364f723d8c0950f6124c60e190c2925f01a4966470d837a1c3242dc1bb2af515a6237804500fd10de0b5908f08c6490c42d8017000a10da254c0911c090c0e02b928485cf0bac17380e2860356c463b90a1191629141808c6115de15c428b81350a5a1ffc4358707191252b4a4383c718da0dd43d486c90dde1894641430198c230e4ad8856918ee42846458a45126624bc2b88517126231b49d483b50b4e2bbc2be8c53026a20340ee8197189614b420787f7100249cc93887ab0ed6129c254858d073e06cc2cd830306020294a6b4931987214548508c8b148a15c42b495b1126a24c45778c53026a065c29688010ed606cc0538b670e0e3224350867905da4d341e883eca14315a452286d3242a157c2c1857f1896318463685151c223b84adc8aef18720ed41e88c7718a61fdc4008135032e068c20792710f561dac42f81b3073e131417a8f752142018c98455ab80c6496c0a052158ad256c42d351738da61bf416f8ee08ad3314c2b486dd242a322438391731915485649a95c50ad24ea4498850f2b5915a627a8a4518da56ac2848c4b2b6a15a433a8c8318c2103ca5b87fd0fba189c90a55c780aa0212ad5cc892b56322463684f5148a312c2b48c61081e52dc3fe87dd0c7201f424155aba79e56aaadad5b50e06143cae28935126256b2ae2c4ed0a0e56d6a2295b48d131b6c34486feab871a7c38155c1872e1c0aadfc139260956f60318426ab770c2c19755b98a56103c62955b382164beaad8d5b32b621c02934d28d24d24c12a40c6ff05b252041d78129034156de0f695acab6756ccad8c3e32b6156ce3698c8b03d607b449a89310e0656cc7c3c6791f0d56d664595b38e0e3222ad8caef148a076c1e38c392b621b743698c6d191615ac630880d18ed56c6498893503da56b424995b11911203628b81350a5a203494655b18b421bdcad555af8e02) (ReplayFast.packedGroup 6 0x2324470cf1327c641921cbc0270e0e0e5a456c8a30ae2266a1cbc027115a0e1c4d58571026e274428b852d10021e7c982888b12ae0e5c49d40db91c2212401380db0c6e245a446c83f28a5036e4248027013a00bc00f809b013204fc49f96511286036c9588387215a220c446889f112a22a40cb95a4928721241a240dbaca2007c0178849027e238401386e70192026c04c9233128637741f38e0b01b63e9c1338dd49287032400f9233005e212409f8dd912860f941338fae928702747dc809b1f5202647b5948b1f6a0e644a58945095a255249fc8e102c324fc0b089de927f1c1c013492d804e18c44c348f5803e00c411548e19206238478b865891c3522c1f288df8b461aa2424c193211657220c9c9ef004e1964481888502c218dc4ef41618c62009a06dc0270c6e23d206bc25704ce3e72046c299052e3e52013c08d01ae00cc013917b08965454229402781b63db478b80db1286035c06a80d3004e032401789f10326270c0b088df13ae21241da948b11c2596c496484991be146c49f8849078e256c0cb8f532cb649d42c8492d927e027404c895b0316065c9048ffa9093035c06a80d3004e032404c948b11c2256c0c58197212a0954840419393e6036c04684490c72260206dc08d01ae0354019845313da279c06d89ed0c362784481892c81b7023401989d713da007c018802f01b621240c9850913e2264c2d884ad0d420e5c32f895b1362537c0cb88de93cf27cc30a89e12ca21a2c8c149db813a026c83049cd8d761afc30444d1814e13424dec51b28a923962348e78811b2394046492b8b3e1aa2472d33711ca062c49088e2920f095c133826121cd09ae26e8906811b0234472895a811b064c4f8826b04d2098412b80d50062023478b823a832b558c9a0931c8327026cb2889e10c3618b44f6905f13e5023646f826b011a596c04e8097005e02648768f21210606b491e8fa0811b019c04e8097011a026c04c91331e3e41fc898911f01ce00fc0c9819509ba0fdc13a82770e1d19ae4a5827313990e36139894b095a2512135c66b266e19ac135838d125525d60d68ef4871b09ac4f6838d2ca227c401880d5047a19ac064801f01360264a19890312b623dc139923312e924ae99b884884d719ac1c680d5019202642d993a52b3608c449582e1137a0bcc44293372866419448d895b041222cc1c1826b261a4bfa4dec38d0cd619d49d2492b8cea3c2cb28809b072e382c99b89f113e6256c47b82e304e63942335c38d0cd624aa4bace570bd238e2496c01f013600c404c88e313de0ec4112957e9257238c472c3c72915212647289f28de33bac7b3466b81aa00c411d86db2135199e35d93c08b3b3ac42e48ebc871b3c2c1c64397813602641eb83b2871b0e5c49586f10cce54a42f4833701aa025c00f809b0062026493c838d047a08ac7148e391c1236fc0f982990b3a38fc91592d704f116761a9859d1bdd199e36f89db13da18cca2089748b0338ac714439792561bc406a80310486027404d83970b0238e472292c71c9e13741fb85e5058a19ac4ed89e710924d4c96d89e90c5610ea2c0c0d3013a00bc04d85e913b627b449685810a6a058431988a7029a37c46fd8e03058213741fb86410cd6518c85e45818bd2276c04e8033003e026c4de858112ea10ac22d862b1caa39fc74482c109ba0fdc3208666872f392c2f489db13da0e5c4de858126c50e5e2f4892d01a6027404b802f0a6a058431988a7029a36e46fd84dd07ee10ec96d87f10c5a09444f48df325d20e5c6fe80ed098a13f29b1c63312e9392e06a80310486392c9918dee9c97035401882430b3b392c04c8e090382027472283f709ba00cc00f853f0b0e167440e92db0872115422d84291c814b1e71c86411c9d405696d843a9c1f522cb22492b92561ea4707809b013249e41c783af0315383e70789e0925724ac93c89e11c1e18cca76898093df026c04c9014925724ac1c783c7031521be4379363033d23d647a89ef04e6255a495c9e1125619d4707c62d13e524ae06a8031258e1832378c09d0132383c378892b2bd6275ab2dc9d7095a264a495c6d50dea4cdc36a80d5013600c404c823b0c1e1afc1d8818a8de31bc4a94861b24f2035400f8031047a390c12582351c5e24ac1c6822aaa53186c4f054ed8066007c284842d09391bc64f686f113b618cc31689752a5227a2378c9db01aa034c017801f006218cc11e89751c86160412a824b02b626f44538e6f1c5e37e40a686f1045653b44965659807200dc18b56578a3612b4a7988430c894f569ea82b0acab16d401b82851e02594e40284f10975594604d809d10090bf615980ff016504c617e81310639593e920958700c20a1ab26c4151e490a9e15392deac970e0c544563fac7e300ab24c10326fd591e5108a3d027227dab22c9030cb154cea998c1b0c3a3072b21c11303920542b20c1f715dd58fe20a8bf4ac7b1ac418d47978f2e1e8a41dc71d1075201e3e78806a6cb4d94adc563b8b561de63bc85caab670f3c1e895b2ac731c1c51a563799e61c1c67a563589ae58ce91495b8a67303b4adc84c5267158c60798568ac5f2c9409b8ae0951b15c4546562d8a1a1aa2500ca2b140204e453e562b8b76195a143c285050e08a2a71c6cf29c558a63379444ac4f4bac9e486a2ac4b4c34ab256238726)) (q (ReplayFast.packedGroup 6 0x3aba704ce091d613b966db80cd2466015c758824b1d9139567648ee51d5e073c755919702e2395475c4ee58306061475c8ec51cab197c06e82571d663b9475583550476090472a82030a965082772c16b1d5e07444c74e8f8a7e10fa744c0131d6a11042f092a8886f36dc75d898f1d96098475896411d7e10dc763473584ce36da21bc0ef036e033406e84690a7e138c39a843705960af41618ec31d963adc75a869f1cff0a941794e79866e08ea72cc4f308a525e61a882691d71097e0ff95d104be00aa468c2bd05963adc765810d09da4d6a21ec1c713e500ae08282cf047a48cc3718eab0d263abc70c8ec9004a00f402b80590b3a25e41a88ebb087a3af47648ec308da1a4c75780f700d2041404485a7091e3afc26b83f300561f4496d87c713e6107475a88f3211212fa21ec0591d7a17843498eaf020a3b2419b83bd1d8a11c40b78089091a3afc29d88d1248a10f24bcc05712f23ac212fcec906aa3ae472c805704be3ac272cc10d2465395611d803502b9394608492469c9f1a442804e4b89aa0fd42594e458d223b2271fc25f1d911a4e7648e3f1d72097c3494e3f9d924dd4758825b07ce3ada71dc48d1eee48924a1ceb31d92256c4a18eb69c5b094475b4693a6ea3ac2334c5e105aa3ad41678eb705ba3b2c03482b7247e208433486931d9138ae16a8eb501260b3c75b82dd1d9601a415b80f909b61a5c4274011801e004497a4e29846e1d348164e259d96386e2738ec69c3306ec0de8eab06c23aea705cec901a2033406780c91c1236dc55a89a09c1309847644dfd824a55826f9c10d13d23b0a6f8c2db006a04a46f886c32aba1b841214df1806a0b6c2fe823c9bab11a47644dd189b2489a6e4cec3020e370e6db8dbf84ce3b226dcc1051d6e3b24128826504b63acc75c92c91d612d7e2f38ec8868b0d1475b4ab580de04140714a07872a4a424f9c09305864b724f6c2bb05823adc9af8eb493d3136476349e784d23b224f0c3ff21a9277675c83551d5500ae21d90bd0bc217a47658eb3005655524e3c0f908ae1fc445e869d1d91255e22b8ebd00b2255a4e1c5e91d9126ae26d8eca934b3ac44d0c25b1d6d08060118039040608044d08103020e169a4d0c48f1226112c06880849337138c763498d83923b1a4c3c02b04792606010924892f3097c75c497181f21a74280495f8912022a4adc2511d91255e22a929a92ab009c76447d79d5a071476347bd891202123c9d2a91d690dc612c8eb085cb135c036846104ce0994128825b1b6e3ae47598eb126ea4b247578ebb037a0b9485e801321750b963c9825b1d62099c6db82651d724dd475782511d664b2475d81bd0d2e03e415f82e50526135c03687d725b6208496e8371012618fc3de8eb48f27118434b80f909ae4e9c3c9494b87c63aea4a2cec91287092c92a8eb0927f17c41f984e5088124ee7cd9302925b0cb4943891780c20502473cee511cd244e2a485450d8524464888e25219205c48064911a65a05cc0c49006921f05cc0bf81851e99242e3728556920f241c4858abf026e2ad2485c133026a2d52483ca1513ea04e450748ffa33a3f2a479c8f31fb6131c76148f38992130c760415382d6054a477c3f3217923862798aef0c0a00e422948d3a70636a2468c1bb0a76054a467c4d708be1402466c02508992326032842c918b130c45e8641117f1fbc3f084b2917b130c5af48b9812e23d415948b581e611e428088a9a68e01fa27ed31b09f9229e00b84389147227c885913b049239da44fc89f04ae092c716489fa1d2098471e489b913643c41348e289137097412f8e4c91070ec40ea83aa9093281c58f813715b519ae33588491b8609446df484984ae099c78e466b9e6a57cc6e4424d849a45fcaa84611a0ba386471340d79f66035c6f4824f1f491606094929081af035c1288dd282f318440bc89070b0105e6308825b04c2092c71d41679efe386c0bc8dcf02ce37b21cbc46308ae3a1a1c6c10501150d16082808883273c3421241618b62226a06dc6cb2661035628a85630a59009e845884901b6009cb2880d5113d009e0138160827f145c09a852c804f0d140138903003e00c40c98229276d009e1a280d501b6009c017801f013604fc487889f0c2e417c4884345aca2035406d802f003e050444f89ef110a0d1446688ef0cd63bda1a2c0db01aa007c0178141113e27bc064809d01360d1444188bf118a234c45a84ad04e63eac8608177246639621a2c9ef01b6025c04c8ef7068a0e5c1c689a5131a25544798135014e065c756438d93de0e3425688bc913f242c45c88ff122612b41a248959d1e3dc21cbc0270136227c44a84ad115259441cb4345813a025c04c92931192419c0d78eec81ab009c06a83450c62233a1cbc8a320be185c4534345872e027404d935301aa0e5c06d8319003e00bc0a28097068a23244688033085a23842848917233a24b248bc09701323e247ba81ab1d8523864bc895f095a25c2468c0270c5e27744c384ad138d035601388d10c760352468c6eb004d0356013862501a9232604e809701324a4c7b940d58632036c00f802f028a0d141cb802701920e1491988c9012e02647b880d51342259c7898491090e19d4a1d40d5804e0e1418c8097003e00c404c80d51df2240c1258257044a374206ac0d50062238411e48c991a2) (q (ReplayFast.packedGroup 6 0x181e3a68ff48bfb054c7558009022200a4017802b01c6217455a80e502123b0c6db8eaf02d606ec0a7892f2486000c3928f1c8b3313847658605047912d616783ad806a39e20aad2d125e205549a28ff482af0cdc11f415382a6055c76582dd1d660b4c188c95b1d6d055e0a981571d6e0b3c75989451dd9055e0a980e1024e049401b803512b63acc1888ebf0582114c0ab823e8623048c756815312b63acc16d8ebb05aa3ad41cc831101ea024400483ad1b6e019c2728e710e750eb60a980cf14a90c4609187d6833f12d47594153833e3aec0a98eb312b63adc4a28db704a60b261f08eb8833f054c759806b02463ab404881250012044401a83b503860c441b383ad258a166426984f309e21cfc75f8ec71d821f942c3819f07ee0e6416484b68b33054c759802f096b3b241d9c02b04a2095c75b8ab51b6d0eb6188836702463ab40e181531d6601ac0488009005200bc015873b09a6038c76384d91d8604346e48eb686cf00a4017802b01ca10dc07184ed1d850c460918ead03860ed40a98eb3024a0024014802f006a00ac765831101ca10dc0718ec309d613a475f8ec71d8217c42c3836710961f8caa38877059318fc1648eb486cf10dc7618ec709d23b042c380bd26f90c4676581231d5a070c0a98eb300d602440048e1b0e764b7440f92db06ce14d41888ebf127e481c75e84552b1e37546db43118a6a048c7568ec710ea161c188436782463ab404880090386054c759806b1c364c1c41087151d8e2d7c1da81531d6604940918009006a00acaa3863f05923ad47fa833702bd0b261d6829082a7048c7568091024e04940048153066e0d9c1b083550d863aec75c81c3096a3afc03683b3018a16ec76582c927be139475a8599260e4e6491545998042039491989e71b6d12d60a98125024e0d9c36180350bfe08f2160c5ff0c0e1b0a060cec3021a041c39a8eb680130b0476580c10cfa002415b83b3806a08f2160c0c100120adc01a865f0b32002415b8035047603041628eb50ca60b2c75d865f0582002415b803506c6182411e42c185820c462ad8ec08583030400482b7006a1294160831107663aec1b084b50b331cf411e44b5806e181472c85231be204b21d9c3110182002401b82cb05863b2c75a86050c9e557472c42c180120adc0a9c0350475030600482b7006a08ec00480c11d960b1475a93df05960f5c75d40c180120adc0888035018213b427984f11d863afc7638ec10582090c19b831302a63aac29f9351248a56e20a9c03500120adc16082430246049c1b383611d762d9c0a9431388c6255c6db42c98622048c1b083ac85831a1c060c009056e00a401780350056038c06082911d6a0ae41618eb71d762ad46db8e0b1d923ac44bc929e818300bc15b8029001200dc01080350626030411e80c58bfa567a060c037072a002415b8111006a049c0958eab09823ab476080c10bc2181475f886f1d8d030612183d7210e0eca004c2b7006e0084014802f00563acc16382bb05823aec75b8eb50b322ad46db8fb306260ea4004938b04923ac2004cec71d660b0475a82c91d961944760863f058e3aec7d983a91d5a0e5415d8eb7005600bc15b8599156a36dc01491d11d5e27b476180c50182044401b8587033e1d743b187230fca208c25b84b50b2e00241fb919d0a6a3afc3dc93bb1d8a11547b84fb39d660aec75b802b005e0adc2cc82c71d7600a407182c11d6a00d417587888b333acc1648ecb09e23b0476382c11d6a0b1c75d80c501820adc08880350d060a441ca83a91d5a161c0cf8763104616624f6c2c91d9600ac27689ec9f5f1bec32786c29f571bf435b86549f530f8475b4f958056056a45fc4db09ea3b044798f950c820fd445f4dd1837e3742714c33d067e3ae442bc3e11d751e4e164853f0be238a2270c4db09ca13847618ebf1d82027442e415385863ad2002c1c700d210dc0b580051f521c7c39187cf2596054c0a78535001e005c7d08ecb11c23afc26b885713e617843c94fa9886e3c7678e807e800b071c0348437000600240028043029e3ac43a892d124c21f642f088571d7e18147658fa189b60b2c96e4e459d7e39142f28ec89c8b3afc1f984d708aa10ec96d87f11c8a21e27cec4551d8e13647cdc9711d913e5621b84f51d8223cc7bfc4d509f52556279802b05a6255455a4f7385a64bea7b8c0ef1ecf061403f427b858a09ea7a6c1070111092e12582511d621cc475b4f1d88f63b22785c16f1d893bde3fa84fa9deb3acc4a18eec886f03cc07b84369dcb3b947594eed9b6e3b9612b8ec89c7f115c848402b80563acc71f8ee49dd714dc7634e5584a23aca71fcec900562bbe12b8eb28a5f081414840f581ea03c421bceaf0d2636da11cc48f0a5e0212015c0cd01ba08e421b9097047210dc0158eab019a0d5475c923300ae38fc758423980563aac06680dd047236dc919802300ae08ec75883551c7e3ae211cc02b1d56073c75780dd03063ae4704835527a100ae06e8239066e00ac6db84371caa05ac03e8ecb1d5e38240e681f72416436c7638aef0bc23afc9a8853f09c6261e3a887d9087d08e606680dd0476008c0fb92331c1236da015c987019a08e40a58ec900563adc12d92e71d61261e06680dd130d10de7648db701ba098413482671d623ae475b93d106aa0d44755843707ce) (ReplayFast.packedGroup 6 0x3b24013802b020a4d6c4a28eb285ab13c41698ab4859300247ca427f80ae4a6a12ec4d708ae4bda11bc4d712ae3e6a0abceb7047a07dc12d8eb082ab05ac0c189dc82a74f249308eb102123abc0868ec3029f04ac12e8eb882570cdc1aa83511d56001475d404380863dc4757825902123ada094c5b50bb9030e1678019047502f64f38eb8803325e47644013837e47da008c10d1ee5002605e8ebf13363b1c01a80111d66053c16d8e7900223acc0a782db02a63aac0e480bd1d7e14fc00c8ead025604a40048111006a4d443a887d901864bb4049809500263ad47608441075217849ef82430ca60d8c36140c3806a030a0a7c0111d6600d40a7815501ea3adc16780c38186178411e41559d76055405e8ebf0222054c755814f26a21d443ec92d100223acc0e4853f00323ab40948069001200d497689f300263ad422082d50bc2090c36f836c82ab02f475f811102a63aac0a793510ea21f6496880111d66072429f80690012055497689f31d11055600c8ead025603d475b82cf2be21784061414f80223acc25a8eb701ea0cdc0a98eab039200d411f8669047500460a98eab00220cfc0ab8eba8023256c75b80bd1d7e053c76585f102aa054c75581c90a7e002408880c300224bb20abc95b1d6e054c755833d0591055605e8ebf02a63aac08882cd05a23ad475d833f0c0e4d420a7c95b1d6e054c75581c9017a3afc29f800902220b4c1b3815525da053c19f8eaf07ca3aea0aac0370126025475a80c11d81053e4ad8eb705a60d9c0a98eab039202f475f853f0012044439c92ed029e5752078c6512bf9030627890c28033030400c8ecb02a63aac04880bd1d7e0024014802f00560b4c1b380f101c62ad4084810d1b6e3abc761816b09ae4b0c76340f180323b2c0a98eab0382024405e8ebf00d2002426984f109da1cfc7608ec71d861f641fb853f062610e2060ceb701ea054c75581c10012024403480f10e7e208c76380bd1d7e054c755853f0382166a00cc0c11d660c4400c80bd1d7e030475981531d560b341688eb51d7607d419f87931d8d006605e8ebf01823acc2f881531d56006407a80c31c523ada00cc0c11d660c440a98eab01823acc7148018829f0cfc42b4019817a3afc27281531d560704004809100d21cfc3ec93070e2a030475985f1022224bc11b895b003207c475b843b1d62115403e87311b6d030e05e8ebf02a63aac0888029005e00ac072843701c63b0c2748ec70ebe3b02060c0350182030c07a91531d6d030e06080f1006a055c06140f1817a266c75f40c181823b22061c0bd1d7e054c755809103820444004945d25d903060c880bd1d7e054c014802f0056030c16e80f109a6135c06080e281e3054c05e819101860b741b38eab0382024475f80690012044439d9243075a4d4476340c3ab4e273430486bd025902f60618eb302a63aac0a7833f1d760cf475c8fa9017a093c6db40c3817a36dc0a78337006a45e439a40bd817a17840a7833702a63aac01a86931d5e06ec0788ebb067e3acc061823b091a38ac76140f1818602f4014802f0056111c6dc8ec901c60b4416d8e551d6d030e010929a817b054c7558111006e0554229844d0a6a155c761848b091a36dc8cb80f1018602f40a892af0c9d03c601b8155089a155c761848d1b6e054c7648eab005200bc0158ec7039209fc07280f101c63adc1678aee8aaf3b1c21b84f5006e055422681531d56072426c827f1b6e1a4c254c48f0b4d09fe01b8155089a1154229853502a63aac004811104fe054439c92430006475a13fc14f066e054c755817102d63ae4757827f1d660cfc4a5427f806a08fa0aac14f066e054c75580090222008401a80e101a2134c27784eb04863b1c7608ec31d66072404a8437067e0cf475d8eb902aa1ce413f808507c636dc0b58eae84ff3aac13f8eec82ab13ac761843702a63aac03484d31d8e072400484ef1d8202543ef871f029e00dc29a814d0a72113c7628487091e3af42b48db6829f054c75580690012044401b814f09a613bc27584f31d8e3b047618ecb0392025421b873f25da1fd429a85391d8a05542278455090e3af47648691117905560a78ec702a63aac26981c909d63b0c21b800909de3b0404a80690e7e1fd42798ecb01a2008422380851b6e3b2423d8e4e829f00840a785991d860554a078db682ab055475b85991d8600dc0a7844b0a4614d422681531d56155c76384a902d6169475744a981ea054c7558009049e3acc160860502523b2c75684e70951155e01b814f0896148c92581530aad05562cc8ec3005200bc0158155021a3dcc71245999d8e10dc01b814f089a178422585230a6a054c75580090222072426c92ed012200447568eb302520b020a7c14f1b6e17f475985990e6b36fc75b464f891612148cb8ec926763af22ccc0350056055416785988bfb3bb40a7c14f0ea21fd42468ec31f3a3adc0aa89551355053e0a98eab131a193c75d81531d560444014802f029e09fc6db816b1d5e3b248e885fc8c9f054c7558111038e053c13f8db7232e122c7618ec913d205542fec2671d6d09fe349848f1e163aba0aac1531d5601a40048111006e17f416982cf05a20b347658eb31d763ad40e3809302aa4b7421b8ec30c9e122c76485e71fea1c54246874f1b6e465c13f464f8896113429a85e11fda)))) (q (q (ReplayFast.packedGroup 6 0x8a21aac409097d0c7e4149289063e173212fc25f0ddd0d4620a92cc869b19bc37f434985da1aa21a2c67320510c4e20a85ca862316cca5d42e5ab964eda164c2710739097e12f86c90d961b148c186ff079a319a14ace070b9d097e12f86750d5509ee18293b7071657241f483eb06d601849314269879a4ea212fc6c70d963c5c63a41ff83fe04d409b8ade83ff2c8c0998c00833f067c58d813317f1067e09a813715ad00ae0158f351e320a547964187969604cc61541818d721b041b6417d85da0fa20bac1871221055e09c910f0a6505563a2813c82a7158ca11414f84e645f2095c2f7289103d6142865a819705f40ba81890301030e26c81cb0fbd02f616f91ce808704740d0402b805645a414c910480570a6c14b90fa803303dc9d7400fa37646f49b48d1e800b055c06880cf0192067c0218eaf000a055c06480f51b6e00ac00c8ebb057a234475b8ec3001e04ac05e401981ea00646db4043800a055c07a8db702123adc15d82bd1d663aec021825901863ac2002c14f1d6e03d46db824f1d66053c75b800501ea36dc0658370829f00146f98156819707dc0ab80cf01ea36dc11e873502ae033c015810d09c23b0c76584d70c0a3afa061c1f701ea36dc1a88eb904c6030c75b400581ea36dc002827b1d66006600c804381ea36dc9508e0880130c1c199400581ea36dc77280091d6e0014007c0f51b6e4a7c7044009800a03d46db8259049e002475881f71d6500260ab80cf01ea36dc127823b1d65001675d8157019603d46db800904f63acc0028093012a3ad476081ff001e3af4a348eb100863b0c086814e808700240498eb503fe02547608157019651a475880f51b6e010c0a7c2591d6d010e0ab80f51b6e04240a78eae801f00140078003066e010c75581c702ae039407a8db704be3adc08681091d863abc237816b254601fa002c33700863aac0e3815701ca03d46db806725ba4b440a980050e69054e0218eab02ae039407a8db700ce00240158ec3069204347578eb725b21c345038eac800b055c07a8db700863aac19b8109000a3aba021cef5008603d46db83550179010e13482c902ae03d46db80431d66054c37081548087055c13482c900863afc2a593b08087010c3e7815704d2043476182c90a6a03d46db846309ae270c21f415580861f3c0ab8269021a3b0c1648535019e03d46db81530bc240dc2a78ebf1be6455a021c15704d20b2407a8db704f63acc0a986e100863b142a3928f22f2055c13481091d5e09ec759876d01ca03d46db81551c32079a021c2c902ae03d46db826904f63acc0a986e10e3e0424757810d1d86039406580c9001211e40c280430ad23ac475e929f03ee0d7c4f0427b81ea3bb2134c0f50e6a36da132c3f90895055e0ab825f81ea370a0abceb702ae3b22125c2cd1cfd08de169914482af03d46db815700e62bba0abc0f51b6e055c12b826104d23acc7588eb9253e0d5c964870484034a3c11e4157804e00ac16980e30d0e03d46db825704c23acc9308eb081eb092c2f0826501ea097c75b40f584ca03d47658ec9004e01bc01581571d8613b4100415784ca092c2f081571d7e03d47658ec9004e01bc01584d708c20b9416e80e309e208dc76087f107ee4052132c24b0bc2055c75f80f51d963b24013806f0012033c08281071d6e3b0c26b846104f63acc301825b04ca3ac475c805727a207dc1a6803b018a27841f884071d7a10ec76092db138d09ee76480d1019e009c1d9424b9d92009c1258eb304f6033c06883b285cb256c759427b82ae3afc764824b1d6617a4716825f82ae3afc07a8ecb1d92009c037802b00220b547618ec1086e135c23083f708764b6c3f884fb233a094602c9232849703d476582dd2aaa482c0118eb124663b2408289a08403038c16e8e5481eb3b24013806f001203d42f085e70bca3acc75f92a91d6a092c761843709b61a441008eb100ae07dc905803b019e0fc41fc840104a23af476084551189080676480f50bca3afc2f38eb30bc2097c06782010479097e76480f50bc2179475f824b1d86179c75992a91d6a009c015825108aa122475e88bf09de4d6c4d04251810a42d4466424b820e38ea07ac94304be0e840ab8ebf09ca3b241258ec3252a3af422d83f308761f6403686931d5e4aa475a82c504f6386439f80f51d6e4984128427b9d924f249e189a484bf055c75f84e51d92092c76192951d7a116c1f9843b25b601b432f80270d263abc03780090056183412f805703ee00ec2de8609232a1b8c755929f2ba24a840dd8eb71d6a3aec07a89f284bf197c0ab860d1d92092c7618eb104a2097c4d042519d92092c76192951d6209440ab8ebf09ca3af422d83f308761f449728107004e00ac75a89a503e64d6c16784e90a0a3b04179829304f509461258f4d1d85092e0ab8ebf1d921184348843709ca092c1288ebd092a3b1446787f125b63bac21f425182ae3afc12586931d5e3914763424b9d920b941a241579d920c4406884eb09de3b0c76081571d6e092c223873101163af48ce94af0b3a11b466f424b86223b2427586930b4e123c12590b51d65055e18882e101a20384764825104b63acc7588157088e4dfa188cec9004e01bc00483111d6e094412d82651d663ac475c805703ee00ec1fc8403080a574c19282c10d8608fc37293c48623) (ReplayFast.packedGroup 6 0x38623eec61b266503663ee88b1135a157c06c807100de00a400e81a113a6509446d814112b2065c09a95dd1019172e2d5861b0b951f763ee917113813b962b2925c8fbb3c5c46d893d00e200a400e89ad1162050409a87dc9beb01cc0388df520553b6e30881af0cd53b5e26b84389d9750ac18e40b9817201fa764c1371eaa3edc29f8fbe9d8f15f48b84ec58ae215ac4ca4ec3882a2122760c56324b9392612c8e489d7f16ac30a85ca9b83069c09190af03a6370275ec4f10df9189e3138da90c663462313c6270c36344a1cbc3971d463bc48ff49cd8d7e1aec360860f2992273203dc06500f53aee16b852e872f4e441cb8e929d731b440a68231068d3ade94b8ee09d6b04d406a4eb3847e16e40fb85d890a313144284eb19d6206b40d58f889d6300140d48f029d5f434c85181a91fa118d631a8dad282a36d2756c09927c93aae79c81af21953a5e3c8931c8edf1dbc31893850c7634423b7ce970ede347a74bc62d27093a3e5f4870717cd0a1e9c782869cab395427f4987930e0542744d0c51e6a06ac84944e589ca10fa73fcdab1b2e35a4a538d3e9cf312b4a334e7189aa131427d8e55a63602b24a1c0911285393e16e823a8f6f14a4270419d838648ac1cc87b725820672725d04120a63b6c7fe8f6320ae412c8274927924e17c476b84c92091052e0a581bb201e07248364e4589b64d7271fd1212b32177271dc0f509e23c0271ac50f0d4938b6aab8ea69c570a141584e298ac6550a712c091261d160629c88d08027135407b801325790e9e0ea83a70b01386e94586ee9c330f1c1d54e0d837e07248084e0b80d201ac8114e0980b210b26f8c1ff141604e451a4a3f9be237cc5248563147d37ce2b2857118e137c651e8c590ad63192046c08d000937560e783ea9b93271c96795b897cb2f94217897c9b871054a1483129b7f1aec35f860a9b73146c0cb874c88ff158492f87db08fd36de109862d0c0d30a62789050984f18642d58efc87bb0f743444bcd8de6157c5e686f49843383493f4c15a2ce4c12605c6dd07f2456c2264bff8b62538a0b7c16f1b952f965f285d697e309c4b154be5931608842ef4bbd977a2b8c09c8c30945b02442c384df29ed067e0cf8a7f027228b25e6c37516bd2d9e0e893a896bf443c93f4aef95de58bc09a813318052bbe5448a0d027228da0c3c18715652b767c78c83202128ce6588afb02722f52503c2c70586447a4f6c0c704860b74a7c49e99c1a0c824f3c66f230514be35d86c10a5d278635f86bb0d8208149ef95fd0c150d6e35f86bb0c160d6c37f474b83721d2a327c1b90c9d27762718e8e919f03dc467439788c20e5a49fc24f127d271e26e92049387130c72549ab89ae38fa4d2c2a925050b5604e82d4934316ecb04499b81ce578a4c6c2ed055925e60b495c492b714dc83b4957835256d24aac6dd0925252e0808784928b1b9481243d987b25202181c06f060524c603689309287138c961493f85c247d2497c1692ae91f8e3f1953c922303f43c248ef80c24a123a5c0e90e9523460e095ec919b017c1fd8428909f116c47743718396213a16dc6b70d7e0dc2120c2db048121262d586170ac6212243bc62710ed231636e8701288e154c1e794da91871b3cb0348bf847a4984acb48bd85e258b2451c6d527e2426c83282dd27a12126424925c9137128c9a584a090ef1b4421a934c90970bfc93e47dd829a15947af46238b56538a240c481184e212c2cf8bf10fba21dc27b8be50b06188a43bcc1515ba2ffc5198143026a3f8c7ed85871eea4fec78b8f5d179a053460593a9295a21d60ea81a290df15aca8f484b8902309c93b86228fbb120461394990c471c1c61444818902188c93b8c2889032ffc519855f1eda30845f8884b17ca103c3118c290afe302ca5b84350ffa1f7403e86270901188e4258bf117ca3db461086230d8e3c5c5e68bff182a15b420790ff0ffe21ac42bc37f0ddd212e7b68c2114662ffc9e78c2915ba050c09a8f17072618941c48fc090934c5c3fe483b8c4e208e11a9154904304e4299481fa3120562403c20f042230723f2c67d0e791f8e3f185672a911f8e3f1856b0ae233a23f1ca5d0ac6297a215c06308551f5e11a814d068d1f3631094e48f27018c92d81448ec70be4190475f8426513c7fc436d86da0dbc16d82008ebb42e480d816b1c791d3e16d82428def0e4419686bb0ded1d36256950d0c891d0e2d583128e7f084ca67427b879a09ea39ad28f2aa91c5617f88548e1b012c20d87cd01551a4e10a8829251258f42e642559d2e196a123c255048d19ce20a86068cd306ec0f1465382f64422327c17729a118262d586cd0d69181e17c95368c0b56b49d446038db61a1c37e45fd8c2e230a2f8c9272079173e7d8844a8b3b008c01a81408b332f845ec841517b515a64248569026a04e45184569950604cc5fe45578cde44fa270c4e30a6e10e44038576896b1b6c380445389d212ea220c1150e8510ee26f914c84d702541354437882a5362204c1212811101e2d384eb0aa9101614296552835100eb03883b29c50ece08e81cd03410eb607e939e86e33ec42274367a05e0cca1b1d5530d85095645182551135003e00793ad06c618bc3118da686c74eb41b18dae848f228c44d8253048e38d21b1c5c7275a54aa14ac213052a0c8a1abc0350042)) (q (ReplayFast.packedGroup 6 0x20fc325827318722dea323c4ad0c8a210c78b883d05fe311a2a9cf6d1a2634343128d0d0aae311c676866f0aa6589c35082350b3e45821cdc5ad095a145c20a8e792846394c3fe839b281918d625689b68b9b19bc7d545539a26158c8c18cf8894f106464b8c91192a327c20a85531936129c20a88490c2e324c2c6c6dd0b95154e648866f2306324c42484a79eda326220cc553094e18d466e8c8f19ca338c4ae8cd919be16b42c6862d14b62bfc09a81df0abe48b41ba83910ebe2f620efc517026a536420c81970b5a49fc40687fd0fee20040ef81dd105a20fc93887ab0ed617342c881b3042212bc92682750c8d18d62a984a70d1e18d46758d091a0e16b45308b050c5a04d4a2b8dc28c6b1a3c2a984a70c6a1a642d6869b1602065c3a6851b22f633a23a6c74d243a197c40b927b227e1ed41da8f5318811f9641e82ff1e2e310234dc4ad082a49dc2af90ff0ffa20fca5e952c8d331a3c2a984a70c6a33c468d94610a2e18b45338699161604d429887fd0fee20b43d583130d623b8c1cf4699832e2c2a347c553094e18d46818ced1a1e1a3ca5388170f6a1a6432f927b227e0ed47a98c468d33529c40b87b50da6145c3a686b1290a0e7a347c197160d18d664d8c971922325464e862d082a12b4a5e89b6894f24dcb1b8553084a129c36d88c10c6a342468d876f0b9712b420a85ca8c6b23f400e8553084a129c46084150fca009c31a84ad0c0612f434c869b0d1e47848c391e52bbe00423f2c4150fca12b479289b70d2a3c423f2c7071a39172ea5a89b6894f003c2e588c1082a129c6848d1b1a3e345c2568849136e33fc32f9182894f23f44b784151d7e25ec85184a7034e41022e5cc9b192e325464e8c99095a105433089b68b1b337c6708517123d154e2a9858d10ea3b822c6c86f126e58dc2a9800f034e064421288c1082a41042c684151a12345c25393608b1b069c20a904112de10540c88ebf11fa129e41787ff104e49c428b885f21fe163429884a70a7207247e689788aa7154c35c87e50aa6235428985cb19be338448fd279266e0e4461f87dd17b1172e2a988d50a26172c6768cef24f24cdc1c88c410fba2f6a2e5c55311aa24f4289891f082a25ac68b92770abe172c295496b882a24f493b855f0a5649e43fe8375072220b475f8db717c5258e01a94dc927b325c4c18c9091ab21bc49b96370aa6003c21288c1082a1ae449e88d51a111ae635c92532ad5256634191828aa7154c4ac85bb0fca156c4bb49598aa61b4c4b18cdd191e336493c839114b625645ec49638aa6258c6488cf319da33bc93c8375266e0e446208bdb05fe48524b1c55312c610544b589731a1125ae2a98963082a26244b58d049313258c316855312c6260c20a842524ee428c2af819721fe1ff44168ebf1611260e20a8c95193a3264a7e8ebe92c7154c64b891f9a061b4c4b145538aa61b6c2dd867d0fca1bfc2ad961a8aa724dcb1b800f084a26242ad88c1082a428c48f898312f6154a4c4c00f084a230420a90a3127a34244c1cc9d032e2c3249ec93d11f925ee0cb8707161d25de36986c30cfa505cb09927a92e7345c93b855f21fe172e3fe882d0b9525be3838d188aa7105464f8c9910923afc649882f0dba53ec2a9496b9d7e20bc3ff927714c215fc7728cf692c753145f08a6312b304dc5e6494f8d0651124a0c6db236924f620a88d4926f339c3838ce4923f342447ec7071a1523c63838cf291ab47bc8f185872145230668987071a2122c6142947301e922ae05b894700ba04a2452ccf52a22344a44ec0a714b5225e33e915c911f1a1437f488982722bfa323c6db096a1bf41da865f073a1ac4323486f8cfa3d5a13cc3a903450126024829903e602a498a82788e37046c0ad43b79bfa056a119c45d228d060e7008183202105b60b8816d1c4d04ae10f955a81b30bfc11983b7068501d62b881351b8501ce0a0833280e304d47a7401d803a0dd493c909900e201cc49e4071803a0dd484c837f00e101ce1be88b080e30e24444406f88ba435a016c5151c2d00a605382a2803b00b409580d9118200744b5802911fa223c4b1802d170a45ac48f9101128100a609580d9005a0074383897b118225ac0388029123e01bc039886f111d01ce09588c1003a1612037c02d0052247c4b5888f0ad605342c2807300e201bc8108dff046a37d44b983e10f5100a61c59098803b04ac06c870700ea23044df88ab134e01cc0388029003a23540a081351e2e24dc0a68c6d1e9d192690b8f3080eb04ac06c88c1256e1c6c44b80750c4a272203ac50900de01d424e840b06924adc28d8625114a26744788ee50ffa1fdc41f927113121a8432f866f13c612b4324949704e6253a44bc12b01b214240378075093a102c46092b70e361b2444b86ef10c61fe4420925d133a265c4c186a10cbe19bc0b089a28e37225c284807500de26544dd89b30d8e127420590ff0c4a1c6a44bcec5113a158c44b48c19d8e04ac06c8707005a25ec7b694ad2752460c4b9896f12820ed41e6866f12c61b1c28b891f12ee0bfc2d886b50e3a581a095c12b0dae04ac37c888f12c600b44b5812b005200744ac90b3123e05340a0802d00e23d5409a88c092b3258c016896b00ea01c4014801d028a3b2447e412b805a0e3c1c8917b279e25ac4b1891f11fa04ac44748db860e) (q (ReplayFast.packedGroup 6 0x2576013881712ba175a636cc6d16e9323e2798b74847b08f4aaa947898db39643504c4ba8620ac2623ce751f7a05dc8644c3f84fe2fdeac785de951f189431d8a64951b30e41a4896702f90f7e36f83df0e0127a64f48a8d1aa1251e4a392df09452a0e5478d530ad62a0a547c5710ac62a3a5f2cd951b492f863fc8ec0840300e40128228830306041004bcd8c4a34f24f1c6310c76278a5c0c1eb07d5143633686a08a0b141428680e287ab102c92e43d387a60f540714b7bab1a4efa5bac4a1283a48ca585c3f927752c0e1568b0305612c1e9d886778a1e1aa2306c60d145215ac5fb460d8ac615c451544478cee111c3064a81823a06924f4c56b0ac62a022dfc515027227a429645218a4216fa39ec11d02811a06624837b17c516662cc8b008cff19fc34080e28aa7154c39e4b0585fe274e13989d2960701741154aff86f229aa531c8610ddd279613993ec9393065c28d89c893c7189468649d3895a146c0cb94110b212726a86907493830dfc1c48a3a937f1b6c70849bb832e48724dbc1cf02bd26ce2c38dc8935b0f9438049a787c649e24d1c3cd0cb2247a4cec0dd132f037c4cac68b0e05262e752817120a926261e6839292f7298c2b58cf8851b19f4146407b864a01ea19fd6590b9d006e00d83c71dc20cfa34cc61328950cfe19f8cf500360f1c4c487a919de1b1c67685ab295a25ec78b8ce90fc633ac5ed8c410d32146ca2a8860931358dc19fc01b295a0cfa4c1c59d0665230617888c0867f006c19f89831e2e25ec1c94983878e522cb0a948705e207ac460497b878e4efc2c2897b12fa07ac1f695c30b4d25f60d0804306ae00224bdcf3112ef168c1a4497392aa1812460c8d50e050cfe00d94ad0fc60cfa444c70719fd1666587856316050cfe460833f003652b43b784250b0a050c8f68fe9082a22242cc433f803652b41e38f170b0a1f8c9df834f12e6236c212876f2ba247b48b091d520aa105419f8c3e92e733e46238a63029a1dbc82a496f81fe02d200ec01d1d5923be00e88ee92d700745f24967803a56ca12ac01d04a9102600e84088b7f00742df4363803a0d8a1a2c01d0689181600e860492cb00749694961803a51a2008c01d002102f600e80bc92bb00744c5493d803a56ba49bc01d29350b9e00e82e6923f0074ad648fd803a56da46ac01d1f0d21d600e8f2a878700741e14857803a554a429c01d2a1120de00e948c902f00744be47d3803a1f4a3f2c01d21ed1ed600e91d08ebf0074933474d803a4882071c01d01c51d0600e921a8077007401d469b803a4862347c66f0df9192e41a94e28c8f210441a464187ae4ea2309c139026a28922fac5c1298517ce3ff80d48bc74ef405a80ff0d49154e39b8612894f16ac366951286a70d4c94b4419a016549220bc01d0db6180cad7440d860a173a1cec1f927fd0d3635d86bf06120d343c493fe86a30e1c1bd8a3a85af0a44afe82d70dfd0b2609f8135211909ee0cb813f13ca3d4a0f8c5e31ed101d636f827a8037106400d962900ea338c66e8c8f19b2337c0f89337187d07c628b81f11eda33820f8c2c90b5a186c25386cf03e2197c93d83b5073901d600d84192c52526403a8ceb192233b46789337003a12b4369896718820d44289851b19d225543028a5d019e0df481b85530c3608d489983912c3a2f6a1a8c4ad094e154a03ac01b083258a42f9933700ea10346838c4505fe49e41ba839106a22f7a206c4150d36103499b8c4a881b145c20684168be7340c64b8d0f0a2e12b47b68f171a1a311c253c5b1094d178e74b88308aa73db467744a785fe1b3c41e8843297d105e7b68d14881b16ac17f86cf28ae394a03acc950d36326a00dc419003633746478cd91eda01d21cec5ad107a1ebc1ce81f080eb0b2428b8cdf19ce33842d586170d8e01d467188530e2e07c43ff88610cbe44fc61f840d0df90e76320839c881b1aec36e8cdb0ac60354377812f06ea0dec1978bd885930bfc78b8c3e83e320f438b8843104e53a47b4827104e608244c68b7480eb339c67086c719be16ac28b8557187e0bfc41e87af0aae30fc17f866f27461bf41da86b705924ffa00dc419094e3db42a9801b19d6342c68285ab0c2e2c1403a8a608037154c34785e319e233d467786170d8e006c89f8c4105fe1d7c2d684ad107a1d04421882d0c9641d4855827116ee08244c6401b803a33c42d684ad12c2259c4b2865f0cf218d4a9684bd081a105c421882b106e42ac2f985f503e21f9428d851f19d2006c30287d905e210e427182452335178e28b86471a3a34642d6874d0f6a197c2f1913f1872313c5c082ff27ce41d23dac5ad095a54b44218f17189e0bfc367883c8e9b16b428b84151e4a172c41386c50dbe1c5c17f8c4e8c8f18c428b84150e9a18d4a6585cb0cbe158c36f86dd0c8e33ea3a6c4151a2a16ac36388490ef233f417f826918951a3e337868f0e9a1d7e28d918319d11d362ab8c4105fe33d467786170b5652843378741105a42ac61c821116ed1a6630b88568d1f155c20a85170d1e346462785ab05fe1b3c31387788d1f155c33786310a2e10543238c4905fe1b2c3bc85a90caa460c2528cfb0ac6519c0cb8b088c8f10542d586c710921de417f91831885154e6818ced0aa6343c3238f6d1a19191e25685171a2616c436386470cbe44fc62382ff0e82) (ReplayFast.packedGroup 6 0x2da41ff8c3b2b16029c139800506563c9a118c631143a1bb4118863b04fa284c68781351e2e009c3748c6f12ce17645db86b7170a49bc0a687f720d61e8462f4c6f942631bc687813504fa18ec78b8027043e086c05b8bb3176e029c5c28005029a0504195811b1da531be3128d4498bf05347088701076a212c1a085e9199d2ede2be918317564ea4462956929c11ba621182230bbd08c63188a1d0dd21bac376827d142618ec78b85b32c1a0c4468180b7046235cc5db8d490db604d405386c3000a04840a042318622583468183ff043602dc2d986db137e1b0c289869b086211242219239046234a45ce8cb11ac22c146ab4231826a001429687f70f42200c11880a7174605342a14a1d84fa284c31d8f17155e31bcb0683111a06180c4df8a79016e287452b80a704e60ffcac58a9d097a12b479443ff8b661b6c361802718960cb444f83fe948f0e24523478382be4a5c6ea463184fa284c31d80270dce1bb4afa8c5f1b4a39f47478c4b0db604d43c1889f0c62361493787f70f421c0470883b51096332244fc57d18f91e0e37395f50c061b6c0138da51e2e3844380893d07a258641e7891711fa0fbc17580ff156a1a9c4738783113d3a3e3188aa49d1b318c2b88a469cfb18c46b44da58c622cf2681c0271a050c4611183109a072734221885698fb4ea41f185a684fb09f4509948f142609f431d8f170e0e050c3738393179e300451a837f1be215c47de857d181a05347aa929709692f167608bc48c3b18dc63e44459b4a187487c427d8e0e09f4509863b1e2e1b9c0a184451a1e0e145b883931be22e2c3ce87ff01aa2e142be8fbd0ae231be3128aaa970b18946c544459e2e284c13e8d030c762c8c5788a0b1be20dec17b8571170a3fbc5958bab081615f4222849884fb1c1c78b83850dce0e4c0a1863b142631bc13e8b23141637c42b88b851f7a15f4595427d9e2e18ec50986e707260e1463786ab028639f454381ff11f61e7437587551f7a15f46ab814d031e095c13e4e7d9e2e18ec50986e707260e1463781431be22e2c3ce87ff01aa1bac7de927f0afa35fa637c14318c62bc45238df10ae23ef42be86db1c2231bc2f98c3a9c5338a46ab8571152536965a1861716792e062818b81175534de09c80d49a4b158c5954d038c76009c2858503123e312c2d18c99ab820fb263ec62516852dc678b8b7098bf3c5c3188c7e9897142c20b4be589da1bf25e6d5210a552eae9d48f3f23052e0628584492752460c2be80810aa92dfe6b485631b091b2636486cb18dd2dc63128c8496630bdc61d4b098d821aec81b8dbe95f31b2c3638c7c958f16c459c4a8f98962632509c0070c76236e1769366816b16c498c40078c76236ca598f171eda589c9b382e10a12009c45e8b8119321d7c1f3891f016a39f49ec893d0b4e12f435b85d90bae0824195840b0c4a157c54781a7000e2c7c6928cad1ada2e646ae80a7032e4432003cb09142643fc3fe878f000e2b1c0cb8b70800f0a8c14e8b3116fe029c003827315f12a3e2af81d90322284c5478c5e94272c2487f92730ffa1e3c5bf8a13095a2ec25bfc2a3166212b40538b409663328498e8d4296132a645988d3716122e9a4bacef92c0625d482c49838b6212b434048db9eda340c31d85091cfa236c4c194b30d520bc425e80b50c622f343128b39175636945f28b7e9cfb4f5c0fc89669a0718eca598c999e2e1b9c1c98b818a12009c35482f10ebe247c5c04c978e02124c635c3d111fa214a5bec6c718d52a3e6928cad1aba2e648138d6c93cb1afc184830b102e175a4c1c6310c4a3312039c039006e00941148072922f0e9c0ea8149065d0dc627383708d4f0cb41978357122d111e33a87a907a20f3c28286a707c21d7cb0c844692cf0c244c149478d460fa4354896707dd23c69de89468c77189431d468185fe279231dc63b11e2326c64b86811a062df405386eb2946341454782c90322065c9368c989a07278c10f85d90bbe1afc7e180632ae131ae36486cb18d52c260538e8e8d0323c4584868129452c264788d028d03189431d88f11e2e31243408b0917161e743ff86eb027249fc6824e1798960ab26ffc1391fdd34e636d86030d86112c4e64d3381fa0ac2118c6db1a6634e40a6851b0a8610c4380909b076a08c41a04dfd82020ac2472c8e5236639f42368e8c9a7b557c7398469236133c6080943096ff09cc0538f2891e33db44788d3d1eda2dfcb0694910c763c5c3758dfc96ff3db45bf88f18c7623c25bfc7071bfe18ec7b68d3d1c2e088c36d8ce51e2e31341bf8b7f161a02dc0538cf1065629a4747c135000933c6708958b19e23c9a70bd0651a7937fe3758f6d0c7634f478b86e71d1e37f62d98707189a2c341bd82f702723fbc20585d69beb575c2134dc9828600126cad0ff182d0f1606e83c52a7517ceadf81390be61e726a9c5670ada354269ecf6d0dce1dba68cc10b00393456b2994f89a271a0c25d4d11823e0502687c6251add343617381ed07d9341e2d9909b07f2516a681c63b293933de5f98481095a305a1ffd4af06660ffc91c4cf18c6e18ec68d8c9d04e62dfa676cfd527992ece3128bb299d3037406682f286e71adc1b94cdf870a28d266dc63b0dce493c3128d16993718946704c978c4a2c2264ac46908c2378a0ecc5a103b1324695495550cad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb437387e30b0a049c0f493b7295e08fcac041e9881a00b437387e3024e16147528223043e01d46d280b71e9207a44e091c506563fa43218a11113a27ea321c165176516f6908884d098a296a0f4d1ed1d4a4dcc2378737242248349b884eb098e00dc288814102163fa4871957703d1103601686e70b0a1f8c093801b081a4edc6d29055084a00b437387e3024e16144b38ea523da4dcc237873724224834afd937109d61b6c2de80250b9e344417a83071aa60cd47f4917d06ea05943218fc70e0e218c3558d54881b109400d8ea523da4dcc23792112bf613ac36d840d0b9e0c942888701021a4a841264d5590aa54845434d39ab920b9439e943298ab00dc0128140890722548c589fb13fe103c4fe40cb8e0e3152016c48306ea391c065832d066a1afc8b285850fc6291c03180550bb63c2c01640cb9c8e120c1ba85850fc6291c721812b0446355477a958b1e22032c4c58329028200dc090925b1a72113c9b98f19a49e347a69cc5b3219a34e2788ca6b1566287c52c8639029d390e24183751c86391c016848306ea291c3f185851e171dbc4c54a47948e0c14778402d8fc600b45354f03872e006a730c2a5296100b6559802d1511391ea2184829c87592495c4e419c8e390422b8e42846708cc2378463228508ce119914e9cbf010401f800491cb397c22b8e60872f23941cb4efd88de11748224ef9a3b24e1a0c5c38b13de062a739c3e30e0139b67398ef908f611b47364ef99cee11bc8d64ef59ea209fc19a4eeda53e45e41969003066934f669e8e772386118c8db4ee3a39a5112241c4830abe55143f14a5f82e6297a241d4c50b0a120c6808b0f19ea29ac09a88d910021d5c771838b1b4a313c0a68f5f031e1674195901704920964810917920553b8e2c28f1714d63404523951f189d36960af80cd01be07ac28885a6976f572445f86e3023d27c60a68c8089ef35640a68c64890727c4a6285851b4a0e2c5db84f71dda3b8c0a68b2d1a6a01f431c84829dc718e47714eed8c722eca771caf31d8e315a764d2970e0113de54a8a7b153e13dc20794b7095a52aa5dbc639176d00b654a802d154d2ede2c28a891ab22edc6324da593e253142c28639238927c6a62858515662d2c6c98d77026a236440087571b4a0e2c4f84da59aee2acc5a581351f7a3d446d249f1991a0534485c07d031d1be63e087f6881309cc5cf43419dc6063637c89f106820634204838b1d9110260c683410df227c477695c905ca0c142ce840912163bc6196832f00c248ba776c6f913e20d040c68ec9a3064ea45c088c507a2169c29181590bff538447e436f8bfe0dba0c6c6f91b222ac40c685651ae9063637c83411562364478b8c8b169235d40a689f1026a23644008757031a076c76485a70a06142c48f870307da0b4c34543418afa1be45a48eed0716322c6c886d1156205342af8db51aea23643fe87f710721e847648db1046a18841a383410d62263e1da898f29c53b264df8ec909693bb637c8d910abe2d245588d751e2e04d446c8c8b0fee20040a687a10eae06340ed83eb076a212ca438cd48df30e4437c4eeb98c208d46b64ee5882653349f54ee39dc63b945588d1d0ade35d2772c55f2a893b8ea628ed316922ac468e807d1b6a34745588d751a96120e27b84829da7347431c8db49d9333541da827b1b4139ce8e18e7308ea46aa3d3c77d0f4d11fe30f84f7081e11fa763c4f700fa120a762c1351d7f18543edc5ab1b85120e207813509061f6c2994d2f9a5e158c6914c59967a065c6cb456798b2159c6204df18ac637c275dc2dd0dfd3ab635785309d2f158c20c4e8f8136025c1594367a4fe43fc097840b06cd22e604d88b89cf74fa44184e75846a3c8a6f8c21f1be1391673d87029be337c492e4d538d7657f44a286fe92f7355c2b38cf2910b354c4bd4421843e2214879832d0842108c42b4df181aa102c09785dd0d7e3f0a6eac21328a1369603e8e749aab09f418392412b0e51d4111873c9a070bfc3eb4ccfa54257449ec4ca9895a3e8c3fe4c7796c249fc5b14c6f8e0e31fa62fcaaf026a2d1a605d265283107fe6f881ff150d2ede0a68bb28d33184c34c8ace976741540af93812b9e073c7f48ea502ee438a5c2c0a704e20a824f1cb6922b1268e1e389a28c4f278c31340f981f239125b8cc0b2a5d166e26c859a83cb03dc0f248fb86f223ea13cc1d504f12da636e915a928b0e9475d44038d9e100a496c037128909ae036826a917f0c1449643d981ba0f620cdc1c503350b3e16788be888305fc2204019837e00622cdc1bf0b352a0e541960083cb06fc0f24051812a014249bd48b126d2b268d691b708ae470a523d3812b76057250ec5ad0a2a31dca754a139426158c2b88a4e942729342b58ca88ddb47bc901845d1d4d1ba63838e288d37018c216463b8826104453646318a361c5230ecd55029a2a121edc3db096917c631b8bb287ff333c30b8cc8862349fc6bc41278e0e049a13ec21b12cd08c61bf8a46824f1bac318827d142618ec78b80270462282c5788b470c3a16ccb0683111a06312c36d8603162e02dc4df8ac907fe1b0c57d958b04361a6c1398b352ad6112422184ad165614948bb8f2922ea05340938487099217c2118c6310dda09f4509863b1e2e28741188c6319122dc409a960d0622340c62a80b7137e) (ReplayFast.packedGroup 6 0x4c4c97e4193a6f237e20b9c065085105c63838230829f053c89b81732035053e0c48171204103d607a85e70bd246e207ad1310bca44f2039d1c3235a132479c4007800e01cc7e280f504fe3d4404489672af20ccc00480cf0d7e0a249ff40f580e6001c13f8ef52b1e1d1c04493b712ce0e4409480cf020a041c2c287e300361dbc11d911901ea09148cf40f5a2a2452422b915e80e7001c07a94d701ea053c44e87e30b0a259c0038951276e0bb4039850d0c4e07a2039c96722f21f8c2c28072829f03d40c9814f07ce237a0a7c19301ea0cec0a786a907960fa20a7c193029e03d419d800705d2472c143905f04c616148e6869f109a0b720c9c00701ea0b643d483ef0d460fb42c287e3064a19b496486fb07564e3c31381928757019498442d9800e03d416c83e127450b768c8801a80e701cc00d42d981ea001c33782d8850f0a1c37a91c90d761adc32d8f0d0d4d0b6607a82ed000e098ca4391ca84c753e432b86bf0d4d03d600380f5276e259c13185850fc625443b781e884c703d444e412ba262118c89a40f5825603d40a780071a720a1c66785850fc60f9c1318ddd039a4e3c92d81a084c71dbc0c9d161272a3a920a7c007060e098a07ac12b060e001c14385850fc60b6419581932aee053c16e873701ea4e3c58589d881eb1f8c2c2876f2bb2438c7f481af1e92017420680f5016d0b76003812b060e0a1c16c858506561f8c0c9957722de16141f083ab04960434426814e85b3521c0954287860e0e44131d58700c2050408e95ab050e0ec20c9c35316f505d674288a11d2104ae003812b0436087c2da819305120b64ac9412ba98a04ac3f1817507ce0e2c2c280070ede006c752919f049e45849e195d127a216ec16e865d0e6e10949b9412b82ea001c131812b043616d42c9884b0325164e084959484c753143f18a4702ea16143b791c51d4a098c129919f22c20f9494f92612b4627020bad4c5000e05d41c5832b064a164c10d821f032656443c483ec83274e3c2da81928b271f8c2c2876f00363a948718fe90c8657640d78f4900ba26942de865b081b1adc2dd8593081916f639b88cd26e505d60ba83ef000e4e3c2da91cb0327064c40241758b7a291c0ba94c50fc61dbc75290e307de41540dd91c526263d2401f88ed06ae22fc94f825322c123b6149821d1dfe06ac0d790b10e7a3fa2425c78907d11ea61c883ee829f29a43838a6a805b08d44ba4007805a053c3d48fc52af2259c9db8ef51ea202241ba83910666002406682f1020616143f18359051e0fb444a8f15076a27d45658ab715822ae400386cb0dde4aec42547a9829e227447687a9248200241d98ddc8f5300b40a793b712ce1ea40bc802d029e4edc4b388ed128a1ea41f3955b13151ea611f95ff0f5125164c695fd187123b60a78967276e00b44298945060e49040048a8d11da05e2546c349231e55e24a2c02d029e4edc4b38853113a1f8c2c2956f051e2a344a2498b829e22744c5802c951b053c2ef85d90d7e16dcade83329317259c14787e30b0a25164a2801a92ef47b48f3847b1d0501ce34f842526e613ac2288dbf00e52516ac08633000e332c6d68baf154e09cc03e8e5a913b0e4444e48ed85d20f8414583aa90a745e4aff83ec8def1bdc7338e33049e440a37bd1291c9243ba114d5770905053e13f802d029e08a41f386f70d5101ce9b884eb08a23c4c03943cb8216214a114c6f7148e053c1e585a12a8a1f8c01686a90d420f94114822324c60da40c188ed109a313c51d8007131523b69dd91cd07f23c4a114c6a7061208a400d80252776213237bc5a3029d0f2e0a7897700590cf60f688d4829f00b437b86a9005a0cf40a7818b072216143f186f707da4b241a995770796143c429c50713450f2e1f68349043e085c10e8c3909da0f2cab6936f05610f2e1e1810107951bde0a783910b0a169c0a783e12b8600b21e5d3d5084a120a0a7c33d005a291c9ab816707de0facac3832f262625141d386bb0dea16143f18895141a28244fc89f5000e053a19ec02d065601841948a4726ae0fac0a086a7005e00dc1e592a10dee48b40ba87e32b563c4c227937306791bde93c858487970faca7783cb0b0a214c28385a6867b299453588ed14750cee4818a8c867343a478f8299223d060e0c18339234a40c219cc33d067240e20c1c33b228100b6016953f0dee3bd47a8827f0e8e02241c583910666259c4e681050b0a2ecc11f919f223209148b0416d82da060a119c2331c812a6e5578b47191235cc669827b1b3d1bde01685bd2a7e2a6c37b93b712ce2ecc0f4cea503d2446254dc02d2a7e16f4aa28bb31d4a2a6c1ba838b06560d047f4864314ed2a6eaa2898b15352ece0938ed29317291c4c591c495372ac453bc707155d27061c58bb6913b519419645bda98a1612157ca8515462a6ca678a7680eb4a7c95083e8805b01d47e2802d0dce1f8c2c28f5104fe4a6c044800912ce008406780cd020604141489291112a0abc78a95ee881b47b4752937308de57ec9084075805a1b9c3f18585081a09f403a81271d4a44649db81e984b2467c8bc958080eb07a4206802d0dce1f8c09385851d4a088c10f85d500ea3694ad5925b084e02dc0c990551fd20fe47a48e5f241a059407385bd1fd2044c18c95df0b460684871814b112a4ab20f4c40d04fa)) (q (ReplayFast.packedGroup 6 0x535c35095910072114a376ccb10a1a14b236bc5710a2e4bba33bd5e91bd119ae2af85550fc51976a3a828b00850ec61d88883008501be70e90cf08de01ba145c0dd0516220a321cd1d19ce12b46854611882a501c189460f9c52552a2f3c0e1048516f666b8b4b191a2acc6bb827b1b45143657d8cb1026a295a238c4711565085e10b850d1bd1164e8e695fb0d4115ce9bf87310ced15766658273175d15365418a3f0d9e4292204cd75081232ca17ec2fd055915262a4854d1ad5117635b845c8a9b103c2098d408a9310442098d2a89074ecc2998a8688e332340a68d92880f073c203445daab219521e1cf6927b636c21d3cab1141a2a5454f8a59154e29ec4e48a1e87172c946598b9f1a56358c27b80a7032e3b321c0c38b0e0e0e046b78d5718c635a46588d610b5642ac17f95188703548429687fd0ffe20b44358fc707220e0463f43918ba642ac20a8d4487171c1c1b7d3b315262aac543884915490d665928d63196634ac6dc8d58831306140c490ca82db2a0c0b6433b9ad249fc6cb42e59a9a36bc6d987db1aed05b66ce927f1ae1052e0b68e77219605ac81a406b8d76494a003c0070a6a01ac7e28ef504fe3d4494d958f01120e2c1c880090666008c010803d019a03940818105020e1b0435d86bf10a605641ac83ed056a579463e855d0ab61774495876f1c1600ac725814b06760b9412282bb222e41ec516911a85cb42fc4ba8f2305ca3bfa19dce89254e4632172d0bf02c63e9216cd04108ae411a129c5b1080502d633080b4843b4cf4426416797622e6c3ed8b8c80d701ac00381672b920b943728305117e3bc4291855d06de0db20b3c06b074e059c00382ed05e20b644b9416780d60cec03a824d00d6001c36b833b02ce087c3b78075043a4c4c175842509060fac1e19587122e11c400d845d025a39b42a5816d04a5120e2d185a1025a006a1e1c3c3005e05021e1c06b07d6001c238845d16d2247a0b3c06b02ce0e9e19d80750499059e241806b065e0c2c19d800726264a7c36b83c305a20e9c1f282f3019a05640b3825384a65762241c33b05b201ac003832900c2522435389452b564e3c5d544718a2213b48c1433b80d60cea129c25311cd0dbe1828d111de20dba22ec4251e05094e6dd825312e9101e9d095bb02b10f2e2db9070878b035c00d406b80d60f841e1d3a9000d098e870846321b1085e56e81772bcd04b6426936b01af1ea42c9847d08e211dc74040b7a6e647649008ef880d701ac425800680d7190c1958007064a062c1c8838b07da4a8403582230436087c05b88ff025a085c35483c3069e08bc01b925b097e31f42a5839704c6035c3358611134a227446f43c380d6085c35480070c860c94111818b043623fc09686dd17562da41fe855c849f0f2c70042178c8601ac00383250446062c10d88ff025a085c114d18309da2eaa10bc50f12e504b62da83fd2831040622e819280d7190c1f68007064a062c1c88425049e0f1410b83c30ede006c035865d072e164c2a4854512263ec42e286011ead01ae1c8818b07da093c1e28643042e0f0c3b7838b0656001c950801b084a0c9429a8cf1020204b42b985470a9615341a786ed0d860d54335861100fa03a40df8e691c9a384c74d82bb00d628b2096c9a52bb104063218cf107160e44195800707da4a840c5824f078a085c1e1801b0ede08741928101069e08bcab48037084a04b477c87810c02460a096cfe921c63a940bb84828203577c2038511020208a4291812d295a068a114d4ad04510f0e1e18348878b190c0038425064a0f14307801a8ae7035c450850c878b0fb43218357045e50fc127838b25420cac1928391045249641e2897c8453109400d9585045215cc7828dbb08e611f4757424f8c860cac003842507160fb4192818b0722093c10b821d0b7a1dbc00d85e70c1f167c1cb89e31225179e3d485e70c1e08bcab480370f024ff4a0c460fa46e1554a6187808bcf16ec29045bd884a0fb4950892b0d5230e4287866d068a50c4040862703aa259c00d424f8c860cac003842507160fb4950832507220d5c100943f045e25dc3b7898b0c1e006c4e0839720f2113406f81a11c9616f4aec89751d12093c6dd45bd8bce16f4641846f1bd127063218201000e0e2c1f692a106ae08bc2cf898a934b3b6c06b460f8dc216ec489860e9317101c4d0844d0aa9259e11485731e0a3abc2398dba8ae715cc4b3497792561a8c33690710aa90f0e2878507151e0f0cab649678ade22846dd8b24928b086c47fc5b30a41237e7518e871d4e384c8258e9a88bb117470e816311bd14867998521007522760bb89fa88bb059444e845c91db11bc231918491bf4cfc6f148cd91e623fc7e448a1914205940bb9001049e4012450c8a11efa093c7bc48a19bae05ac1278f4e88bb3e0c22e8f84913b05dc0b58f5908ba3d6a321c00712ce0e2c321884b87c64ea23d4c5930cbb1974239846b1d451976743847923d5190e42981788bcf3a8c97190e08b7b434c8898e868b2725dc2c9846d08de3a922c9ce9f08ea4842286cc831c0110a648f8c98881b08fc0bc43cba0a611bc82043ab8e6e47344ec433b865a1aec36082471dda585c1f4412b825638f216ec9271632329c5c88d3b04e6065c7f941939bee3bf40c942d993de1962143c37d1561098e0938f1883d3) (q (ReplayFast.packedGroup 6 0xe9c25f80712a1e00b40588a4705ba16b4aed861b095a33446438681176902c630d8db0805b0e9c038950f07162a3401682dd2bb6532c1c08a82805b0e2c0388a8d1b62352c1c094ce8053028400393c3041222f410d8223016248cc00388bd2966247c2e3868d08aa1424a1b93670ede226c32f95fd11aa0b841f384bd0abe1c040db86b70d8a175c2058817074600b4a36852b0ffa21643c7883f104a18f416380290b62394c32284ad18ae0bfc653402997722d240148d4a858f330c5d4931d1b4100b60fa950f21fe1ff43fb87090f1e49c439987bf0b120d3c016887112ea3bec42882c707764c7450f487195964c7457e4851826a25d477d8dbb000a3eb47f28fdf058e0eec1398850805b36c4645802d16911626ad38217032229ec90e8ab0874727c46ba41f598f636746618ba91b4208d413991228143001c1ba80a106ae08040ae8b7d04121424a1f839d024e12fc46481f5103628fc4f48a832a82284c54882ff0b5a42ac13988270f5620cc38b83a30b1221c20fac12716fa1bbc43188290ff207d4135851711d604fc1578f6914e62a845218a1913062942475c517024e1bbc43187f921fe20a495388df1ed22bdc5898b3913062baa473c5b10d01237e0938b3b08322c52135c26b1ed21e2ea6989271a4509ae1808d270c3a249a0fac1270dde218c41481f504d60abc54b964d14e109ae09386ef10c61fe441481f50f1604d4299840b04d51e2e5978419162109ae46688de83eb357c7b48d5a8143001c9e18209117a086c11192330162001c45e94b3123e2df41ba93670a121dbc17083e71182226c09384bd036e157c38086ef0d6e218c43485d70f161fe43be840b102e121c08880a103ea43fc5428a4d263a28520faca8b1d8229fa050c80f0ff2085c1a780a104da07d4a38826b21fe2afa135c13f17062db44dd8eea83eb2d8c11a8ba681431fe43c580a103ea43fc57388eb163d07d6599931d15e902863c589750de23bec6dd82c71cbe0a8c14e80a120de07d41358fde91bf348406a8d2c8f4f4e3c09346ed99ae368c5a584710c23065c7fe43c3827e04d43fe88df105a0f0a172ccb318ca35c46ac8a8f1ad502d619980b506ae06940ae95f5278608241978375287e0d041728a3f0c1e2a0c1c08a8914b22a54553946d151d0e06038838b2a1e15946c38b2d1a6a16ac09a861085cb0cbc1ba8333041202d4afa8357034a50fc1a0815d04021a3c1c58381138204d4172468f92f62a9a1c0d43f0a4a06949e1820906ea1e9c36283031ce6085a1a0ca7716fa1bbc383838110c60dbc4e0850d0ff2251409a81971a52239c5ce40b5865e0ccc9e1820906ea50fc376868f14160d0448989950346291c57d807107161e9c6f9856510362a0c59680b519792bee5068aad14b2292454f80b5143d1e9e1c587a7160a2bec3108bb4960b18845a24afb826a18840028a79814e351a523c6ad148e1b343678c70932b037406f83d1132901c60388d629417282c53bc7070c1d282e0938b7d0dde218c43087f9101e1e84383859112ba29dc54e84ad14f125764a28883027e2d1c2568b16910735cc2568d288ddb0cbc1ba8333287e088c10d800727861e2434291c91a2a201401b84a5202605740d2895d0df61b14376881b147e183c541870711060e2c2b28071165a34d465e8235032e029c76f46eda87e4f0c10486ed11060e2c3d3807119ae2d2c2388197026a3d2a441ca7b141a29645248a9f1106287a3d3c38b00e21e9c5b58bb516e62b2c5d28235029a065c7f847a794162cb457e8b4515e60b8c17f8235029a09b43d38346941704d409f82e3000a1ff4053877d1a8e23ac62b407198f636746c08b37046a053403846ed96fa1bbc43188610ff2203c3d087070b2316445438a9d14ae5004505459196fa25142c88d57027e2caa2c8c51b0dda16440cb8af11a062d0a4a2cd7f1ac23ad459a4789a9f21e24381468fa52e25121cec68f08ba1adc1ce48ed832e0b22472ce6511da23924cbd3bf132e010a46fcdaf0aba237a253caad1566129c54a45c598aa16742e240b585fe065c05a4adda8da14c255cc14d208122968b9868a8a9315244524a47948e3342555ccd1168a36346ce8c871a8e2c145da4a8f85fe129a2aec55d1b592a366a08dad19962cfc6408d99175e2c146c34a47968a36346ce8d4713a62ed24f8cd710b620d6232dc65b0caa1a148e449e39a2a0fec40249c99a26196a4e0cb3516462c5ca678b3c934b29646688ca71966332c57e8ec519ad19762ce865c933b148c605498b9dd23dbc002497b9492296417f874e92ef17448d185ab1b611d3e5248a7b155a2a5454486cf0b56145476e424384861d3c75d476f8b9a1a3c3b786b727fd259e0028dbd02ca3b3a4a2c99d02bd245e4f88d86922736d46a68c8d1b262eec5a58da3160a335a47fc6611b71239e0538ef291bf2a9c6b58d871b5a15946b58d991b5249fc8cc9494917f159453d48a197222ed45cf8ebf175d223e1448789111d22765c88acb176a3b145cf41d5834607543804883814e220a25cc4b90d061952441c1971dcd21ae68a878905121a14381484b811a3e4a02dc05b028117162e293ee88bb19bc22e868f0d4a1adcac893fe88bb1a3c229845c86230354188484992f6158c2b68cfe8fb735146c581531add1ea620a963a87ff4ee41ff476f8cde) (ReplayFast.packedGroup 6 0x2d400381d9024e2df410f842106ea07d4100816d147e1bbc43187f91be20d9c633416d84362a0caa0851702d9086e10f86ef10c621a43fc88391be20d9c6bd87cd1afd0806374870716fa049c37788610f42218c40787f91ac2220c2c841f5843e049c5be8a9106021bbc17f886310c21fe43d081f506ce37c46be41f59dd618741a341d99426049c5be81d903ea04641008707187508061bf86ef10c621a441c8201198a402c65042018b621f342868ca51b8633220faccaf198e328c6668ec3197107660938b7d043e10841ba86ef10c621a43fc883903b207d46f88367196907d66588c310f9a32b20ecccaf1be232e20b6c5b10e2a1c1c4318e291f8d05265798c8d18ae23fc63d412f8c3616b4629864a82331c1c65840b582da02d400388e3025e57d40a480d983b203646328c8715e6323462b8a3f1d8a292206cc07b28d60bfc06c8a830b561c5c3bc87f70232105429482c714f504660fa8a8881b30bfc03d946b12f607d408c837d01b1046669d8b191a8e37ac09f40d985fe105480587790a561e8c2d585af0fee540c06c8b451b1a36749388197026a1504164814d101a217c08c8595014a03a43d841f580f635c46ac84f70c1208d41be871d068d076603d8d6b167e36a46c38c81154e08d417f88d906fa245c3fb87a1068d052665e8cb314b215944d240b582da2df400388e3025e57d40ec80b5029228fc0f8c17103d307a420c80ca83d31c1c63141498dd20dfc17f86ef10c61fe40a487070fb65484a7841498e0e1fe43ed8d610292355a05ac8e3000e04bc63788e303b2001c097837f13d202d45be86ef10c21e8443187f905fe01ac0f4813f0e0e2a920f4cb3916521f5c50241d991c6001c097818b03b230c46198c371d8630ba0ecc37f11c6284c003812f16fa06de377870710c632c48058ca483171c1c664416d8052087c4a841678a720d1a0a4c5ab0c6104be9d1866f079e0f4428286a0816b1c1c6cb407b80f631c43668c8680f71b3c3688d8c80e32e7450e8ba280d71c1c6b44029825e196401483090d821aecad0806b051e02d40388c972bea07d4a878913151a0bd40c6807b0b5a291c5558a3f0143215414f407b805204bc03580b5151a0c2414786c10d765684afa8913031a07d40f880a080e300a4097806b016a2a3436086bb2b420c2c17a832702ba0e9c038950f0142062c03d854d104d02865cf8b91176a2ee430d85ca80f72a340c581b7042220bc41887ff0f2204fc050406b825e196400380290d8202d435d95a1069a01ac03d95f50616069400382f5064e0c940ae807102921bb4a8781670abe2a0c40d88f1070208442534167abea1d3c0b382111139059ea8782e52032533caed412f8052196405a86c10d7656840978167092605b4635870082db0c241478b7d05ea0dd4192826b024e1bbc431886110521fe40b681d905ba51c438b85ad29a90766108930b1ed20abc5a08d9b027e35b20b6c1d902da2e5a0ecc31103b2145c38b81e9027e2a8c2d88aa083d32b1c59d41d9952e04d4597416d9ab6348c58e8d511956274c6b3416782da04be5be8659000e00a436080b50d76568417a834d00d604bc03dc701127a0f3c1e888fd0a160fbc03d8ab50652091a03dc30b0d761b0419a807b04020c0c79d412fabea0dd4097870706de183c7e3886310521fe44a287db0b564c2c36b8b9c825f27a4383836f1a7e35a46cb8bad167a332405388ec816b196401489e5000d02865cf8409286a34aa014c02901421a9a03ac66f286d00a60148a81000e1964050832d043607a403a812f270231540b384bf016a142445e8947296631b448f81d90ebd02d60b68913016a0636003818d050e0c020b6c1711415059e2da87890cb6030468a414982922a9a050c0a100520cac9c08375025e001c0b685092c222a0462a859d0d3608fc22e85c5097e0a3c3628167074e2a341c582c70ffa20b40c58b73174a206c5dc8b9107362ea2163d26f15ba105469a418b8422062c4bb416782ce09ae40d8a3f13d22a0c5098a9104e6084411a90e482cf049c377886310521fe4163826b02ce31dc2d682dd28e249fc38a8b6c85bb2e1c20c8b9484d7084476c930b1ed209ac20a8d42858f0c443c5429f906a1f320f8d50f15f6084417182e5078607c457e416d8052028454095f5000e4e04097961118aa167434d823f02da1bb414f855f103628fc541849f05c608d4980912a853f1a3c450838b28da14b43fe882d02923b640c5d30b11a505b60149611014257d41ba812f15020d0453b8fc710c61fe4383848306762514108927f1739052659f8d991996245c30840a180524e040c5800718aa0b1c0a488bd0a122a0463686a9296602841f081d88293167411f8c55000e58449c08375025e26540a484bf1416063448980b5948e2bec1c580b5036e2b2a05ac0b5176a2dcc5d28ba9172216c447f40b5a8da2bec17180b504e60a7c3fe88d902da31c4a9388e6853f1e3c41f829f292a29e2163c59d18aa21aa101c23f2ba2080c9ff41b7966e2c645968afd168a2bcc5a4950f095a1b3447340b599a230f46618ca719aa08d425680a7224e25bc790402991c600a2058c8df1641028646a875f0d4500b65598621155900a61978333000e02d40508029005901c60388a9e805b0d5c0d2815d04024f0c1048509287e0e74464958b151a)))) (q (q (ReplayFast.packedGroup 6 0x33dc60b8c230a2e16c40b686ef10c6203c13d416d8ae228d206dc9510e0e0cac365820517161e7c43686ef0ae22abc4a88707065608140b686cb17161e7c43686ef0ae2157c09c879d0ffe03543ca927105fa0c2c06d9183118a0c4435e93f281b72e8ca908d8b041e16c406d430ba95e102c185832485fb15b467288491a1252b428b921d032e32720b6c2050d962e2c3cf886d0dde15c42b682fd02da346a17ec2050d962e2c3cf886d0dde15b4abe85710272086c196816d97161e7c17b816d0bba16a418586b482db102c211832505fa144ca90816d27510cb667285df0f2634242568fde86572d1c10d8adf05ee1b2c1028b350a2e41945a182350b621e1ca2a865f10c2460c6928fc6864f1c1c1c2837f179d0c9609c950117150c4617b8139171637fc3ce85710ffe14c4185c51715390c2611a820f014e3c22181d45f15850b961c983ee82db0f1c0b642dd872639720b6c6dd02d90b5e365916728bd0b2611a88610f4221a441c85f910ee10cc9ac42c784360abe1bf82a587120e14510429f8726091a14ec1eb06790a3e0f68344850f2b6c0538bee8503222c18e93f518c509f6a54943884f7525c38a8bd484d703b472a42318a461b742ac9418843f2b4c55f945f15cd086e3738008840b254409342019a56029c5cf41218cda50da070d4f913b20a240709050818b0e5c24e801a80c3258c9474043994e12b466140098086002418282050402018419581411de20484a2680c51ead081602180090dbe0c14100806106560504778812106d908069db800883eb223c14741e9805e00cc292418d8cfa53e205bd65102e102c654f84ad14f5010eae480088053006c05b878107890026014800913de02c2016c4ed0e05002601483071c320f1c0168009043e0a941f693750b4658841e3830724ae001c0d085a1006e25244df87031cb2126a004c02d00520f1c00480431e620eb4abc40438052002401683071c320a0414283c724ae010c1ed8996805b00a41839257040200b4030873c805b00a41838e19040207d4a5883c7005a4e8c1838e192762092a016c029060e386410081f529620f1c2af93a300520c1c70c820103ea52c492a958707ce0b841ba83c7096a495c85795d104e2092c066897d271e50fc104840b040a06340f4802d043600144b381631da1086e10d86211a9a029c5dd421b9a8e029c5da418d842e287c53d8a49155a06345064205840a17c414e878d0ff61c1c5e68d0e840b085c7e3870710c62a4c5f08a8683eb00a410083c707da58840f683c713de07d40b88702840300a41838009078e495c02183b301ba03341f6870305e619bc32e41f59c8a4f620f8c5bb0aa507a65828b4a83bf2afc55e8ac1296e2aea0dbcd411b3212b46d6418d814e39d20b8c6850d06038a0b6c20505ad03661e786888053001c01480d90892001c2be80b12646155206cc02911c602c60039183275215f416f83d10e82227c2d384070bfd01ee256814880e309c42528804805300a47b680b1005201c4b06807b02da05c406c862d0c1d05b6058807b005201c4437960d0db606dc06c818d03be05b430741df9a5622fc69a416d8b5a001c4378603097a51ac36d816d0b9610dc59b8135153d05b636d81d502d906de66a8cb31986329c2e58cca816302c4014807110de583403d817101b218b46d18b4b1aee36d46a681971cf105c666b862d199502c6014807110de180c25e807b28d602c406c8007031a06dca6581711aed06de6958d3b163226440ef8a7a82e316b436d81d528d6532c0b6c9b1164a358c1ac8c4b032e12b434a90a681b300a436d81d500e221bc30184bd2c1a01ec6d68b3f1b3235040cb84ad1d922a9c48b8ffa816351ac66a8cb3194e532cb068cca80f71ba4038802910de583409387070d9208c47e3886310521fe440780d9036e07a403d85ad1e4a1c549d995212a46251203dcd731b3e317c93f40718052001c32c8447005201ec32c8007189601c4058818d02da0ed40b881f12a9618b454641f18b7a18b46658d6b167e32046cc827b154d05c632c860311fa05c40ecc55f0b4d05c67ab946b0cbe2a341d385ad06b2532c6538b191322077c69d416d896a00a205ac1ed082d01c601486db016205b437f83b500f6049c38386c9046238a454d86ef10c6218441487f9016a05c47b4821100e105c66cb8aa5027e35a20b6c07b016200a432f81270cb2001c6258603096a0ed447e85a70abe05c47e388630e0e20a43fc880f10822a6c06c8f252a5a25749d940d99992316473f40b5824e2c8c59e8b2b143a2d1a058c0290cb212d400385b31896180c36d88fd0b4e09f42eb95ff0f72426a03dc86f005300a403d82ed26ce001a03dc0b1016a00a40c6816d00f657d406c4149930a191c3e6407b82da01ec003821f084209f41ba95a928d6027c0ec8149147e552c541862103e1052603d81f50b6208040a48c70840316c417f94b91ca507d65a28aad11da36720f8c2ff046a16c43c387150cc21e8c238834683b335c46bb8661074505b66688c3d15fa32f46598cd714b21f3437c88d8816300a405a800703b2049c5be816d016207d451f81f118dd07d6374837f024e1bbc431886910c21fe441c87a103ea1c1c3ed8da683eb16c44c788c28163049c5be8a9106020dfc05886ef10c61c1c3fc836f1ae63ad46c7416d8052) (ReplayFast.packedGroup 6 0x588c6d34311861635a49d485f31b090c2e1e8867d0d06238c975891f05ce05e407d82b48613013415286e700121c1c3818f5718fe1b9c6d382412c450bf61e394ad0606197c16b87071a7e31fc6c28d971b56595c2d889bf1b4d0b5e14293d2854b3c5c06a829f8dce0a1e481800918720a74ab940d59e2e035213dccbb0ac632c206ac27b0dce002406a81678426059a13dc6e704f6002406a82870422059a143c70716b509ee373800901aa013413d86ad0d961b1c5b282870602232c7b68bca84f7035413d82130dce00240b34287a746535c1f0910a84f73db43738009050e120413d80d5053e3dec41688690dde157c17e86e70012183214fc6e700122d4c14f82fd0abe10645aa429f8dce002414f42878dce002406a827b0cb219bc8c185e31eda0a7c9d183d129ae0f841f2875f050e141c43185a70abe1bba14fcb4d169e2d645ab8b5505fe16ac195427b8dce0c241e382a505ae25049e4948919d2522c004830305a62ad414f40d59e2e013413d820301aa1b9c00482d703161c1c5d68dab1a7e2cf463f880728be09cc053939685af0f1c936830919d2068401a8021006e520c49b427b9e2e3db4373804d054a09ec57c830b065a0c94188833313d20b5a199cba10be62e5a196c6e700120bf42af8ad918290c2e5b78c3506160b5c2af82fc84f7013437380d5054a00245e98bc905fe120460d85b115f22fec1958c0705fa15f41c9827a8657158c28a92ee854b00241e3948b1e2e0c2446080df07260a92184c0090726585206ac04d01aa080c195830904d20c2c3838b3d1b0a17cc6b44309865a19f48c18308865b0c249d483b50e0e2eb46648c7f1b4e083c17c879711850cae78b80d5009a080ca5683098e0e31fc5d68b7f05ad0c0e1e3870284071b9c0048707183903562ab866f2306178c18180d51eda0134185804d064a080c184432595d631742f98c68861301341888309171234bc16b4311958a2c74594856305ad0c2618885f3172e0c246b2431197420c246c1430b95ee32ac65b8563062103562ab86e7001219bc8c19493009a301c5fd85630dde218c3fc8ad901a90c0e1e393a285bf38ec25d42dd8822006a164c4150ba50a1e41482110d264c2c1438f0e854b383c1f581eb0ebd0a4616f83ec85035964809427b8286189c8858fc115b20844483423f8e0e07fa10fc0ed1ce1082e0b2900883bf04e476541c7823e38fa026cf170099059e1c9910a8263365460040db8e0e2fca026c0db009a086c15240db86fe013610d820501b64194acb823f038e52840268bc318a225440b3813105da55e414093770b421bda0b3c55f02ce0a442b3413196c2083c63086ef1c36218c6189289101e49b4a3f819118b61acc90e404d826201342af816701b504c606d804d12a2157cacb830a809b036c026957926ee4194acb821b05da08fc37382dc809b077c4a8820501b641940e394a10dde218c944821b043e01342ec88bd04f5013610286ef10c64a24a28888b009a0b5c5bb86ef10c64a2447d813105ee21843d0886910720b5c1058b99173623a416482350b62197c1a394550bee460c29e8b9283bf254410280db20ca071ca5086ef10d220e4acb823f04362ff4240823517fe197c181957926ee077a181cbeb15a62d542f180a71e45071e18185630ada157c4a881c701b6565c0b3855f0522310a181c0db20ca565c11f821b0dce0c0c176957926ee0b72188c13906490c0e18181c720ca0814a5c8310864b3c6c9fb86ee86230c4443186ef0d5a1b1c6ff8aec86234a243fc88210a56542c55b4303838e036c10d83030abe15b40b38bbe8607086c0e38bc101b6081410d906517961b1c37788630ff223e41818bbf117a177c4b9840b17890c0e20790ff178d0a06ab783c71e61077e17690650819071e10d81df01b6565c0e38ad112a2086c8328adb0d96081424082810dde218c43487f910720c0c5ff8acf0cbe103c92f918315a9071e4a882050436036c0ef959705021b2c37788630ff221a441c830310c21e843f3848120ca0c445ff865f038e1a84481850f0b46141c21441c797fe197c8c181c716a62d44a5b8b5686232fbc5f1840f0ad214ca0e3c2350b622ffc2fb865f00da460c0e3840b0bba1adc37f849313460bc471a41c7a4ba14ac2998bed17ba24143598519026a13441a383432a7213e40e392d11f410c0e24090650a12177c0b386a1081615f432f925d17fe3022140c21b0abe15b42b1816705222f720b3c5090bb222f435083490d6e0c440b341df92a21b2c06d90652b2e08fc10d820505021bbc4318869251220e418181df2306197c445931117fe15a20efc2050d961bbc431928917161fe4acb82d703be0bb4abc898d1f8a1bdc2cf85a10c921a92181c2050d961bbc431928917161fe428485df0692102c87f83028623142464742818502157c185c6e70fc60a46a5691830cf60bf4148898c85fb4ea48c194ad12aa196414e89a30a1e169a140c5090bb222f41a4827b8d6e52cc0b3c9a30e01036e10d82050e0e036c6318bcf15e2046609c86ab1d1a1bbc43192890ff20a0206dc70712a2086c10280db18023584441811920ca35ba08cc2f71ae61b2c11a85b10232355c28d816728aa298a08cd4ad23064ea408c865f076a100a0b3c51b10aa3d1c3d1816681b7086c38380db12a21204365820520ca)) (q (ReplayFast.packedGroup 6 0xc7c104826f02720c8c3ce87ff1a6e00b49d486dd076a3424708820684df05f468f8f1706f63132103d2f9193905f60be951b193905f678b8c4d000e2f9c3698a6906f20be41ca801b02fa1e543d082071a2e180c8bd833f005a3ae484d4207846a1b3c4618347076a05349d4802c82fb53d4679402d805a001c5ee402d805a3c5c621402d840e34040be8b79005a324c2118cfb0d9e0bdc2198235041e517c31287970f36386c1a3877d14be09ba103c25519f20ab467f817d16f200b464983370866108c67d94450cbe19bc33d92eb040e33f411a85b104e6065461f961f04ce38e2156c17d16f210cc21182df19f505f61568d0111120ab4680802d192610cc2118cfb05ee0cdc0be83b511861e5c06ac20901a905f6204817c855b00b412a8cf912da3b841e883cf055a100c67f82ed288a0bf446a4403884633ec1568cfd0b6200b477083b5192610cc330862108050bf635482071bf90ab60168ee107a20ed412a8cf919260bdc219842319f6230c3d192890f5a0c6c992820904e253e415682eb016d0a1606682fc805b0f1c142802d11110b7e31082e3046a5894a2f410b872605f2016c3c712da00b47988c390692588408588d4805b0f1c219842319f62de411a945f0f361df401682e12aca1894142cee11a0100b61e394d70d521a8c1f6926d005a19ec68c42558b8e006a0fec28505da26347158b03278e0a1c02e81fd05be0952211c423003510be171819488473c5c2178b791eda33fc2238d01000e2f741078c4328be1e6c3c7949f04e224841ba86d50de60b8c2d984230d0e19f467e8195192638644e693bb0f724a642ed44479eda2222217cf6d19fe16cc21185d7085e1c1c68086d51c9e341a222c213293e1e343cc882b28fe1ac47fc41f1ac5657440f844239eda108a219cf1706ee310a211ccff288a1c1c6804195841e065220cc4630819105e26b8500881b397c03f426384c6389a204c0070725101e9d19403098213c438143db81fa50c20a0c1412b310f5e2a5815c878b019402f95a88787367411a8c7a877741c43c086a0867f0cfc22543b1899248a412e43a789aa130c91843a3812624921ced2cb0f9e14fc27188a710e50e6e4b181fa87230744770416faaee243c0b7892f02f637b20b7c90f02de373a145c28b034251d21c5c24125d649ea1c4c235029a3d3a1c3c451089e03447bb438580ce01b47374381a39a1bf21b8d13109c644e21a6c34d07120e14443436f914a51121b6c98b0de2115c75890691d623bbc7ba4369aace555493d41759d4205d4231846f23b50d9e6998e1686af1c1c1ab427da96e103c13e4181876e06021acc43508fd0d5e1c28c1c83ef07dc648434d92360e0c45943459ae204e45a2434387062aca0c0c6d903020da2046c005011a0a6c7d343418422084c507433da76a0cca198c61905b90c9e615861518490c0e2b094c685bb14542b08f2e85930c341eb8e9c82830504198429f8712337a147c28f1fee072484e428f8382071481942878072502a10dc22701a9080e1e382d683173f1c6008c1710c6145c3fc81ff0a59032e2e380ca82a707ac14740cb8436032a08cc0370341036eac3964f060e0ec2065c0cb024e046418f86e701b621bc92840db8c5e185c09382271872236c3368ce08197036c08c81530316080c18f820901960bdc38388cb1a91062e437815301b604640c5820386f6032a0c5c31f0412032c17b85fd0e0e351206dc11901b6054e18f86e7050e089a08cc18b0232048618f86e7044e0a1c1934119824204640a941df85f22cc208cc31f04121c1c113829f0d56077c101811905ee5144465879b0f3e20b443685d30dde10546b9867d112e0c0a08cc11918c5080e6b78c851cf60e420efc7070bfa42ac17b882f1062318c3ff879f082a077a0a9c31f044e1c1c14f86ab040504860908127065a21bc2224121867a04841bd838713ed048618f82090242054c17b945111961e6c590882d0591048618f820902a60bdc2fe94510e0e1e6c41685d3082a0b7458f81211645054e57384150c0e174c571882f295a1ffc0a98ae8867b0cf4314832d15bd0cf6566837f159a1b2c19e848115a63a5c56b858d15a90cf656686cb15a63a5c3838ad513ce2b7a19dc2ed23250cd61ef86df02e21bf2199c4150a610cb60b38126863f3c5c18f423184620562195c23f1f790c9600f80e2863f0b1c06a42dd8b8e0b72188c61b0c450c2e1bb8dd48613170425c42fd81923432174c1c514590a96165837084f703dc6e842538a122e0206ac04d01aa062e373812702ce21bcafa41678b9a535c33782e905e21a844b283d12745035678b82a50316059c129870701aa084c373800905fa218c7e38e8d2c3a35cc6a4867319a5035606a82a50316059c129870704261b9c00482fd10c63f1c181867d06164ea413d82f925fe17f43ce87ff0fb50c0e8c18703076a09ec17c92ff0bfa1e543ce87ab0ffe4c945f887da85fb084c944831f25fe37545de425383160a9437380090e0e1aac5f982038dce0024600816d0831059e0c582a501aa1b9c00483c7295a0b5c181865f02ce1b9c00484810e0e16b46068c1719ee146c3228813292d062e15280d50dce0024026820305fa0c2432f87070316277c59e8c7f062236ac19283b507a2094c6d3860311fa0b9c1724325896a31fc373800925d6) (q (ReplayFast.packedGroup 6 0x10ce89c81bf011e043489a84d9074a039421984638fbe1fb423184fa8867076c1d2810d00ce38f425489690a96169a1d2c10d226a0e9489b840788ee44ea1d2c455021a44d40688407227611ec2368e3d225e041407d810307f21ee48928f1f217211342a5854522721a740df901b00d211c415e82bf057244b489e911f0c020e942194471821a44d426c808f01ca1c64231c4c5088f156c89944338572447c33e89e0884706bc95a885a880f11540869135025644c422b958f225d0f6e89283cb927e38f21d0ce3d226211a489d434d88ea44ea1a2c47d22750ace29b9138821b041c71e810d05650cce1d4911e815b02b414b91d3223d0c9638d8f9e862b06fc89c42b3927e4492151c87b1f3d0a8685c8e3d0eba05dc3bb8f9e8447381c97f41219e2e048210ec6d50dc216120dac0b70d1501c6adf879524e21eac42f80711d29042e35b86fc800b06d466883c7000a08740048f170215087611181b519a200146a3827d1b6208743ca9271295a36746c684ad0a36525a10ecb450012309478b821d190d09f68f488b0844706d41e38cd0843b23ec55641b5801230945a28d471b3a35c41a28197036a4c0c3d787b30ff61da440a959d0366131c42f41b58012309478b8c87076a4ea410e4005801200146d495311e2e321c61282f71ae20d149c18321285a1e742e881b18ffe3ab2002c009184a2d145da81b11b6216d40da8d4711560d1405380051c7e0c5408e9256836b36745a28f17190e00246128bb519a2065c11141b1976a0acc6c68b451b3a00246128f17190e27ac1d08d471ae20d1405384ad04fa517c107879b0f2a1e743c787e924e21da415182a1099a06c40da82b905c609ea159cb451e2e321c0048c25155a36745da8d47014e49ac0cb94ad19a1088e6a3947b155908766c694ff1559054e56c80cb15dd04b693b80090065035e2d38455025a42dc06b412d88aa169c0969065216e08742ef412d806611542d39649044604b206bc455084a035a039cf39238639dc8e38073007e1364135403380660c9415985a702a60c7c1ed8225069a0e1c0a18332870f13c432684bb0bae0a1a1a6cb072656054c37382250b4e0e1c04e855b09e20d3425e4387960e4cac0a986e7044a169c1e58387004e0d3409343cb80660c94112801b1e260f2c2eb4387960e4cac0198153063e1b9c11285a7070e4e3c47a834c870f169c1128153063e59241ed8325056600cc3468143000a3f444668fdf1fca37a42118fd919ba338c2578893116900ce19282b30b4e054c18f83db044a5924373868d0f2601946148427000a00cc1fc932b160e0ccc1a681271fb23f7c7f28de90846135c26288b50ae233621a6c671248e19aa199c0051fc23fa47ee8127098a19b464d43258b4e08940a9831f2c920c94032812c864b169c0a98225063e592406b42b3844a09be1378acf0c262f6a137c699160204cc52e4153869a0acc10482250b4e09bc2e38549064a0ccc4c98b191a5651640a98d4a86670c94112826f0b8e1524159820915de0cca19dcaf302723192199c33b070e0ccc357942d0ba10e1e67a838710621e7c1908f1705ee31921c3d1a3184e35d43368d7086771ff4400882d0f3e4132192c26f056608241128c1917ea300c5f48aef0a2e0ccc19e87fd090220b43368c27184909be15982250b4e076c1378c1f15c230645fa8c0317d2145c2078aef1f020e1c5ae426f85660824112832515de0acc10482250b4e076c2198225088e0acc10485a703b60cec6738b0f028609bc191879d0ed206d404f84c911e63eec1f1840686770894223845d0566103c19d880124fe15bc53d445d9ac634ec2078d0a888f0acc11284471ac62cdc685813906762004299856f153d111e15982250b4e2bbc10481db06762004ace8433964a33d4b2583230f3a1da40da8201070f0884b24812c867708243cf832306423c5c17b9534864b152459f8d991ad6145c09c853110021e7c1908f1705ee3202159c2250b4e076c32f8325069a15241c38b3f1a82307c6cc8d6b0a2e04e44a985311f02027c3fe8801175e0acc41f876b04e24a3490f8ccb067636b21c3c5a7044a0c941a6801b0a92197c1c3891b18322fd4319863502a612021c3c225064a0d342a4842502862bbc1098f96869b169c35483e724590c96821822520ca197c35489510bbe1764205838d267a16a49fe884d28d62fa46738b0f19ea342c68e8139195214c2112c5a7044a0d349b382d309464ec40f5832524650d362798498844b08940688c8e844b4d9c2d38911044a0c7c16993b116ea0fe491d81eb01c61f4c1f388db004e0d348fd88f6844b169c9b393b1070e019492a84a105a613cc0f580e311b600c41124423807e011c6f44403a38646fc8e0821f1e710e1e9b3925509450b661fa84c708765414055424f849e0e1c16c9052870f116c230903e849f411c822846d2075057619b814d08aa100c1c3952f089e57ec01b815d049d100e82389b72702573c86c8fd902ee3a4a193c327183d0236046884a87073c5c065437981264d52131c26306f211a42308e2286f3435c23d8e1e86a3199425942fd991a032c63f419b8b0e066a156c2ad2bf2084c5ae42adabf22eba139c70702f909be78b83511e2e2bfc6274207800e3c5ca73837707063c5c51d417d961a05f4103800917cd081e679817d1a3e) (ReplayFast.packedGroup 6 0x5643bb80211f3e02a42a5913702fe1ef471e40a99e3e012485c81cf1e2e1ddc7cf8047069e41fc0d6805702b20304010853501da13d4000913100da02a4899933908aa021409540a9809242e40e787771f3e011c1a7907f035a05640888037004200d40a0912d0386398c88f82cd106e02a20a0c1cf02b200bc3da86dd1d79043616984f1248d042623d913a81fb0a4c10f405780020054897825107b5012e07684fd01550056000801508aa11bc0448e3c802b3c7c0258057018238f426480fd0526005439987f5246103f602490b907ca44b40608e3d00ce1324076808f000248c43f680fd05e60adc08440fd81da023c27a80fd227a0b2c084c0c3227103f62d0812c80af0f6c025cf1f01fa008402b805521d23e7c89d85c901d6132402580c10212043489887c9091e107c2949136821b1324076899e82131324025804921720fcc20e87c50f9e44e44d5853f0a6a03fe9ee901a8183136489c40498002012471e80c12036058c9798f9e81fb000491940f989921c32060d13b0182012471e80fd01f20ef489a40fd809238f4000913702f621147cf40f981ee563429a81d320fa41cc898912f22720dc422d89ab25b61fc44b8887909f6449434884c3227a0b5489940c1809238f400080c11f3e05ec07c913681f7000407cca5520e644bc83f8f9f022a06a40dc8091227203ac22a8497091e44d489d913106e203dc03680af1e3e03e40ad81d7225a42ec7319125054e447a07cc1a90a6a26ac3ea877303c903ae00080888183012471e800110890126024807703b605dc7cf875d1de2050a024c07703b6061489b9139037e05dc7cf875d023603bc03386c10d761afc0758f1f011e00fc07d833706ba0c341878305225a566489780fd009244c41b880f90182069c83f40c1807e44e40df80ef03560b64060913281f3037415b83b725ba14d496d9090818302740c8912d007e44e403380f90152447c50380c08153023c14480f1052644f405482cb25c1012608d854b02b65634069907f03560b6489984012b9a23bc30590e901e2012488f40fd82365664897807708aa2474237854b226a51dc9b840fb81d63c7c03b81db030a44dc89c81bf02ee3e7c3ae811b01de0a8494e834f27020f5c06980dd20fe14d48988371035603e422a891d00c6001c0a240f9a0fe44b489c80f9225e018c0a28329060e215c87483f107f6012421c9133223e1f442c3852f0fc218fc25b40f9a0fe44b401f808f2272019c16c909122664b6c4f992dd223e0b2c49a913c81d705dc7cf80cd80024e7a060c39901224dec0ce40af8992541c9a440198c9e41fa009d137029e05fc1a78f9f061a0782006d073226d000e29a89aa800344e4000913100063c7c00690b90212449408183ca801b023c036810d226a13641d280e5037e003413d92dd002638f4082801922490036006810d226a13641d280cd1c7a041489282bd057244b488f84630fe21fbc96d87e10e5602bc89983f7098a56e421d853f20fe406c1d481a6815f043489a80e5019e194406080eb21d207e471880f105260ea407d80ae8183132406083fb225d0336086913509b20e9407280d100261fc427d84c5099203fc8994013807e01dc0ed83a5021a44d406680c925b61c8c4cd8f710eba05dc15091371f3e046c38d85350dca151c4d58ed7225e0fc403188ef02810036036810d226a13641d280e5227a00348928109020a42e471e80f922660fdc26284fb00261fc43f780fd0fc20d4207cd13d001a44940828e3d021242e403683a5021a44d406680f904f221e43f887ed0e4620644cd859b0eba05dc29a832484f3043489a84d9074a03940688663076203fe828912e81fb0e9406692db0e4613944ee899b0a6a406c0bb832481f342e489e808f021a44d41d2827b015b1a4489d400d811e01b4086913509b20e9407280d1019a0b8415f869701f209ec3f787ed21721cac3ef80c31c4a040c83181c9225a41fc71e800d203600fc8998123015a13240ac912f06ca55ac0fd896080331a7489d400381fe0062000d1390002000c22340fb835641fa001c10d226a13641d280cd00061fc43f787230fc21cac07d912501fe04240828f1f217238f4262887b007e266c7cf8f710eba44dc2a5871a81f7043489a82bd057e0ae4896913d223e03ec78f84c501d643a40fc8279225e019449f8e3d020603f415190b884f312c42c3827920fd03f606880c907f2122401d844d249617ec08f40fb85c2006607d824c80070e94086913501ca13ec2628f1f01fe11b48924001821a44d489c84d9074a000478f80fb01fe03f4892846d1c7a019c85c810d226a13641d280e50fda000c71281850eba41fc83e91368007019c3f887ed0e460064001807e88c70e94086846d226900060869135227213641d280e5011e000480d80690392118a000c0d1019e032400090b9020639441ed446d92e244ea219c17f1f3d003671e803f00ce4494047810d226a13641d280e5019e131410f84fb05260a5c3f69063223e389406191c920fe0ea48964001811e043489a913909b20e9406781db086614d423687c30032019c000800d1c7a041489284712266131410f84b305260a6c14b863f21d238c488f447180ce38f408684a90e6d11b61d2810d226a0394068871f0fda13ec26484c5225e44cc3dc8737226e122471e803f1ecd))))) (q (q (q (ReplayFast.packedGroup 6 0x44e208fc1bb002a3e7c0748013084504769bb8f1e8237044c29f8fcd10e5037e4ad94c12211016e29a853f2b1a406a022c001008a257c02283f9226a00547cf80131c7a0104079805b0896037c269913b08f622a408b405ba26a38f407980151f3e0104009800108aa121c03f913b0e3e1c9c01392cb0fea016c08b84d309b6038c89e82d30499045e01380010a0225c43489125046e44f202dd137002a3e7c89c85a712f2073c80d4045a25e011402d8117002644d471e8063088d045e06f80010471016e022912f226a000489c84d900b638f4078c48f0111016e009800108de58c407980630e4e44cc3fa809d2b9a140489d805b283d018eb189347074d0116022901b002a3e7c89791370a52004c89c853914f9016e348867f2279011602281cf26da44bc89a913708d600547cf85291c7a015625180f0808b42e48979137002a3e7c29480151f3e004cac689ff035241fa00ac015225e015480d811b008a44d40bf92b31c7a070402d8f1e808b011402a901b002a44bc0af9137256638f42398116808b018c89884eb00aa406c08d8045023a112c925854f256644ec013811e823b009402a814e808b1c843e3806322620054897815f0002115424685091c7a4e7c89d922d008a3c7c08e83f10802110c89984c724a2107208ec063226244ec013848d00aa406c08d811d0d821aec08fc8ef048d0476031913100024e7c78f913b004e1c943b980552036004c08e90b90e9641fc02a901b0236074c0d0411d89d624cc92393a10aa20f241b54055802a44bc0af91370002015422a84732b8e38f202ad13900aa41fc0af9137002600042c092430e4a047c08bc0130002266c0bd4055876644e40e4815f226e018c8988015225e004c00090b90b4e015471e80db03721c9202ac0552725036e0228f70819b0e7489c406380024e7c78f8431019a406c1b88062819b057c89b8015225e116400992b31c7a266c38f87cf03c1018e0af9137002a44bc22c80130a7642443ea9243101623442bc907f063e0474890913b024e4e3c06d81a4802b057c89b80130002018c3c28f1f019a44c40a380152266488c61491352272169c1b8913d01da14dc1d9922f20fe0a3c80d8943022e070c4c387ed0cc614020a3c0cd2262057c89b845f08ce09ec89a40cd80c60fe4066842d2b32556c89d8027028d0056000811f00021e1478f815f226e004c1598014828f1d340a340ad815a44f20e0c01302be44dc23c899b0e4e1fd40738145818213ea066c145019a3c7a0cec489227606748bf41458236406c08e907f02be44dc009814508aa122471e899b0e3e4b2c2c09138828b046c80d811d20fe0704088815f226e004c0a2815125a2490c3b887250e9642e496a8e3d068a266a0afc2a30542057c89783f92b79057e00092f31c7a033478f8013051244d42d290b9227206fc43e80e70026057a144c00125e638f40608288854700049798e3d22620a842cf91350256135c144912f01e6004c00087852b7a3c7c1fd899b22661c9c2628ef68543160c00481428513004c0bf9631268e48c213dd2951c7909e6073801313360794392421fa26a38f423c812b0a9644da0afc15f0ee107963b9831503c507864ad913883b7266c0739326835738f400981aa83871f3c9658439002e05420dcc77310f906ae4cd8f1f049a0676989824682ff0004264817ba73e3c7a0b4c01302b5057e391815ba67644ea0a7d22f2035051629c913881e3004cb1887270fea1c944058577074e14d4078411fa5e638f2078c737226502a65378a8a802b119c00a405788ca44ea024c4670a7600569b2899a802705140548e3d226e05fc7cf8013000e050a009c049217202a471e8145029e44dc0bf8f9f2742046c0e78015226a0004281801300ae02641e9929080af03c48928049217202a471e8145029e073c00a91350a06000400987e5223e0ae489c913702fe3e7c49985352742015c78f80e700ce41fc1749133125a114a009c049217244e40789125015238f40a2814f226e05fc7cf89330a6a4e8408d81cf00ae3c7c0738067225a207c76a82bd002503c602490b9015238f40a2814f039e005489a80010a061f4c1f28049217244e40548e3d028a053c89b817f1f3e24cc29a93a10236073c02b8f1f01ce019c896881f1daa281c009c0130ab641fc174913281a7169485c40a9802a44d41de8001011244dc00a9135252a44bc0548f9f0a5244e422a848d227644c429b895b0faa202c37585748153012498f90b880af005489a804921724ddc71e85a5226e05fc1d68f9e802b005402b93771c79015e00a8049217200042d09137273e10ca00ac015225e02a480d805701a6037c0b48e3d029e05947cf806301e20fe424387b90856492c22685450b660d8c08f959881e33c7c02490b900ae073483f9139226205a427a812b0152406c29f815f226638f40b28f9f03a244b406080df00d203b4047913b02b644b483f81430b3a31549df84c101e218fc498911e82d30054897800104a1057e26289b280af02a480d8057002a44bc78f80492172051489b814f02d238f47cf92d522761154244815f07ca44b20afd1310a7603040349139226203b4047815b05aa44cc262963282b744f407a86910549051602485a1217102a602490b9015205060e78f1702bd02a602490b9039e005489780011e2e) (ReplayFast.packedGroup 6 0x21426c913109de1cdc00e8455091e0adc95281aa810b115c26b804590e614fc3a887d92121003600b80151f3e004c0228f1f001a05fc8988053226a000c07681af035a42e483f81ef1c7a04ac206871f00b2033480d405982464f72029c59f002d011602f80010165005e89c80451e3e1294029913526ee38f4079801680ab168c85c4053a27213a489b80151f3e004c828855b097644bc89883f10a521164270404580a642e4022913880a7129402a80532271015602c805501071234075405580b201b489784ef226e00547cf9135000613240d6907f00aa406c89c80ed09b214e40bd406d8002257a02cd131226e00547cf801300b2488c897852900da406c89c895b0fa24aac9c493fb20fd01b689880151f3e44e44bc924512b5016689880151f3e44d400181ad20fe015480d80151f3e004c89c84d70392046a02ac1cd27f1011600a8f9f226e004c07481bf035e000c0f192230ee244bc96d895b0089014e71e80e7002d012e000848b0e6e169485c80ef01d238f478f80530105011e245848d002f44dc89980151f3e38f40208013002e44d423c84d900fe22d438f87cf008e4144897852912b601548984047a26613c40564019802a3e7c0e781d3003242e201ac52914b9005e71e9223226e00547cf8041002644bc239852900fe1c7c39287cf1016256c2bb857b226214d4a0f840126e2142489d938f0c6e39f2005d36500fd000e036824d00da00547cf80170226406c001804b006a0a4c00584550256087c1fc94890895002e0368e3d0006016403280151f3e005c08a907f0132044c80d800b022244d40768047002600040ed899b098a1c8c899887503f244e488f84d9046e42e408683e5227a44b40e5837880db000c02c8065002a3e7c00b81132036045483f81d3009644d402380012276021422a806d0d221a7489e912505aa0b4c89980fd05e501b689a8003000201640328085091244c424a9137246a070c85c40598096027c00090e900b20a4c19c829b2a9a449202cc0151f3e011c001806d00b2004c91a90b9062a3bfa036c04b015600d671e80151f3e005c089901b022a41fc001801310ce1154095821f07f2113c85786e31b81005e001804b226a004c00b9137006a0fec036808b1c7a219c06180ab00ca128421340c3802a3e7c0238013226a000c00b9137006a01b40458e3d13361c84955813b0632219c149804b283e02ac032822d0baa030c8928297265e447a061c0012b2902ae149809f0002418caa683388117000c000895f2262005c89b82b3226a00d400183fb2276382404586910d3a44f489284f1098249544a8408ba26a44c426b8017226e00d403680ed002614043f888090dd615e2036c45f008b156c8984035802e44dc0019135002a3e7c0238013000244cc26280351c7a011422a808a808b00547cf8047226a44cc26280ed01561ccc3fa8f7e806b11e40ed4017a26a00547cf80470026005c71e80352266131408481da806b005c71e8003226a03b400a809f002600340bf913102561064433871f05264b2c3ac8279217244e4439901b27ba563401a894920fe07140cc839501c247f200bd073000744d4009912f273a38f4001845708d644c40229136800744d489793490e5a1d1496d8013273a38f400a8f9f008e030c89b80170a4e000c09d806d22620116123804480db4d2439687c925b61ca4264808f00da08e41f989ab04ba107438586cd041a185417d909e800700547cf8113022a406c83f907d2b1a000c8984017a6921cb43a280ed008e03e400b813c81874d24396874501da14a4884801701f1012e89a80ed002a3e7c0238013018644dc025912f08d614a49a480f90e5a005c0aa404b818644dc3469135002a3e7c02381e52266131426a8407009507962ad80c3002a3e7c02391352262135c89b868d0026000445a82511c79070e0768013119e07943f940c38d1a44d400a8f9f008e030c0e18247226208e4839912e8473135c11c4247891e44e405e87490e564d24897805926d5070e061868d226a03b400a8f9f008e070c898848f0e6e44cc26284d501561ccc3fa84fe83871a3489a80151f3e011c26b81c3225e08e626484570095070e0618001092a022a061c68d226a03b400a8f9f008e004c71e939d225e030c4cd81db0e4e13143fa9133001a05fc20b913082ff121c39b40c3a26a042471e40bd802a3e7c00985350a96590c80d400d8a6a02740098001011e003422a8487092a12448988e3d070a44d489d80f31336135c38f87cf087210fc00b80f5038613c480d9139046e42e405e9246801b156c006859f22690036006817f1c790036076800d2262135c00a8f9f008e14d40098a4500fe4b1438f87cf0872005c89c82372172030c83f81c5035a219c0cc8293072a47f4a52842501c330a40704237802a3e7c0d78278818714d4898800d01da004c00a8f9f008e01fc26b871f0f9e10e400b81c32036074c89c806d011e0274000823709e2038c05ec0bd056e030c8964237a262135c29a8013002a3e7c02380ed00fe1c7c3e7843f03c303d489d41c3802629140e0d243037321cc89c417f8002022a006c4f52262117c006812a82f7023c00a8f9f0026000408981c90e7255ec15b8749003a1cac43d90b882bf00547cf907f035a38f40738013225e4e742209135029f169489b4147838a)) (q (ReplayFast.packedGroup 6 0x5c80d800d226644c400e95b900161d243f089c72272161c83f80032172073422a89810341002e898901b002a3e7c089800a803b00547cf8113002607043ea4019a03644c40069133002a3e7c0098e3d008200741d080192b710076847901a802f00547cf901b02260034899913109ba004c00b912f098e3c7c9bb891d008a44e200cc7d50fb2490c39380b92af5005e80d8017226a44c400c8f1f2272072400190b9003a38f40f791370a7600547cf800d2266004cabd87510fb2015cadc401d801a44cc009801d009244da00ec00301a5006600b894b2269005e0069133000642e426284c31e3e2444897400b802606e2001c00b00063c7c00b912f00be006400e936b0032002c0018f1f2262011c7e2812a808f003489983f70e464b6c005913501ee00547cf80131dae012c87a8e3c803b002c89c913501ee06fc0099342802f006400580031e3e44d400691330026018c00b4019a272002c89a80f7001a44cc26f80151f3e004c22a801922620074897804f07ea130c03184fb1c7a1fc424787c92b6244da00ec0192262002c001819d1e3d006622a800b00063c7c00080190f0a44ba00cc00d22660fdc89c800b226a03dc26f80130986018c27d8e3d0fe2012c96d8ed68017167c005800d2266014c897913909be06fc04a80151f3e44dc00e8e3d003241fc02893fb008d01460069133012a014c897913909be06fc005801d1c7a00547cf852907ea004c22a848d09c244c200cc1150352161c329934f12ad002e89c8001001614d400c8e3d00a2012cafb9130809744e400a853700b614fc025913680a3123424b91310a6e44da00cc0bb056e00547cf8053225e013c00691332272137c009806900a2115403f871f00ee44c42f7839d2036027400c913b224a009c00880f480ef115400a8f9f0002122c2759137227625e4013901b0032038a028c053225e0d340298077012e002c29a912f2272014489884eb08a2087437a858480a3004c00a8f9f009e02ec03f871f056e003489984df000210c42f7839d0bc2406c04e912500320784276869f036a006a00cc00d2266074c3898018801702ec00a8f9f00a644bc027800d2266004c042901b00a238f40408097013244c448e800a8133152c1a6802c812f38f489780151f3e004c89b852908e62972040c0151f3e014c897804f001a44cc89c84df0026115403f871f0e4a1f3c40590912262122c86e913680a300348998053225e0fd489c80151f3e004c0288455091a125c89887b7226d0146042901b002a3e7c028811520fe074c04f81a680a3021480d809d224a1cc487480bf0176014c8979139037e003489980151f3e004c000809b223e281c16281f3225a44f402880810ee6026404b960303c5026e042901b013a449415b8053225e44e40069133002a3e7c009809b015644f4165912d03ae217489880ad01be44dc9908f1f098e44ec43d8775109d02b600a8f9f035e0a9c78f40ab801a44cc89c84df002a3e7c00881d320fe06a40cd409d80020af415c82bf225a447c89e809b01010216029912f002a3e7c89c885b00d238f408f8f1f1f8a00547cf8113001a44cc26f801308aa1234022913080d3490c39280bb00a605a48974053a27200547cf801300a6027480d808510b64b443b88069017619a2034d139013a406c04280151f3e044c0348455001a44cc26f81bf012a004c39c90d101de44941c68e3c810b14d429f8084813b01a494a8e3d013a44ea04fc09900020adc07184ed227a0b2c16283332259027623e8469226e44c4045c54b24250216909913080d3014c13d9139037e00547cf801300824282029c0151f3e06bc4a58f1e808f00547cf91370a52003489980132036044c7e28f1f098e1cba00ec06708e603bc95280da800700547cf81af0005005e7e28e3c801b007485c8053226a03dc0099139037e079c006912f002e004c3b8876d0e4601a4b188e3d008e44c42478736808f1db403480470026003489787710e4658c471e92db2272007485c8017002a26ac02d839d009703ec80d4047801a44bc22a84570e6e44c200ec0170b4a0034897809d0026000489a804b1c7a019c07996310e3e011c89884ef08020214071801d03a244e483f912d09b238941658a07218644f2042c013226a02140258047226213bc0a0901b001a44bc71e96310e4603cc033824d01ba000406082d10fa644b421e911e808f004c006912f009638f4b18872301e6019c04280471e3e022c80d93dd00b2073c010907f0122051c26b809d00024b7415b80e309e244f41bc82bf223e47cc892408b810a022c009800d225e012c71e96310e3e4b2c0dc408b802a3e7c088811301fd0216006912f002601a438f9631009638f2034c535001a44bc00b87cf259626ac89880bd2271012e08e8047801a44bc00b80470a6a012c0349131077a44d407684c91356135c22b922880d3012c00080f1002d012e023809f001a44bc00b80131c7a039c0259139017a490c392815a809738f429a800d225e00540099131123a103438f87cf06e24242023c015002e00347cf804720fe06b400183bd02bd011e006912f002a3e7c00980592036044c89c8069008e44c41b888730a7e1d443ec909108b644ea023c017094a1cdc025804680d3005c02c901b2272072400a8f9f022601a4047800d225e004c000913501da) (q (ReplayFast.packedGroup 6 0x20e17b82f918ca1904659406980d204fa03ccaef14d62ac453d8a9f141a28dc544927f081e01a63fe888d1bfd019e02b8073012e021403f8009009e009c010806d02862bbc04c806900ce1614623816f27f60d4c44a8f312779019e036802100e6025c02b807f0012050c577809900d20214041804f0a6a026c0ee816b00f2342c22e806708d23f3c7f38f6101163f5a03cc079095a01f4673407980fa3472033c4df00ce025469d8da11832342c22e8d630b2e12ac03c8dff103a0bec388409b95de050c2cf8f8a80d301a4487818527f63e342c38f64813301cc0048aef0286015c04b807f004e00840368de70b3e37940b7806927f6161c6e6409780ae51f40398009004e025c0a18aef1bc1025e041805728fa01cc004804f004201b47b68097218e0264535847508d246a45b891ae813305dc0a18fb8812f008404b40838042020c04bcf17081102165a48b37095a2c62041c02700ae51f4039804f00da39dc8e0807f0312167c8e2407f81622ac2039c073001201b403f935680e701cc33c85070d4101ce0368027009a015ca1f80731e2e3db401089a31c1e4ea4214806480e7143c178810e80d32a7c6b1856f1a1500fe17b8302806f560c2ec4027804215cc5fb4021a6ce1424034802124aa41cc2ef402180da142402780690b06020c02b9367004225bc3468455286e0b4c0138037007e00240a18aef1bb100fe9b3804f0106095c7b682cf000100de73b90cb1e72016c0bb800902863f02013c04d024e398492a91c31cee45b48658f39238e03dc43c8067012613640df87f10fda1f7c39183a30586266c00091a702960d849e8402188aa1a3414982ef0842050c010804d024e4c4c92a840323fa01ca010c42102860a4c3468aef1f7e3eec7e084d9004e25ac0108037016648cc25f80531bb23ee401f84c504d5020e28480690b060206004807f9e2e0e4a03bc00721f901c619d8bd080db16842d18069825a1a82032c5850b4d018e2d180d70d49016e53d93291419015e03a80570b6a3c3202cc19700e1015e33789d880671684019400b8682002a028c2111901013e78b8375009e014402b92791491015e028804f06ee510c0048a3680ab1b9c024c04f0091014e5778dc880a33c5c163404f86fa510c78b804f055e5622027d4430011012e09a81331785012678b82af146e0ddc5244047808e0124025804f002e014478b8bce802f036400b4051866e013c02580471846523c759823512a201245ea8c1715be065c3dd81a52109013e023804b0b6a01245ea8c170dce3c5c18f8adf179e08640cb829f00a20ed44a08c231922013a028c04917aa0bfc025839f0f5e21bc3d288c31845013e5e783930081012e14f848100922f5460b8c0115be065c0258811294e2fca025c127180221940b68fc68093012c02482030901012e14f8c010096158ca568c0c80972b7c5ad80490902011c0c582050f4e082420581310ffa1e3c5f98b8513c5012631f812719ee300460b8517295a525c60688110ac6219414f8fc6808f0e0c60e404582b204944ce4041846a000201aca29003a28bc01a917b145500d651286330da614d428a8561144e532c240867d2c1e07c200ed33700190066a8a8a24802f16cc0c691c90bb100565968435161d004ea998326801b3c4c83288a300ca4daa005ca19041e28ba001c1790e6a000c0058ea904b24472005c26704b638da001d1a11cd609848834001800642e40098001225e002c00e8485226a003400b91328027004c00c8e3d003a115400a8f9f0082002c000912f090a44d4079807f0e4e1fd40a24001803a115400c80010e4206aa000c0151f3e00d489b8529003238f4006913307ea007402084552276098487480010f8e106c26394311e3d00d600e80191c7a002c00691330026122c243913500c644ba00ec0191c7a0074897834d2272011400e912f003238f400580032172004c01a80bd24861c94b1885a5226900d600e912f002a3e7c0098035226d0116022801d225e00641a68e3c808b00640d5800d2266011400e912f07ea00547cf80191c7a010439087c704aa1072022c00b008a112c012801d225e00348998001098e02cc78f4045803a44bc00c8e3d00160034899801309d6018c89a401d80160fe400e853527763d5ca97401d803238f400190b9000244ec0229135008e406c3c28f1f003a11f40a7401d802a3e7c08980191c7a004c4cd871f259600740a84047801613ac89d802707f2006400190b9039e011c024801104990126005924b0e09011e00584eb2276009c00c800321721ed41264045a27600547cf80191c7a0104005800321720034899801309aa03cc23d807f0e4e1fd4022901b039e045a022c013003238f489d847b002a3e7c02080f300fe1c7c965957b003b072489c4019801601b400e9137003244d40069133002a3e7c009912f009e0fd423584c30a52106c3e287cb0f86202c4e1863f2276049c2bd401d8016000407840198106002e00e9135001644c4006913300324ddc78f80ed098a58d4230913a8033007489a800d226644c426e8e3d0256006200ec00300a9006600190b9001a44cc00a8f9f00260104079806300fe44bc39387f509f6005e26289111e3d002e29a80032172002c0069133002a3e7c00993dd00b2049483f832f2272161c0cf8a02801744c480d8e050032) (ReplayFast.packedGroup 6 0x2c46c890480f302440478f3700f102a605488dd0122025404789d50eca26ba054c009123101e605481b28063002403c401f803e00c2060c93702320eba05fd335056900e601c80be806300c4b2880c0817f170c14180be807b00f41f740c38636026a060c22b1d1d02fe4e48656817b256430240bb97c633bca7f8c4881734ea444f83d1079e1d02025d64700962b9c09b8acc816309c470c40af846a0ddc00040ad889e114401c85e6815709049e483e8815304d400540a59a7a100a051c0a3070627a2051c0210dd10026a628008813f0df4020408d8ea6063a045cb6727fa08c42aa406385ee50ba02bc05714a2018c1c18a5880c7015c52894c50016018c1098a4d14a6545404186331dca45ec527406380ae294430d800b042642ac418879f06163c5c51c405780ae29649e7917b003a3c5c9e78083149e294c21a8ee314720e2c41d40578e0e008452b40438106010c8bd8a1700ae286c2c98619086a171c18c8213044e445202bc043009e0c6404187610abe28541a089071e79010e041804306ea0bb49ab85a100c5010e041808d0c66084c176863b013e022c50489fd14063da402b882f0abe1fac3ff80630085027e5368073266e28f2046c6330426240c2e3831903fa18ec046808b0c0e2932045c1390115023630389f88117084c191829503621e72041c01b011a29ac0418a67112216d4010817d0da6582c8bd800714ca002c0458a11013a28ec19a83df071e0f3406781808117020c53389fb000e002c53082070406292c02c8a5c81073c5c51d801b013e022c0be863f010600340a48a64813f023453540998c72026204ec37705bd026e0238c2a813315bc76340978272065ca42893a811b09cc045c0210035005e33e86db2796005a042c4ad032e49a449d9305037a1e6c3ca879d107e49c43d58769243a163c74a81b30d5e147428f827504ee0294051864509ce1c3a03cd6590be901de1bb819480e710443198213271a0c2a015c02b011a2b6431581fe80db03b405740698ec63c5c61e405180a22daa033c7dd1b0d00d61908f1705ee2922005c035001628ba01ac035004228d201ac707146e289c03380351461019e3838a3700cb545400e4035a4ee1b4ca20857f145228941ac8a2a80334faca028c26801700640058a36803300d406585572c71002e2e380191462186c00540198032115403c85c70c32002a01ac1270b8e002e5138a2f00d2002c51783c724f6197c99b8a21145210540338a312a2a00d2005ca2f00da01dc0058a290da601cc032407780da288c517808500ee28a45078415288a174c32f88271066162c240867d1462019ca8b8a20810b01b45178a25082228a42128065044e4442032c6d300ca01e601a8a3080ef01b43698a2f145201ce0329515146101b65178069870628da033c31121524d82032c5ab082a0c4c41387c100ca288c1e386ff0cbe019c1888a2080cf0b2485694130901019678b87c10b56288436782ff0e2e145451591830cbe0c4202bc6330e7d010e26590ff09ea076201ec40906960fb2013c26f0ad210d45004021808649dc0108065294a009c2ec803700ee24aa013c0650086008435b86f524b601cc033806500861afc01086b72612017c01e85b72b7a16cc8bd82db0baa16e4013806d00ae01a403c80850116379c6e5853f013217a404b40999b1235ec2568d30812f08f46e9408b84c2095c11e8f90810b377c1308f9880f3015c0368027008645ec2dc85b300ca175401082db0d6e16dcade86bf261200f402f806700d2021403c808b1c3e058c6fc408b82ee082a03cc05700da0084013804322f616e42d980650baa0b6c2db95bd0d7e1adc984803d00be019c0348085011605dc0b280788117019c02b806d0042009c021917b0b7216cc03285d505b616dcade86bf0d6e4c2401e805f00d2021404585e90bca025c0b1823d1c29025e70195551bdd022e01080070b6615a2042c0a901060214045843515522a642568a748117371470f8df91c5e06bc0dd8eff05260a649f08e56810b11a41308257047a43aa041ca6114ce12b452d407984c23ffa034c217015238b47f5806901de039c783406980d2446c124823d22c501a670680690a7e044c7a090d9222a06bc0f18eff0ee21d141df4069a032092411e902280cf010c8bd80210d6e1bd403286bf2612017c92d85b72b7a16cc16d85d50b72015c8fe802700da0ee403980691fbe483c86f91f91e8a085c8278e0d00cd01ce1178ee080d301a412b8261047a43b2034c3b91c423a646f08e8b1b8e37ec0df816300cf14fc21140658086175c35b86f30b3e010c8bd80210bae001c02b83551e26164c2ef8209009e009c35483972626050c137802d119a296c5ec8ced19b1010e013802100ae01cc03380690c86010c78985d7072e16dc1dd404380ae01cc036806700d202140048aef0b4e157c01080650d52013c205925b294a022c03c8bf51a7634ac5af8dff0106010a045caef090236846ba8b5f1bfe3354041c2f505da0a2a03cc4ad1832358c6ff815705ee330c3208c7a80d3015c00480670d421aa404b806d00e62bbc0a185a70abe197c0108065009e009c03c808b1a162c3c6738be90106102c0348d1c812f55f48fe838681173f7c7ed847b1bc1020e2ef838726262332034caef009e01a4041831d0f361fa426782ed0401)))) (q (q (ReplayFast.packedGroup 6 0x36406f80e180120f341ef82851172038a06fc0cb1eda376c30186db0dce002405a805705c9037600486e71f8e218c38392890155036e0048120815702ac02340d79f5e276205fc23517a102ce70b95fd004602cc05f408d8ee60232066d2990f761492042d25b294a0c5a03cc0790109023603c873a80ff04e4610832080fb033403f801708aa00248bd807d1822002c602801d182618e421a8f1702ba2f1a03ec01708aa45ec066807f00fa2a5c545801d15323b8c31c84351e2e2a64520838b104501f68bd80cd00fe035c6ad813700fe35e402792770abe005c99b807d18e60bdc0a6808c81af49dc00b8455003a3b8c06b8f1708aa316c63a8c67026e18e403e84351d263d447ec40d7802e1154771804f0abe1b4c19b8ec90716035c6a78d7b0c7201f409b82351f4a3d4472640d785ee053406b8137171e1d4c48540d79aba08d421a901c819b005c0048c17153a013c99b8c7905ee49dc8bd855f00fa35fc6b0814d026e02365c7808c8153013ca8e407f802e002403f8c171ac23c5c93b8c790abe084c1bb951d153901fe00b862b0b8e1b4c22a800900fe002c5fc8f1708262f1c8bd8ec9180a109455c407f8b8e01fc0278017082618ac10985d3105e1ffc93b855f104254745014017802e02a40668da3279e05f2066c0170152008400d93cf019a366206ad62122dd03367b694b3019e4d9ca358005001230644eb87dd18f60f7c3af40a98152008400d831f019e0e0c06640cf8a1200248c1857d0449033610480cd0042002465f8c11165e35e417c8d5b0ac616fa066c021001252b478b80cb18e630445978d79287a1e743ff8d371ab502a60048c1702fa02a41e38f17019631e46cb804d04124ea46bf8b35287a1e743ff8d371ac102a60048c170152030e78b837b18f102a64e88009182e3c5c0658d97009a02a46bf80b90afa2cd46b08139153a050c2b88fbc815333040048c1704124bfc3cf886d0f3a1ffc054825f0f4e0f546b040a98ad62a7200bc707002d01de9e381a0802f005c06180af0152330c78b94ad18f60bdc03b40a9815e030c68582f91ac6002406680a913ae2cdcadf87950f5601dc2be80ce80ef358c00480a900ed033e9d48253076a169c99283e504e20d9a066c68d01a6330c0668d99001202a406740d3878e09f2067cd631a7610546db40cd8b6a176400480a90b6a3c5c63d886f000a02762f0823503ee00061c98000802f030c0578017019901de6c094490069005e3838f1717520b8c3468c7b013a001400b8da100ee26fc66140cd80121c1c5d480a91b320b8c222862d04e21a4c3bd9565019a31ec1e1961d1b4219f4b1540cd888a09c48568cc305f210bc90a8da12c1e0012061c0af00121c1c60c40afa79e006c00e8d051e2e2984622800917be33ac09b85e10c4208d41c581431f4901b614084ba804b01b40448103219604148c080d1019e3f1479c929b04fe3d443a38023004a442c7e08535089a21fc396824525a2000442d823b206a0d7c2a782c080db0224081810723863f1479c91b709ae3d44ac78fc1235a2b24755806c803f0f4400482eb003e05c4085865680c71b7c36d8241015d016e36986df191a1b6c002823506861b1405783b500b6018a057c6d30dbe1b74057409d9b4631ec04e8ba8815f00241c9809e80d3514403880688157077c0614093800a32045e88c3d0426088c049409f8db61b7c1f5804f01561b4c00480af000a012e025809f006902be36d86df07d626dc05586d3009e00242d0804b0146060a025c5a1147e050c0258fbc81533c5c63d8377183101fe03f87071ac501fe6ad821300fe4cdc62d82f706ee54549d58d5c80ff01fc99b8c5a80ff33ac6ad80731a41016e18c818680af0bac49e40338a1200ca01ac079153e29ec506803500b62ac4004800b115e2a2457780a9154e0124042805700fe1e643fd8b8b063a567452482f508160f04a1990ad0bba52bc95493fb06e502a6544800914f6283402d8ab10016084ca3740a7882a407ca534035806a002457740358412002400580a70f3200d2053c009009201fc02b80790012002c54f805b156222bc53d8085141901fe54f881100b601fc5448517292d016e506805b00ae029c5538009001601245448059153d016e0538aa70012080c02d80539156014a053c86f0012002c78b8a4905ee059c55980050092485204ac393015d024e30d942681232fd457080a716b9023e383809b0d56459c191407980f20244049809501ae0334047812701a63c5c49480a90d961bbc0518009121a52b4940894c811f023c03c80db00f2035c78b89290d9602a4047809513ce26644dc832d0ac61bba066c0d700f23c5c06580a901a9023e066808e81af0334010808f939e002448a89a9011e235a054c07906fe24a204ac0cd01ae218c40780790122025478b80cb0152271206dc5570195035e004886325123c5c0108915127201e4a1e82090099034e1c18078819b1c1c03c408f8122025404787648153217c4cc4079815249dc2c180070abe033403c800b116e04d44e58908819b02a493b8583000e024404789011132231c99b926b124501e693b855f0afe160c0038079110249dc2af857f0b06001c03c80cd10021e7ca7a93371175033693b855f026e272c2bf926f136901e603c87670f321fec06681390a5a1acc027831c819b) (q (ReplayFast.packedGroup 6 0x2402480510602315c038833c80931b6c36980110fba0012019c50900121a8417686fb00660fb2022c6d30dbe004436d8005008200ec36e946b007a002436286bb17a2303c60f8c1909020cc45f480490136142402286a105da197c097404580122fd42568b5d01221a0402280a680931b4c00880090902010460f86db000a306430a86612c7e18d45fa40478c321de417b830105ba31c2020c04100121b4c010805b0135010636986dd0082364401e86df0602002424094ff0069010636986dd28d61b6c00280090dbe1b140208bd1183201ec5fa40418b62010417b80a0808b064492b8bd6808331ec62b86610b6205842568843108e20f440a82f9292e30f201ec0110dbe1b6c3698009000a300c6328063012900c635b86bb006100960129486807716ac2d88dac80633a7437d8f00805f4f3401a402980c2090a012ce11004a0f1c78b80310012011a012c9a71dc1007e00f867d13b602d200fc0250012012400f8025005200bc1e383cd0482004400280090082024a017c3e9006226b2014c081004b1b4c7089337004a0e4447181ed02e100964d3927a803f5944008800903da0cd405e8eb3003e4f3c00283930092012a00fc1eb03da00ba008c025003e00440f581ed005200be05b85b52b2500460128011063e08640228f1710a626840228f17004a00442d9860300ee007c18f822104320084093802f00761484064851100fd00ee01280450b661b6c01786c30022007c18f807701b24afc0268603097a088478b80550432214c00481c7041200842e7803b03d2015c1f682b11c2e55a467880e52c0a04040c981750466239403781bb1e860aec04681e6805f0044012801f063e01dc02286030db63c5c10c80090dce0c5c0178057007900eeaf0803a80ab00246fa404580ee007c0088025063e088410c802105261b9c0048cdb008a0f34045956d009a02142eb85b706aa01ac8c18229175641c406880550726050ca1880a480d7009400f8021063e01dc66d8045079a08240048b7d00d5021610480090baa109c04295d729861b14035c04f014601aa045c3fd001216d49c78f0d13c6021406b4045804a007c03b831f041200849d4804f19b6002405187011f8e1b7c02240778022009418f822100420f1c069808a803f0044012831f0442008400f80291e2e01dc1e3808b937e0fb44ca82eb0496030203bc01f00ee028c0938025063e082401080b880ef007c0148025004209a403b857d0452169a014c01103da00a4a56918327520f940594029804a3c5c00486e70726050c02a85a10042028c195401f8022009418f82210dce0024b2882031e2e007c2d185a103d607b404581a3017a0e4c0a18783013e569c014891e803f3c5c373800907260094008831f00420fac1f782eb0496007a045c0252ca2494c38088fd0b4d01367e287310561011e1c983e8802302ac0128009009a011c04780110b6a196c35c828103f607d468a4011804a00840238127011e013410480ab0022456c5f280c300fe022c2af80b9809e037203fc02500420312008c047011e0094010804d041200445d580c28023011c0478659017223f41e886e7001201fc8c180cb00220b92065c0250042011c093808f009a031610480090b4e157c02a80dc80ff00942d98047011e0134055807e81870024355803a817300940108047011e013410480ab00124ea405c85b300fd02e65be803a811f0f34055870080ff00243dd839b019a553a023c0ab1c2100ee0518707008e077c047803b01860dec03f8c62811f011c05181270dce023c70d8a328157009402680092532009402686dd0d6e002401b804f265e013410480210dce002468a8127014608fc047406b8dde011643192890e0e1b9c055403b808e0dec57840318dba0f9c04f402980720c2401d40259e2e00c400480e9004a032c3738707008e0bf459e8cc918b22a945d6947b1a7d009601280310196002409080e9005201ac3418455002e01144f488ad0dba4ea405c805711fa0fba035c009024203a406580290062009422a8017230627a4022c6e70012054c075886f00d654cc5af83fe80530314093802508aa005c0048029019e028c78b80cb15f20c7c10480cb0dce04840a986ef10c64a243fc832324fe2fea014cf17018a26540188025019600a45d5857d008a5382062c031004a12d41e680cb1eda00a403bc4490afa1554991857d189602d42d34029824e00a2012c0250063039c1e382d71c221aec92b8e1900120c7c73080d500ed0096012913f0196037c37380e9001e460c014c00901460d5c075402581be03a4012831f00520024b24828720e205cc062402989da4e6a012c0df01d200c401480db0d163c5c27986e7001e006c00481210812009206dc0db01ce0024341831f01c223d417340e18052037c37380e9001e0fbc1f68375079a076407540db87a20fac1ba93a901be1b9c074800f07be032c44280ea805300c407495df005100c61698290805313b407480e701be1a2c07088e301ce038406580df0dce03a400780e3020e036c21280eb0abe2214018802881d70c7c10480dc81d3039c0048349117230e427680e91e62143c48f40e981ce30e400488b90539039e06d8009043500960128d3c81bf3c5c4df80cb1eae19f409380df0cea1b6c0ea828d0e0e2cf46cb8cc91b56416c5d640df8c06) (ReplayFast.packedGroup 5 0x23640a6804f10021d5c4854015803249dc2bf93cf001a157c00a8c67164e353c6bf82f7009e00846ff84131af1005600c9277279e157c00a801b1406290454e82f7004216fc54b82150085006e00a801924ee4f3c006855f29fe31e40108c73042602a200ad277279e00342af80091636316c53f819f009e053447d80150f390066346807c802b1d5448540138042368a007c01115dd00360048015001a003c78b8012801b3c5c007800d003500560079337001e49dc2bf802d0106002400d8021040e05f42f086d31d9200a4057826f02860e245df8c4115ca025c7088c2c802749dc2bf802d0176020a007c01b004209cc0078c9f00023842007cb0f000e2fa4103897f001e34746858ce700f204e467a400f99ea2c3c0038be9040e006c02c8d0a800b19dc64a8fd280030044007803b007a1b7c36d86dd0da61b14004800528d62fd400f8001002a00640b38012803300245fa8c1f17a21d0c3d4883105fe1dfc5eb802522de0dd417080bf055a09b200ac6d300121b6c00286dd181e307c00c8be90dbe2f4436280330062004c5eb82ff0f51000600486d3001e1b7c36d80050076005401c89ed017e013c00040158da6003c004803b0122014a007c0110da600ec00786dd28d61b6c002803d0dbe1adc35d80091d6600bc1d5938f12a200dc20589e304124cbc202804f00d21e743ff8add0a5604e419d8599002a20ea017c03b001e254422a80170076003c35b86bb00124e3c01b89e3265e1014027803b001e0824369803d00121b7c36e80690f3a1ffc01f802f197900fe36986db000a1b7c35b800900b20274579400f8076003c03a86d30dba1b6c01d800f0d6e19bc32a95cd0dbe4ffc063804128d6001401e801b0a92109421a914324be477c2f587f728aa00fc00c8c56801f010436986db000a00f436f86dd008a006c00784350a92109492f91dd0ffa4734056882d23e2452c9b085eb007d011622a801700821b4c36e946b0db6001401e86df0d8a00d40278137279a15943fb80451902323475f8c56808b200c3d082f7137a05341a385ed0a85010636986dd28d61b6c00286df00ce31c201dc6db0da6004402080472bea00f402380450da61b7c00886db000a010401d86dd28d61aec01a8049026e36446c384371a6901260088035009e4f348b587fd0fee20fca2a8301191a30f40589494808f012436f80110082006c02286d30db6001401d86dd28d600f43628549008e00fe640803f1b0d012602286d30dbe004436d8005008200ec36e946b0d8a115400b8033009236b46408d87036e0bdca7993ed1022525c2ae404980661b4c36f80110082011436e946b007a))) (q (ReplayFast.packedGroup 4 0x1600492770afe4cdc75b94450da61c040088583001a001493c8e1107c60f840ea86a9002a0e5c94d8013004607d200ac4f3067d004e0a18227001a3f143a3836d0056093c4fa8ac1029a2ada008c59f24ed001693b80130b0609fc2cf857f0b060014771860304ca3c4c00985830afe0014771860300120a1c22540058b42004c2bf86d307360024002805d05560aa470b80d104561b4c3808583001a004c010804f072e004498489e32592199c1b740058b0600340028397003a1092002c583001a00142128396800b00240a180130afe1b4c1cd8583001a0a4c0108369072e1754131800503fe15a430f8015042e009c41d90470eb63d0200ac57f0da63adc1ef83b68027004c17592770da6160c006859f288a00544a784f301123c5c1cb951b00aa52941e240159d1e1b4c49e4013856a49dc2cf80130b0600342bf93770da60e041cb805f2ae21092009c59f0afe160c9bb860320ca1094004800d0da60e5c771801307ba0f6419f4013801a0e5c77186d30b9e004c1ad8b08802723840bc40118b3e34f2005cf170022002c0098d3b002e2cdc6b180990069004e38380118022004c00a800b1b32002c63d801700e634ea009c00b0022004a00ac0090016004460c400b801249dc2af93cf001a15fc00a8ad7178e002c5fc8c05033e) (q (ReplayFast.packedGroup 2 0x161c7dc84f100d9001e00393cf0012003a003c0070006003a006c009131100161c980248007001493b8583084a49dc00290730afe4cdca22865f0da61c042c1800900ca3844aeb808724b6149493c83e10005001693b80110b0600342bf86d3000a004c1cb801d0701004e010808904fe0344a57812906dd) (ReplayFast.packedGroup 1 0x300123c5c00280070012002c78b80010dfa1c041e881a3009e00340a18f6b1f7e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35628 : (runProg 6 (evenMask 217) (s35628,get4 s35628 0) p35628).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h64 h76 h84 h96 h110 h111 h112 h116 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u46 := (R u110 Z2348 110)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u63 := (R u127 Z3211 127)
  have u109 := (R u126 (R u112 (R u110 Z2377 110) 112) 126)
  have u106 := (R u126 (R u112 (R u110 Z2386 110) 112) 126)
  have u102 := (R u126 (R u112 (R u110 Z2388 110) 112) 126)
  have u78 := (R u126 (R u112 (R u110 Z2390 110) 112) 126)
  have good : Claims4 f s35628 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3715,Z7189,(R u1 Z3 1)⟩,⟨(R u65 Z851 65),(R (R Z4742 u76 76) u78 78),(R Z7828 u116 116),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),(R Z5379 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2656,(R Z6762 u116 116),Z2656,Z2656⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z3975 u76 76) u78 78),Z7323,(R (R Z188 u76 76) u84 84)⟩,⟨Z1051,(R (R Z4862 u76 76) u106 106),Z1051,Z1051⟩,⟨Z1842,Z5497,Z1842,Z1842⟩,⟨Z2864,Z6858,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z364 71),(R Z4275 u106 106),Z7516,(R u71 Z364 71)⟩,⟨(R u57 Z1253 57),(R (R Z4992 u78 78) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2055 u48 48),Z5678,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z6940,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z562,Z4508,(R Z7695 u116 116),Z562⟩,⟨Z1404,Z5256,Z1404,Z1404⟩,⟨Z2276,(R Z5794 u109 109),Z2276,Z2276⟩,⟨Z3517,Z7073,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3756,Z7223,(R u65 Z21 65)⟩,⟨Z909,(R Z4784 u76 76),Z909,Z909⟩,⟨Z1741,Z5408,Z1741,Z1741⟩,⟨(R u20 Z2673 20),Z6787,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨Z261,(R Z4026 u76 76),Z7372,Z261⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4889 u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1869 u116 116),(R Z5537 u102 102),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z6875 u111 111),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4328 u102 102),Z7572,(R u65 Z422 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5017 u78 78) u106 106),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2123 121),(R (R (R Z5709 u102 102) u106 106) u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3352,Z6965,Z3352,Z3352⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4572 u106 106),(R Z7732 u116 116),(R (R Z647 u78 78) u109 109)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5279,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u112 (R u110 Z2493 110) 112),(R Z5833 u109 109),(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,⟨Z3572,Z7101,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3803,(R Z7270 u116 116),(R u1 Z37 1)⟩,⟨(R Z968 u84 84),(R (R Z4805 u76 76) u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1791,(R Z5444 u106 106),Z1791,Z1791⟩,⟨Z2735,Z6810,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z314 7),(R Z4074 u78 78),Z7428,(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),(R Z4928 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1923 u109 109),(R Z5563 u109 109),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u121 Z2963 121),Z6895,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R (R Z488 u76 76) u78 78) u106 106),Z4374,Z7601,(R (R (R Z488 u76 76) u78 78) u106 106)⟩,⟨Z1362,(R Z5047 u78 78),Z1362,Z1362⟩,⟨Z2212,(R Z5741 u102 102),Z2212,Z2212⟩,⟨Z3401,(R Z7020 u116 116),Z3401,Z3401⟩⟩,⟨⟨(R u7 Z716 7),Z4614,(R Z7757 u116 116),(R u7 Z716 7)⟩,⟨(R u96 Z1580 96),(R Z5316 u102 102),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u121 Z2550 121),Z6719,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3613,(R Z7135 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,Z7298,(R u65 Z69 65)⟩,⟨(R u20 Z986 20),(R (R Z4841 u76 76) u109 109),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1824,(R Z5469 u106 106),Z1824,Z1824⟩,⟨Z2826,Z6832,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z332 71),Z4196,(R Z7481 u116 116),(R u71 Z332 71)⟩,⟨Z1182,(R Z4950 u78 78),Z1182,Z1182⟩,⟨(R u7 Z1993 7),(R Z5658 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3058 121),Z6920,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z545,(R Z4473 u106 106),(R Z7628 u116 116),Z545⟩,⟨Z1384,(R Z5212 u106 106),Z1384,Z1384⟩,⟨Z2244,(R (R Z5765 u106 106) u109 109),Z2244,Z2244⟩,⟨Z3447,(R Z7050 u111 111),Z3447,Z3447⟩⟩,⟨⟨(R Z779 u32 32),Z4688,Z7803,(R Z779 u32 32)⟩,⟨(R u96 Z1637 96),Z5357,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2613,Z6742,Z2613,Z2613⟩,⟨Z3663,Z7163,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3727,Z7195,(R u1 Z7 1)⟩,⟨Z864,(R (R Z4747 u76 76) u78 78),(R Z7835 u116 116),Z864⟩,⟨(R u65 Z1704 65),Z5385,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2660 u116 116),Z6766,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z3990 u76 76),Z7333,(R (R Z192 u76 76) u84 84)⟩,⟨Z1070,(R (R Z4866 u76 76) u106 106),Z1070,Z1070⟩,⟨Z1848,Z5503,Z1848,Z1848⟩,⟨(R u127 Z2869 127),Z6862,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4283 u109 109),Z7525,(R u71 Z368 71)⟩,⟨(R u121 Z1270 121),(R Z4997 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 Z2073 112),(R Z5684 u109 109),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u64 (R (R (R Z3289 u32 32) u48 48) u63 63) 64),Z6946,(R u64 (R (R (R Z3289 u32 32) u48 48) u63 63) 64),(R u64 (R (R (R Z3289 u32 32) u48 48) u63 63) 64)⟩⟩,⟨⟨Z566,(R Z4534 u102 102),Z7707,Z566⟩,⟨(R u20 Z1414 20),(R Z5262 u102 102),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2313,Z5807,Z2313,Z2313⟩,⟨Z3524,Z7077,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3776,Z7242,(R u65 Z25 65)⟩,⟨(R Z913 u84 84),(R (R Z4789 u76 76) u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1761 u102 102),Z5413,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2677,Z6793,Z2677,Z2677⟩⟩,⟨⟨Z268,(R Z4036 u76 76),Z7384,Z268⟩,⟨Z1108,(R Z4894 u76 76),Z1108,Z1108⟩,⟨Z1876,(R Z5542 u106 106),Z1876,Z1876⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z6883 u116 116),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4347,Z7584,(R u65 Z430 65)⟩,⟨Z1322,(R Z5023 u78 78),Z1322,Z1322⟩,⟨Z2151,(R (R Z5714 u102 102) u106 106),Z2151,Z2151⟩,⟨Z3372,Z6976,Z3372,Z3372⟩⟩,⟨⟨Z653,(R Z4579 u106 106),Z7742,Z653⟩,⟨Z1487,(R Z5290 u109 109),Z1487,Z1487⟩,⟨Z2507,Z5855,Z2507,Z2507⟩,⟨Z3579,Z7108,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3821,Z7278,(R u1 Z41 1)⟩,⟨(R u20 Z973 20),(R Z4811 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1799,Z5449,Z1799,Z1799⟩,⟨(R (R Z2743 u54 54) u61 61),Z6814,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4084 u78 78) u106 106),Z7449,(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R Z4934 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1937,Z5574,Z1937,Z1937⟩,⟨(R u57 Z3021 57),(R Z6899 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u106 106),Z4388,Z7608,(R (R (R Z492 u76 76) u78 78) u106 106)⟩,⟨Z1366,(R Z5052 u78 78),Z1366,Z1366⟩,⟨Z2223,(R Z5747 u102 102),Z2223,Z2223⟩,⟨Z3424,(R Z7032 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z723 7),(R Z4630 u109 109),Z7770,(R u7 Z723 7)⟩,⟨(R u96 Z1584 96),Z5321,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2576,(R Z6729 u116 116),Z2576,Z2576⟩,⟨Z3635,Z7146,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3862,Z7302,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z990 20),(R Z4846 u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1828,Z5475,Z1828,Z1828⟩,⟨(R Z2850 u63 63),(R Z6837 u116 116),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4215 u106 106),Z7491,(R u7 Z336 7)⟩,⟨(R u96 Z1217 96),(R Z4957 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u71 Z2007 71),(R Z5663 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u64 Z3076 64),Z6924,(R u64 Z3076 64),(R u64 Z3076 64)⟩⟩,⟨⟨Z550,Z4477,(R Z7641 u116 116),Z550⟩,⟨Z1388,Z5219,Z1388,Z1388⟩,⟨Z2251,(R Z5776 u106 106),Z2251,Z2251⟩,⟨Z3456,Z7056,Z3456,Z3456⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),Z4700,(R Z7809 u111 111),(R (R Z784 u32 32) u48 48)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5361,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2623,(R Z6746 u116 116),Z2623,Z2623⟩,⟨Z3675,(R Z7168 u116 116),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3737,(R Z7200 u116 116),(R u1 Z13 1)⟩,⟨(R u20 Z877 20),(R Z4772 u76 76),(R Z7844 u116 116),(R u20 Z877 20)⟩,⟨Z1724,(R Z5391 u109 109),Z1724,Z1724⟩,⟨(R Z2664 u116 116),Z6773,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4004 u76 76),Z7347,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1075,(R Z4872 u76 76),Z1075,Z1075⟩,⟨Z1855,(R Z5522 u106 106),Z1855,Z1855⟩,⟨Z2884,(R Z6866 u111 111),Z2884,Z2884⟩⟩,⟨⟨Z387,Z4296,(R Z7544 u116 116),Z387⟩,⟨(R u121 Z1277 121),(R (R (R Z5004 u78 78) u102 102) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2079 u102 102),Z5695,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3321,Z6950,Z3321,Z3321⟩⟩,⟨⟨Z599,(R Z4545 u102 102),Z7713,Z599⟩,⟨(R u96 Z1433 96),(R Z5266 u102 102),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5812,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3534,Z7082,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3783,Z7253,(R u65 Z29 65)⟩,⟨Z917,(R Z4794 u76 76),Z917,Z917⟩,⟨Z1765,(R Z5421 u106 106),Z1765,Z1765⟩,⟨(R u20 Z2681 20),Z6800,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4042 u76 76),(R Z7393 u116 116),(R Z294 u78 78)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z4899 u76 76),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1893,(R Z5548 u106 106),Z1893,Z1893⟩,⟨(R u57 Z2946 57),Z6887,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z446,Z4354,Z7590,Z446⟩,⟨(R Z1338 u122 122),(R (R Z5031 u78 78) u109 109),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5720 u102 102),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3378,Z6986,Z3378,Z3378⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4584 u106 106),Z7749,(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5303,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 Z2518 57),Z5864,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3594,Z7122,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,Z7282,(R u1 Z45 1)⟩,⟨(R u20 Z977 20),(R Z4820 u76 76),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1816,(R (R Z5454 u102 102) u106 106),Z1816,Z1816⟩,⟨Z2761,Z6818,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z322 71),(R Z4104 u78 78),Z7463,(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R (R Z4941 u78 78) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5579,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z3034 57),Z6904,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z515,Z4403,Z7614,Z515⟩,⟨Z1372,Z5196,Z1372,Z1372⟩,⟨Z2235,(R Z5755 u106 106),Z2235,Z2235⟩,⟨Z3430,Z7041,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z739 71),(R Z4640 u109 109),(R Z7784 u111 111),(R u71 Z739 71)⟩,⟨(R u127 (R u96 Z1589 96) 127),Z5325,(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6734,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3644,(R Z7150 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,Z7307,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R (R (R Z4851 u76 76) u102 102) u109 109),Z1023,Z1023⟩,⟨Z1832,Z5479,Z1832,Z1832⟩,⟨Z2854,Z6842,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z340 7),Z4234,(R Z7499 u116 116),(R u7 Z340 7)⟩,⟨(R u96 Z1228 96),(R Z4963 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u71 Z2019 71),(R Z5668 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3107,Z6928,Z3107,Z3107⟩⟩,⟨⟨Z554,(R Z4484 u109 109),Z7661,Z554⟩,⟨Z1392,Z5230,Z1392,Z1392⟩,⟨Z2258,(R Z5781 u106 106),Z2258,Z2258⟩,⟨Z3471,Z7061,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z814 1),Z4716,(R Z7817 u116 116),(R u1 Z814 1)⟩,⟨Z1659,(R Z5369 u102 102),Z1659,Z1659⟩,⟨Z2632,Z6752,Z2632,Z2632⟩,⟨Z3691,Z7175,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3750,(R Z7213 u116 116),(R u1 Z17 1)⟩,⟨Z897,(R Z4778 u76 76),Z897,Z897⟩,⟨Z1732,(R Z5395 u109 109),Z1732,Z1732⟩,⟨Z2669,Z6782,Z2669,Z2669⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4011 u76 76) u106 106),Z7356,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R (R Z4878 u76 76) u109 109),Z1082,Z1082⟩,⟨(R Z1865 u116 116),Z5527,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u64 Z2895 64),(R Z6871 u111 111),(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z410,Z4307,(R Z7562 u116 116),Z410⟩,⟨Z1288,(R (R Z5010 u78 78) u102 102),Z1288,Z1288⟩,⟨(R u57 Z2093 57),Z5700,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3328,(R Z6957 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z620,(R Z4567 u106 106),Z7719,Z620⟩,⟨Z1461,(R Z5272 u106 106),Z1461,Z1461⟩,⟨(R (R Z2425 u48 48) u63 63),(R Z5826 u109 109),(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3566,Z7088,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,Z7261,(R u65 Z33 65)⟩,⟨Z958,(R Z4799 u76 76),Z958,Z958⟩,⟨Z1787,Z5427,Z1787,Z1787⟩,⟨(R u20 Z2685 20),Z6806,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4060 u78 78),Z7413,(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R Z4923 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1909,Z5555,Z1909,Z1909⟩,⟨(R u121 Z2956 121),Z6891,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z459,Z4359,(R Z7594 u111 111),Z459⟩,⟨Z1346,(R Z5042 u78 78),Z1346,Z1346⟩,⟨Z2196,(R (R Z5729 u102 102) u109 109),Z2196,Z2196⟩,⟨Z3385,(R Z6999 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z707 7),Z4599,Z7753,(R u7 Z707 7)⟩,⟨(R Z1574 u32 32),Z5308,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2542 121),Z6714,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3609,Z7131,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3839,Z7294,(R u65 Z65 65)⟩,⟨(R u20 Z982 20),(R Z4824 u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1820,(R Z5464 u106 106),Z1820,Z1820⟩,⟨(R (R Z2769 u118 118) u125 125),Z6823,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4112 u78 78),(R Z7472 u116 116),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R Z4946 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1986 7),(R (R Z5653 u102 102) u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3048 121),Z6912,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z540 u76 76),Z4414,Z7619,(R Z540 u76 76)⟩,⟨Z1377,Z5203,Z1377,Z1377⟩,⟨Z2239,(R Z5759 u106 106),Z2239,Z2239⟩,⟨Z3441,Z7045,Z3441,Z3441⟩⟩,⟨⟨(R Z754 u111 111),Z4675,Z7799,(R Z754 u111 111)⟩,⟨(R u127 Z1594 127),(R Z5352 u102 102),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6738,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3651,(R Z7156 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z156,Z3892,Z7314,Z156⟩,⟨Z1044,(R (R Z4856 u76 76) u102 102),Z1044,Z1044⟩,⟨Z1836,(R Z5485 u109 109),Z1836,Z1836⟩,⟨(R u127 Z2859 127),Z6849,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4256,Z7508,(R u7 Z344 7)⟩,⟨(R u57 Z1242 57),(R Z4974 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2043,Z5674,Z2043,Z2043⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z6936,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z558,Z4500,(R Z7675 u111 111),Z558⟩,⟨Z1397,Z5249,Z1397,Z1397⟩,⟨(R Z2267 u48 48),(R Z5790 u109 109),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3505,Z7069,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4737 u76 76) u78 78),(R Z7821 u116 116),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),(R (R Z5374 u106 106) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2638,Z6757,Z2638,Z2638⟩,⟨Z3708,Z7179,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,Z7190,(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R (R (R Z4743 u76 76) u78 78) u109 109),(R (R Z7830 u111 111) u116 116),(R u65 Z853 65)⟩,⟨(R u65 Z1700 65),(R Z5380 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2657,Z6763,Z2657,Z2657⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z3976 u76 76) u78 78),Z7326,(R Z189 u76 76)⟩,⟨Z1056,(R (R Z4863 u76 76) u106 106),Z1056,Z1056⟩,⟨Z1844,Z5499,Z1844,Z1844⟩,⟨(R u127 Z2865 127),Z6859,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4276 u106 106),Z7518,(R u71 Z365 71)⟩,⟨(R u57 Z1254 57),(R Z4993 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u112 Z2061 112),(R Z5681 u109 109),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z6941,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z563,(R (R Z4514 u102 102) u106 106),Z7699,Z563⟩,⟨(R u20 Z1408 20),(R (R Z5258 u102 102) u106 106),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u112 Z2285 112),Z5802,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3519,Z7074,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3757,(R Z7225 u116 116),(R u65 Z22 65)⟩,⟨Z910,(R Z4785 u76 76),Z910,Z910⟩,⟨Z1754,Z5409,Z1754,Z1754⟩,⟨Z2674,Z6788,Z2674,Z2674⟩⟩,⟨⟨Z262,(R Z4028 u76 76),(R Z7375 u116 116),Z262⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4890 u76 76),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1870 u116 116),(R Z5538 u102 102),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z6876 u116 116),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4331 u106 106),(R Z7576 u116 116),(R u65 Z424 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5018 u78 78) u106 106),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2125 121),(R (R Z5711 u102 102) u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3353,(R Z6969 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4574 u106 106),Z7735,(R (R Z649 u78 78) u109 109)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5282,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u112 (R u110 Z2495 110) 112),(R Z5835 u109 109),(R u112 (R u110 Z2495 110) 112),(R u112 (R u110 Z2495 110) 112)⟩,⟨Z3574,Z7103,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3805,Z7272,(R u1 Z38 1)⟩,⟨Z969,(R Z4807 u76 76),Z969,Z969⟩,⟨Z1794,Z5445,Z1794,Z1794⟩,⟨Z2738,Z6811,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z315 7),(R Z4076 u78 78),Z7438,(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),(R (R Z4929 u78 78) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1925,(R Z5564 u109 109),Z1925,Z1925⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6896,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u106 106),Z4376,Z7605,(R (R (R Z489 u76 76) u78 78) u106 106)⟩,⟨Z1363,(R Z5048 u78 78),Z1363,Z1363⟩,⟨Z2213,(R Z5743 u102 102),Z2213,Z2213⟩,⟨Z3413,Z7022,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z719 7),Z4616,(R Z7761 u116 116),(R u7 Z719 7)⟩,⟨(R u96 Z1581 96),(R Z5317 u106 106),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 Z2551 121),Z6720,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3620,Z7139,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,Z7299,(R u65 Z70 65)⟩,⟨(R u20 Z987 20),(R Z4843 u76 76),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1825,(R Z5470 u106 106),Z1825,Z1825⟩,⟨Z2832,Z6833,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z333 71),Z4200,(R Z7484 u116 116),(R u71 Z333 71)⟩,⟨(R u20 Z1195 20),(R Z4952 u78 78),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u7 Z1995 7),(R Z5659 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3059 121),Z6921,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z547,(R Z4474 u106 106),(R (R Z7630 u111 111) u116 116),Z547⟩,⟨Z1385,(R Z5214 u109 109),Z1385,Z1385⟩,⟨Z2245,(R (R Z5766 u106 106) u109 109),Z2245,Z2245⟩,⟨Z3449,(R Z7051 u116 116),Z3449,Z3449⟩⟩,⟨⟨(R Z780 u48 48),Z4694,(R Z7806 u116 116),(R Z780 u48 48)⟩,⟨(R u96 Z1638 96),Z5358,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2618,Z6743,Z2618,Z2618⟩,⟨Z3666,(R Z7164 u111 111),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3729,Z7196,(R u1 Z9 1)⟩,⟨(R u20 Z866 20),(R (R Z4748 u76 76) u78 78),(R Z7837 u111 111),(R u20 Z866 20)⟩,⟨Z1712,Z5386,Z1712,Z1712⟩,⟨(R Z2661 u116 116),Z6767,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z3992 u76 76),Z7334,(R (R Z193 u76 76) u84 84)⟩,⟨Z1072,(R (R Z4868 u76 76) u109 109),Z1072,Z1072⟩,⟨Z1849,Z5504,Z1849,Z1849⟩,⟨Z2874,Z6863,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z369 71),(R Z4284 u109 109),(R Z7529 u116 116),(R u71 Z369 71)⟩,⟨(R u121 Z1271 121),(R Z4998 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 Z2074 112),(R Z5685 u109 109),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3317,Z6947,Z3317,Z3317⟩⟩,⟨⟨Z567,(R Z4535 u102 102),Z7708,Z567⟩,⟨(R u96 Z1421 96),(R Z5263 u102 102),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5808,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3528,Z7078,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3778,Z7244,(R u65 Z26 65)⟩,⟨(R Z914 u84 84),(R Z4790 u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1762 u106 106),Z5415,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2678,Z6795,Z2678,Z2678⟩⟩,⟨⟨Z269,(R Z4038 u76 76),(R Z7385 u111 111),Z269⟩,⟨Z1114,(R Z4895 u76 76),Z1114,Z1114⟩,⟨Z1877,(R Z5545 u106 106),Z1877,Z1877⟩,⟨(R u57 Z2940 57),Z6884,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4348,(R Z7586 u116 116),(R u65 Z431 65)⟩,⟨Z1328,(R Z5026 u78 78),Z1328,Z1328⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5715 u102 102) u106 106),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3373,Z6978,Z3373,Z3373⟩⟩,⟨⟨Z654,(R Z4580 u106 106),Z7743,Z654⟩,⟨(R (R Z1495 u94 94) u125 125),Z5298,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u57 Z2509 57),Z5857,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3589,Z7112,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3822,Z7279,(R u1 Z42 1)⟩,⟨(R u20 Z974 20),(R Z4814 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1813,Z5450,Z1813,Z1813⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6815 u111 111),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4088 u78 78),(R Z7451 u116 116),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R Z4935 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5575,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z3022 57),Z6900,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z493,(R Z4392 u109 109),(R Z7610 u116 116),Z493⟩,⟨Z1368,(R Z5054 u78 78),Z1368,Z1368⟩,⟨Z2224,(R Z5748 u102 102),Z2224,Z2224⟩,⟨Z3425,Z7037,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z725 7),(R Z4631 u109 109),Z7776,(R u7 Z725 7)⟩,⟨(R u96 Z1585 96),Z5322,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6731,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3637,Z7147,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3863,Z7303,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z991 20),(R Z4847 u76 76),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1829,Z5476,Z1829,Z1829⟩,⟨(R Z2851 u63 63),Z6838,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4216 u106 106),Z7494,(R u7 Z337 7)⟩,⟨(R u96 Z1222 96),(R Z4960 u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u71 Z2010 71),(R (R Z5664 u106 106) u109 109),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u64 Z3088 64),Z6925,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z551,Z4478,Z7646,Z551⟩,⟨Z1389,Z5220,Z1389,Z1389⟩,⟨Z2252,(R Z5777 u106 106),Z2252,Z2252⟩,⟨Z3458,Z7058,Z3458,Z3458⟩⟩,⟨⟨(R u112 (R u96 Z794 96) 112),Z4701,(R Z7810 u116 116),(R u112 (R u96 Z794 96) 112)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R Z5363 u102 102) u106 106),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2626,Z6748,Z2626,Z2626⟩,⟨Z3677,(R (R Z7170 u111 111) u116 116),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3738,Z7203,(R u1 Z14 1)⟩,⟨(R u20 Z879 20),(R (R Z4773 u76 76) u102 102),(R (R Z7849 u111 111) u116 116),(R u20 Z879 20)⟩,⟨Z1726,(R Z5392 u109 109),Z1726,Z1726⟩,⟨Z2665,(R Z6777 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4006 u76 76) u102 102),(R Z7351 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R Z4873 u76 76),Z1076,Z1076⟩,⟨Z1857,Z5523,Z1857,Z1857⟩,⟨Z2885,(R Z6867 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u1 Z389 1),Z4300,(R Z7549 u111 111),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R (R Z5006 u78 78) u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,Z5696,Z2083,Z2083⟩,⟨Z3323,Z6953,Z3323,Z3323⟩⟩,⟨⟨Z602,(R Z4548 u102 102),Z7714,Z602⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5268 u106 106),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2412,Z5814,Z2412,Z2412⟩,⟨Z3551,Z7083,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3784,(R Z7254 u111 111),(R u65 Z30 65)⟩,⟨(R u20 Z922 20),(R Z4795 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1768,Z5422,Z1768,Z1768⟩,⟨(R u20 Z2682 20),Z6802,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4044 u76 76),Z7399,(R (R Z295 u78 78) u102 102)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z4901 u76 76),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1894,(R Z5549 u106 106),Z1894,Z1894⟩,⟨(R u57 Z2947 57),Z6888,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z452,Z4355,Z7591,Z452⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5032 u78 78) u109 109),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5722 u102 102),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3380,Z6988,Z3380,Z3380⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4590 u109 109),Z7750,(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1499 u125 125),Z5304,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2535 121),Z5866,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3595,(R Z7126 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,(R Z7285 u116 116),(R u65 Z62 65)⟩,⟨(R u20 Z978 20),(R Z4821 u76 76),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1817,(R Z5460 u102 102),Z1817,Z1817⟩,⟨Z2764,Z6820,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z324 71),(R Z4108 u78 78),(R Z7466 u116 116),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),(R (R Z4942 u78 78) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1977,Z5581,Z1977,Z1977⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6907,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z518,Z4404,(R Z7615 u111 111),Z518⟩,⟨Z1373,(R Z5197 u102 102),Z1373,Z1373⟩,⟨(R Z2236 u111 111),(R Z5756 u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3433,Z7042,Z3433,Z3433⟩⟩,⟨⟨(R u71 Z742 71),(R Z4642 u109 109),(R Z7785 u116 116),(R u71 Z742 71)⟩,⟨Z1590,Z5334,Z1590,Z1590⟩,⟨(R (R Z2586 u54 54) u58 58),Z6735,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3645,Z7153,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3875,Z7308,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,(R (R Z4853 u76 76) u102 102),Z1032,Z1032⟩,⟨Z1833,(R Z5482 u109 109),Z1833,Z1833⟩,⟨Z2855,Z6843,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z341 7),Z4240,Z7501,(R u7 Z341 7)⟩,⟨(R Z1231 u84 84),(R Z4964 u78 78),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u71 Z2022 71),(R Z5669 u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z6930 u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z555,Z4494,Z7667,Z555⟩,⟨Z1393,Z5233,Z1393,Z1393⟩,⟨Z2262,(R Z5783 u106 106),Z2262,Z2262⟩,⟨Z3472,Z7062,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z817 1),Z4724,Z7818,(R u1 Z817 1)⟩,⟨(R u1 Z1663 1),(R Z5370 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,Z6753,Z2634,Z2634⟩,⟨Z3692,Z7176,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3752,Z7217,(R u1 Z18 1)⟩,⟨Z899,(R Z4779 u76 76),Z899,Z899⟩,⟨Z1734,Z5403,Z1734,Z1734⟩,⟨(R u20 Z2670 20),Z6783,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4012 u76 76) u106 106),Z7357,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,(R (R Z4879 u76 76) u109 109),Z1088,Z1088⟩,⟨Z1866,Z5528,Z1866,Z1866⟩,⟨(R u64 Z2896 64),(R Z6872 u116 116),(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4308,(R (R Z7564 u111 111) u116 116),(R u65 Z415 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R (R Z5013 u78 78) u106 106) u109 109),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u57 Z2095 57),Z5702,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3337,Z6959,Z3337,Z3337⟩⟩,⟨⟨Z621,(R Z4568 u106 106),(R Z7720 u111 111),Z621⟩,⟨Z1464,(R Z5273 u106 106),Z1464,Z1464⟩,⟨(R (R Z2426 u48 48) u63 63),(R Z5828 u109 109),(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3568,Z7089,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3792,Z7265,(R u65 Z34 65)⟩,⟨(R Z964 u84 84),(R Z4801 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1788,Z5428,Z1788,Z1788⟩,⟨(R u20 Z2686 20),Z6807,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4063 u78 78),Z7416,(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),(R Z4925 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1919 u102 102) u109 109),Z5556,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u121 Z2957 121),Z6892,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z461,Z4360,(R Z7595 u116 116),Z461⟩,⟨Z1347,(R Z5043 u78 78),Z1347,Z1347⟩,⟨Z2198,(R (R Z5730 u102 102) u109 109),Z2198,Z2198⟩,⟨Z3386,Z7003,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z710 7),Z4602,Z7754,(R u7 Z710 7)⟩,⟨(R (R Z1577 u32 32) u63 63),Z5310,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R u121 Z2544 121),Z6715,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3610,Z7132,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3840,Z7295,(R u65 Z66 65)⟩,⟨(R u20 Z983 20),(R (R Z4838 u76 76) u102 102),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1821,(R (R Z5465 u106 106) u109 109),Z1821,Z1821⟩,⟨(R (R Z2770 u118 118) u125 125),Z6825,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4114 u78 78),Z7474,(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),(R Z4947 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1987 7),(R Z5654 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z6915 u116 116),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R Z541 u76 76),Z4416,(R Z7620 u111 111),(R Z541 u76 76)⟩,⟨Z1378,Z5205,Z1378,Z1378⟩,⟨(R Z2240 u111 111),(R (R Z5762 u106 106) u109 109),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3443,Z7046,Z3443,Z3443⟩⟩,⟨⟨Z758,Z4676,(R Z7800 u111 111),Z758⟩,⟨(R u127 Z1595 127),(R Z5353 u106 106),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6739,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3653,Z7158,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3915,(R Z7318 u116 116),(R u20 Z158 20)⟩,⟨Z1046,(R (R Z4857 u76 76) u102 102),Z1046,Z1046⟩,⟨Z1837,(R Z5486 u109 109),Z1837,Z1837⟩,⟨(R u127 Z2860 127),Z6850,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4260,(R Z7510 u116 116),(R u71 Z361 71)⟩,⟨(R u57 Z1244 57),(R Z4976 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2052 u48 48),Z5675,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u127 Z3255 127),Z6937,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z559,Z4502,(R Z7676 u116 116),Z559⟩,⟨Z1398,Z5252,Z1398,Z1398⟩,⟨(R Z2268 u48 48),(R Z5791 u109 109),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3509,Z7070,Z3509,Z3509⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4739 u76 76) u78 78),Z7823,(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),(R Z5376 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2651,Z6758,Z2651,Z2651⟩,⟨Z3710,Z7182,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,Z7191,(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R (R Z4745 u76 76) u78 78),Z7833,(R u65 Z854 65)⟩,⟨(R u65 Z1701 65),(R Z5382 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2658,Z6764,Z2658,Z2658⟩⟩,⟨⟨(R Z190 u84 84),(R Z3984 u76 76),(R Z7330 u116 116),(R Z190 u84 84)⟩,⟨Z1058,(R (R Z4864 u76 76) u106 106),Z1058,Z1058⟩,⟨Z1845,Z5500,Z1845,Z1845⟩,⟨(R u127 Z2866 127),(R Z6860 u111 111),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z366 71),Z4279,(R Z7520 u116 116),(R u71 Z366 71)⟩,⟨(R u121 Z1265 121),(R (R Z4994 u78 78) u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2062,(R Z5682 u109 109),Z2062,Z2062⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z6942,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨Z564,(R (R Z4524 u102 102) u109 109),Z7705,Z564⟩,⟨(R u20 Z1409 20),(R Z5259 u102 102),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5804,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3521,Z7075,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3763,Z7228,(R u65 Z23 65)⟩,⟨(R Z911 u84 84),(R Z4787 u76 76),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5410,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u20 Z2675 20),Z6789,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z265,(R Z4030 u76 76),Z7377,Z265⟩,⟨Z1103,(R Z4891 u76 76),Z1103,Z1103⟩,⟨Z1871,(R Z5539 u102 102),Z1871,Z1871⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z6879 u116 116),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4332 u106 106),Z7578,(R u65 Z427 65)⟩,⟨Z1316,(R (R Z5019 u78 78) u106 106),Z1316,Z1316⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R Z5712 u102 102) u106 106),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨Z3355,Z6971,Z3355,Z3355⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4576 u106 106),Z7737,(R (R Z650 u78 78) u109 109)⟩,⟨Z1484,Z5283,Z1484,Z1484⟩,⟨(R u112 Z2498 112),Z5853,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3575,(R Z7105 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3806,Z7273,(R u1 Z39 1)⟩,⟨(R u20 Z971 20),(R Z4809 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1796,(R Z5446 u109 109),Z1796,Z1796⟩,⟨(R (R Z2740 u54 54) u61 61),Z6812,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4080 u78 78) u102 102),(R Z7442 u116 116),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),(R Z4931 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1928,Z5572,Z1928,Z1928⟩,⟨Z3018,Z6897,Z3018,Z3018⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z4380 u102 102),Z7606,(R (R Z490 u76 76) u106 106)⟩,⟨Z1364,(R Z5049 u78 78),Z1364,Z1364⟩,⟨Z2217,(R Z5744 u102 102),Z2217,Z2217⟩,⟨Z3415,(R Z7025 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z720 7),(R Z4627 u109 109),(R Z7764 u116 116),(R u7 Z720 7)⟩,⟨(R u96 Z1582 96),Z5318,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2556,Z6724,Z2556,Z2556⟩,⟨Z3632,Z7141,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,Z7300,(R u65 Z71 65)⟩,⟨(R u20 Z988 20),(R Z4844 u76 76),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1826,(R Z5471 u106 106),Z1826,Z1826⟩,⟨Z2838,Z6834,Z2838,Z2838⟩⟩,⟨⟨Z334,Z4208,Z7489,Z334⟩,⟨(R Z1206 u32 32),(R Z4954 u78 78),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u7 Z1996 7),(R Z5660 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3060 121),Z6922,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z548,(R Z4475 u106 106),Z7637,Z548⟩,⟨Z1386,Z5216,Z1386,Z1386⟩,⟨Z2246,(R Z5774 u106 106),Z2246,Z2246⟩,⟨Z3451,Z7053,Z3451,Z3451⟩⟩,⟨⟨(R (R Z782 u32 32) u48 48),Z4695,Z7807,(R (R Z782 u32 32) u48 48)⟩,⟨(R u96 Z1640 96),Z5359,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2619,Z6744,Z2619,Z2619⟩,⟨Z3670,(R Z7165 u116 116),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3733,Z7198,(R u1 Z11 1)⟩,⟨Z873,(R (R Z4749 u76 76) u78 78),(R Z7838 u116 116),Z873⟩,⟨Z1718,Z5387,Z1718,Z1718⟩,⟨(R Z2662 u116 116),Z6770,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z194,(R Z3996 u76 76),Z7337,Z194⟩,⟨Z1073,(R Z4870 u76 76),Z1073,Z1073⟩,⟨Z1851,Z5506,Z1851,Z1851⟩,⟨Z2878,Z6864,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z370 71),Z4291,Z7533,(R u71 Z370 71)⟩,⟨(R u121 Z1274 121),(R Z4999 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2075,Z5693,Z2075,Z2075⟩,⟨Z3318,Z6948,Z3318,Z3318⟩⟩,⟨⟨Z569,(R Z4540 u102 102),(R Z7710 u116 116),Z569⟩,⟨Z1424,(R Z5264 u102 102),Z1424,Z1424⟩,⟨(R (R Z2318 u46 46) u61 61),Z5809,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3530,(R Z7079 u111 111),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3780,Z7249,(R u65 Z27 65)⟩,⟨Z915,(R (R Z4791 u76 76) u109 109),Z915,Z915⟩,⟨(R (R Z1763 u102 102) u106 106),Z5419,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u20 Z2679 20),Z6796,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨Z270,(R Z4040 u76 76),(R Z7386 u116 116),Z270⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z4896 u76 76),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1879,(R Z5546 u106 106),Z1879,Z1879⟩,⟨(R u57 Z2941 57),Z6885,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z436,Z4352,Z7588,Z436⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5027 u78 78),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5717 u102 102) u109 109),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3375,(R Z6980 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z657,(R Z4582 u106 106),(R Z7746 u116 116),Z657⟩,⟨(R (R Z1496 u94 94) u125 125),Z5300,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 Z2512 57),Z5858,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3591,(R Z7116 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R Z7280 u111 111),(R u1 Z43 1)⟩,⟨(R u20 Z975 20),(R (R Z4816 u76 76) u106 106),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1814,Z5451,Z1814,Z1814⟩,⟨Z2757,(R Z6816 u116 116),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4092 u78 78) u109 109),Z7455,(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R Z4937 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5577,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3032 57),Z6901,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z503,Z4399,Z7612,Z503⟩,⟨Z1369,Z5193,Z1369,Z1369⟩,⟨Z2225,(R Z5750 u102 102),Z2225,Z2225⟩,⟨Z3427,Z7038,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z733 71),(R Z4636 u109 109),Z7782,(R u71 Z733 71)⟩,⟨(R u127 (R u96 Z1586 96) 127),Z5323,(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6732,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3641,Z7148,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3864,(R Z7304 u111 111),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z992 20),(R (R (R Z4849 u76 76) u102 102) u106 106),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1830,Z5477,Z1830,Z1830⟩,⟨Z2852,Z6840,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z338 7),Z4220,Z7495,(R u7 Z338 7)⟩,⟨(R u96 Z1223 96),(R Z4961 u78 78),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u71 Z2013 71),(R Z5666 u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u64 Z3089 64),Z6926,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z552,Z4480,(R Z7650 u116 116),Z552⟩,⟨Z1390,(R Z5225 u106 106),Z1390,Z1390⟩,⟨Z2256,(R Z5779 u106 106),Z2256,Z2256⟩,⟨Z3469,Z7059,Z3469,Z3469⟩⟩,⟨⟨(R u112 (R u96 Z804 96) 112),Z4704,(R Z7813 u116 116),(R u112 (R u96 Z804 96) 112)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5364 u102 102),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2629,Z6749,Z2629,Z2629⟩,⟨Z3689,Z7173,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3739,Z7209,(R u1 Z15 1)⟩,⟨Z882,(R (R Z4774 u76 76) u106 106),Z882,Z882⟩,⟨Z1729,(R Z5393 u109 109),Z1729,Z1729⟩,⟨Z2667,Z6780,Z2667,Z2667⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4008 u76 76) u102 102),Z7353,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R Z4874 u76 76),Z1077,Z1077⟩,⟨Z1859,(R Z5524 u109 109),Z1859,Z1859⟩,⟨(R u64 Z2886 64),Z6869,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4303,(R Z7550 u116 116),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R (R Z5008 u78 78) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2086 57),Z5698,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3326,Z6955,Z3326,Z3326⟩⟩,⟨⟨Z605,(R Z4554 u106 106),(R Z7716 u116 116),Z605⟩,⟨Z1447,(R (R Z5269 u106 106) u109 109),Z1447,Z1447⟩,⟨Z2414,(R Z5823 u109 109),Z2414,Z2414⟩,⟨Z3563,Z7084,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3786,(R Z7255 u116 116),(R u65 Z31 65)⟩,⟨(R u20 Z926 20),(R Z4796 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1773,Z5425,Z1773,Z1773⟩,⟨Z2683,(R Z6804 u116 116),Z2683,Z2683⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4056 u78 78),Z7405,(R (R Z297 u78 78) u102 102)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z4921 u78 78),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1895,(R Z5551 u109 109),Z1895,Z1895⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6889,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z453,Z4356,Z7592,Z453⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z5033 u78 78) u109 109),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2189,(R Z5723 u102 102),Z2189,Z2189⟩,⟨Z3382,(R Z6990 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4591 u109 109),(R Z7751 u111 111),(R (R Z678 u30 30) u46 46)⟩,⟨Z1553,Z5305,Z1553,Z1553⟩,⟨(R u121 Z2538 121),Z5869,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3596,Z7128,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3835,(R Z7288 u116 116),(R u65 Z63 65)⟩,⟨(R u20 Z979 20),(R Z4822 u76 76),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1818,(R Z5461 u102 102),Z1818,Z1818⟩,⟨(R (R Z2766 u118 118) u125 125),Z6821,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4110 u78 78),Z7468,(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R Z4943 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1981 7),Z5582,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3046 121),Z6909,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z519,Z4408,(R Z7616 u116 116),Z519⟩,⟨Z1375,(R Z5198 u106 106),Z1375,Z1375⟩,⟨(R Z2237 u111 111),(R Z5757 u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3437,Z7043,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z745 71),(R Z4643 u109 109),(R Z7792 u116 116),(R u71 Z745 71)⟩,⟨Z1591,Z5337,Z1591,Z1591⟩,⟨Z2596,Z6736,Z2596,Z2596⟩,⟨Z3647,Z7154,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3881,Z7309,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1038,(R (R Z4854 u76 76) u102 102),Z1038,Z1038⟩,⟨Z1834,(R Z5483 u109 109),Z1834,Z1834⟩,⟨(R u127 Z2856 127),Z6844,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4244,Z7503,(R u7 Z342 7)⟩,⟨Z1235,(R (R Z4971 u78 78) u109 109),Z1235,Z1235⟩,⟨Z2030,(R Z5670 u106 106),Z2030,Z2030⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z6933,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z556,Z4496,Z7673,Z556⟩,⟨Z1394,(R Z5247 u102 102),Z1394,Z1394⟩,⟨(R Z2263 u48 48),(R Z5784 u106 106),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3501,Z7063,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4734 u76 76) u78 78),Z7819,(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),(R Z5371 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2635,Z6754,Z2635,Z2635⟩,⟨Z3696,Z7177,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3753,Z7220,(R u65 Z19 65)⟩,⟨Z907,(R Z4781 u76 76),Z907,Z907⟩,⟨Z1735,Z5405,Z1735,Z1735⟩,⟨Z2671,Z6785,Z2671,Z2671⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4014 u76 76),(R Z7359 u111 111),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4880 u76 76) u109 109),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1867 u116 116),Z5529,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2897,Z6873,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z418 65),Z4316,(R Z7566 u116 116),(R u65 Z418 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5015 u78 78) u106 106),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u57 Z2100 57),Z5703,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3339,Z6960,Z3339,Z3339⟩⟩,⟨⟨Z623,(R Z4570 u106 106),(R Z7721 u116 116),Z623⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5274 u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2427 u63 63),(R Z5830 u109 109),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3569,Z7096,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z35,Z3795,Z7266,Z35⟩,⟨(R Z966 u84 84),(R (R Z4803 u76 76) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1789,Z5429,Z1789,Z1789⟩,⟨Z2687,Z6808,Z2687,Z2687⟩⟩,⟨⟨(R u7 Z306 7),(R Z4064 u78 78),Z7417,(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R (R Z4926 u78 78) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1921 u102 102) u109 109),Z5557,(R (R Z1921 u102 102) u109 109),(R (R Z1921 u102 102) u109 109)⟩,⟨(R u121 Z2961 121),Z6893,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z462,Z4362,Z7596,Z462⟩,⟨Z1349,(R Z5044 u78 78),Z1349,Z1349⟩,⟨Z2204,(R Z5738 u102 102),Z2204,Z2204⟩,⟨Z3388,(R Z7007 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z713 7),Z4604,Z7755,(R u7 Z713 7)⟩,⟨(R (R Z1578 u32 32) u63 63),Z5313,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R u121 Z2547 121),Z6716,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3611,Z7133,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3841,Z7296,(R u65 Z67 65)⟩,⟨(R u20 Z984 20),(R (R Z4839 u76 76) u106 106),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1822,(R Z5467 u106 106),Z1822,Z1822⟩,⟨(R Z2771 u125 125),Z6829,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4115 u78 78),(R Z7476 u111 111),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),(R Z4948 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1990 7),(R (R Z5655 u102 102) u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6918,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4469 u102 102),(R Z7621 u116 116),(R Z543 u76 76)⟩,⟨Z1379,Z5206,Z1379,Z1379⟩,⟨(R Z2241 u111 111),(R (R Z5763 u106 106) u109 109),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3445,Z7048,Z3445,Z3445⟩⟩,⟨⟨Z759,Z4680,(R Z7801 u116 116),Z759⟩,⟨(R u127 Z1597 127),Z5354,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6740,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3656,Z7159,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3939,Z7320,(R u20 Z161 20)⟩,⟨Z1047,(R (R Z4859 u76 76) u106 106),Z1047,Z1047⟩,⟨Z1838,Z5494,Z1838,Z1838⟩,⟨(R u127 Z2862 127),Z6856,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z362 71),Z4266,Z7512,(R u71 Z362 71)⟩,⟨(R u57 Z1245 57),(R Z4977 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2053,Z5676,Z2053,Z2053⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z6938,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z560,Z4504,(R Z7683 u116 116),Z560⟩,⟨(R u20 Z1402 20),Z5253,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u112 Z2273 112),(R Z5792 u109 109),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3512,Z7071,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4740 u76 76) u78 78) u102 102),(R Z7824 u111 111),(R u65 Z847 65)⟩,⟨(R u65 Z1694 65),(R Z5377 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2652,Z6759,Z2652,Z2652⟩,⟨Z3712,(R Z7186 u116 116),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3725,Z7192,(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R (R Z4746 u76 76) u78 78),(R Z7834 u111 111),(R u65 Z856 65)⟩,⟨(R u65 Z1703 65),Z5384,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,Z6765,Z2659,Z2659⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z3988 u76 76),Z7332,(R (R Z191 u76 76) u84 84)⟩,⟨Z1067,(R (R Z4865 u76 76) u106 106),Z1067,Z1067⟩,⟨Z1846,Z5501,Z1846,Z1846⟩,⟨(R u127 Z2868 127),(R Z6861 u116 116),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z367 71),Z4280,Z7521,(R u71 Z367 71)⟩,⟨(R u121 Z1268 121),(R Z4996 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 Z2064 112),(R Z5683 u109 109),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6944 u116 116),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z565,(R Z4532 u102 102),Z7706,Z565⟩,⟨Z1410,(R (R Z5260 u102 102) u109 109),Z1410,Z1410⟩,⟨Z2310,Z5805,Z2310,Z2310⟩,⟨Z3522,Z7076,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3775,Z7232,(R u65 Z24 65)⟩,⟨(R Z912 u84 84),(R (R Z4788 u76 76) u102 102),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5412,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u20 Z2676 20),(R Z6791 u116 116),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z267,(R Z4032 u76 76),Z7383,Z267⟩,⟨Z1105,(R Z4892 u76 76),Z1105,Z1105⟩,⟨Z1873,(R Z5540 u102 102),Z1873,Z1873⟩,⟨(R (R Z2929 u116 116) u128 128),(R (R Z6881 u111 111) u116 116),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4340 u109 109),Z7582,(R u65 Z428 65)⟩,⟨Z1317,(R (R Z5021 u78 78) u109 109),Z1317,Z1317⟩,⟨Z2145,(R (R Z5713 u102 102) u106 106),Z2145,Z2145⟩,⟨Z3359,Z6972,Z3359,Z3359⟩⟩,⟨⟨(R Z651 u109 109),(R Z4578 u106 106),(R Z7739 u116 116),(R Z651 u109 109)⟩,⟨Z1485,(R Z5287 u109 109),Z1485,Z1485⟩,⟨(R (R u112 (R Z2505 u111 111) 112) u128 128),Z5854,(R (R u112 (R Z2505 u111 111) 112) u128 128),(R (R u112 (R Z2505 u111 111) 112) u128 128)⟩,⟨Z3577,Z7107,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3808,(R Z7276 u116 116),(R u1 Z40 1)⟩,⟨(R u20 Z972 20),(R Z4810 u76 76),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1797,Z5448,Z1797,Z1797⟩,⟨(R (R Z2741 u54 54) u61 61),Z6813,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4083 u78 78) u106 106),Z7447,(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R Z4932 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1931,Z5573,Z1931,Z1931⟩,⟨(R u57 Z3020 57),(R Z6898 u111 111),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4384 u106 106),Z7607,(R (R Z491 u78 78) u106 106)⟩,⟨Z1365,(R Z5051 u78 78),Z1365,Z1365⟩,⟨Z2219,(R Z5745 u102 102),Z2219,Z2219⟩,⟨Z3422,Z7026,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z722 7),(R Z4628 u109 109),(R (R Z7766 u111 111) u116 116),(R u7 Z722 7)⟩,⟨(R u127 (R u96 Z1583 96) 127),(R Z5319 u109 109),(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨Z2560,Z6725,Z2560,Z2560⟩,⟨Z3633,Z7145,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3861,Z7301,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z989 20),(R Z4845 u76 76),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1827,(R Z5473 u109 109),Z1827,Z1827⟩,⟨Z2848,Z6835,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z335 7),(R Z4212 u102 102),Z7490,(R u7 Z335 7)⟩,⟨(R u96 Z1210 96),(R (R Z4956 u78 78) u106 106),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u7 Z1997 7),(R Z5661 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,Z6923,Z3071,Z3071⟩⟩,⟨⟨Z549,(R Z4476 u106 106),Z7639,Z549⟩,⟨Z1387,Z5218,Z1387,Z1387⟩,⟨Z2250,(R Z5775 u106 106),Z2250,Z2250⟩,⟨Z3454,Z7055,Z3454,Z3454⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z4696,Z7808,(R (R Z783 u32 32) u48 48)⟩,⟨(R u96 Z1649 96),Z5360,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2620,(R Z6745 u111 111),Z2620,Z2620⟩,⟨Z3672,(R Z7167 u111 111),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,(R Z7199 u111 111),(R u1 Z12 1)⟩,⟨(R u20 Z875 20),(R Z4768 u76 76),(R (R Z7840 u111 111) u116 116),(R u20 Z875 20)⟩,⟨Z1723,Z5388,Z1723,Z1723⟩,⟨(R Z2663 u116 116),Z6772,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4002 u76 76),(R Z7341 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1074,(R Z4871 u76 76),Z1074,Z1074⟩,⟨Z1853,(R Z5521 u102 102),Z1853,Z1853⟩,⟨(R u64 Z2883 64),Z6865,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨Z386,Z4292,(R Z7537 u116 116),Z386⟩,⟨(R u121 Z1276 121),(R Z5000 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u112 Z2076 112),Z5694,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3319,Z6949,Z3319,Z3319⟩⟩,⟨⟨Z570,(R Z4544 u102 102),Z7712,Z570⟩,⟨(R u96 Z1427 96),(R Z5265 u102 102),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5811,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3531,(R Z7080 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3782,Z7251,(R u65 Z28 65)⟩,⟨(R Z916 u84 84),(R Z4793 u76 76),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5420 u102 102),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2680,Z6799,Z2680,Z2680⟩⟩,⟨⟨Z271,(R Z4041 u76 76),Z7387,Z271⟩,⟨(R Z1125 u118 118),(R Z4898 u76 76),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1885,(R Z5547 u106 106),Z1885,Z1885⟩,⟨(R u57 Z2945 57),Z6886,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z440,Z4353,Z7589,Z440⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5030 u78 78) u109 109),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R Z2160 u58 58),(R Z5719 u102 102),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3376,Z6983,Z3376,Z3376⟩⟩,⟨⟨Z663,(R Z4583 u106 106),Z7748,Z663⟩,⟨(R (R Z1497 u94 94) u125 125),Z5301,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2516 57),Z5860,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3593,Z7118,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R Z7281 u116 116),(R u1 Z44 1)⟩,⟨(R u20 Z976 20),(R Z4817 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1815,Z5452,Z1815,Z1815⟩,⟨Z2758,Z6817,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z321 71),(R Z4100 u78 78),Z7461,(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R Z4940 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5578,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3033 57),Z6902,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z514,Z4402,Z7613,Z514⟩,⟨Z1370,Z5194,Z1370,Z1370⟩,⟨Z2230,(R (R Z5753 u106 106) u109 109),Z2230,Z2230⟩,⟨Z3428,Z7040,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z736 71),(R Z4639 u109 109),Z7783,(R u71 Z736 71)⟩,⟨(R u127 (R u96 Z1588 96) 127),Z5324,(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨(R Z2584 u58 58),Z6733,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3642,(R Z7149 u111 111),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,(R Z7305 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z994 20),(R (R Z4850 u76 76) u102 102),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1831,Z5478,Z1831,Z1831⟩,⟨(R u127 Z2853 127),Z6841,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4224 u109 109),Z7497,(R u7 Z339 7)⟩,⟨Z1224,(R Z4962 u78 78),Z1224,Z1224⟩,⟨(R u71 Z2016 71),(R Z5667 u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3095 u58 58),Z6927,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z553,(R Z4482 u109 109),Z7654,Z553⟩,⟨Z1391,Z5229,Z1391,Z1391⟩,⟨Z2257,(R Z5780 u106 106),Z2257,Z2257⟩,⟨Z3470,Z7060,Z3470,Z3470⟩⟩,⟨⟨Z811,Z4712,(R (R Z7815 u111 111) u116 116),Z811⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5368 u102 102),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2631,Z6751,Z2631,Z2631⟩,⟨Z3690,Z7174,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3741,Z7211,(R u1 Z16 1)⟩,⟨Z895,(R Z4775 u76 76),Z895,Z895⟩,⟨Z1731,(R Z5394 u109 109),Z1731,Z1731⟩,⟨Z2668,Z6781,Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4010 u76 76) u106 106),Z7354,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R (R Z4877 u76 76) u109 109),Z1079,Z1079⟩,⟨Z1862,Z5526,Z1862,Z1862⟩,⟨Z2888,Z6870,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z398 1),Z4304,(R Z7555 u116 116),(R u1 Z398 1)⟩,⟨Z1282,(R (R Z5009 u78 78) u102 102),Z1282,Z1282⟩,⟨(R u57 Z2089 57),Z5699,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3327,(R Z6956 u111 111),Z3327,Z3327⟩⟩,⟨⟨Z609,(R (R Z4558 u106 106) u109 109),Z7718,Z609⟩,⟨Z1458,(R Z5271 u106 106),Z1458,Z1458⟩,⟨(R Z2423 u48 48),(R Z5825 u109 109),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3564,Z7087,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3787,Z7259,(R u65 Z32 65)⟩,⟨Z943,(R Z4797 u76 76),Z943,Z943⟩,⟨Z1777,Z5426,Z1777,Z1777⟩,⟨(R u20 Z2684 20),Z6805,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4059 u78 78),Z7412,(R (R Z298 u78 78) u102 102)⟩,⟨Z1129,(R Z4922 u78 78),Z1129,Z1129⟩,⟨Z1897,Z5553,Z1897,Z1897⟩,⟨(R u121 Z2955 121),Z6890,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z456,Z4358,Z7593,Z456⟩,⟨Z1341,(R (R Z5034 u78 78) u109 109),Z1341,Z1341⟩,⟨Z2194,(R (R Z5727 u102 102) u109 109),Z2194,Z2194⟩,⟨Z3384,Z6995,Z3384,Z3384⟩⟩,⟨⟨Z705,(R Z4592 u109 109),(R Z7752 u116 116),Z705⟩,⟨Z1564,Z5307,Z1564,Z1564⟩,⟨(R u121 Z2541 121),Z6713,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3608,Z7130,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3837,(R (R Z7290 u111 111) u116 116),(R u65 Z64 65)⟩,⟨(R u20 Z980 20),(R Z4823 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1819,(R Z5462 u102 102),Z1819,Z1819⟩,⟨(R (R Z2767 u118 118) u125 125),Z6822,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4111 u78 78),Z7469,(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R (R Z4944 u78 78) u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1984 7),Z5584,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3047 121),Z6911,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z535,Z4412,Z7618,Z535⟩,⟨Z1376,Z5199,Z1376,Z1376⟩,⟨(R Z2238 u111 111),(R Z5758 u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3439,Z7044,Z3439,Z3439⟩⟩,⟨⟨(R u71 Z748 71),(R Z4644 u109 109),Z7798,(R u71 Z748 71)⟩,⟨(R u127 Z1592 127),Z5338,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6737,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3649,(R Z7155 u111 111),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z141,Z3889,Z7311,Z141⟩,⟨Z1041,(R (R Z4855 u76 76) u102 102),Z1041,Z1041⟩,⟨Z1835,(R Z5484 u109 109),Z1835,Z1835⟩,⟨Z2857,(R Z6846 u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z343 7),Z4248,Z7506,(R u7 Z343 7)⟩,⟨(R u57 Z1239 57),(R Z4973 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2042,(R Z5672 u109 109),Z2042,Z2042⟩,⟨(R (R Z3120 u122 122) u128 128),Z6934,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z557,Z4498,Z7674,Z557⟩,⟨(R u20 Z1396 20),(R Z5248 u106 106),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R Z2264 u48 48),(R Z5786 u106 106),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3503,Z7064,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4736 u76 76) u78 78),(R Z7820 u111 111),(R u65 Z840 65)⟩,⟨(R u1 Z1672 1),(R Z5373 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2637,Z6756,Z2637,Z2637⟩,⟨Z3707,Z7178,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3754,Z7221,(R u65 Z20 65)⟩,⟨Z908,(R Z4782 u76 76),Z908,Z908⟩,⟨Z1738,Z5406,Z1738,Z1738⟩,⟨Z2672,Z6786,Z2672,Z2672⟩⟩,⟨⟨Z247,(R (R Z4020 u76 76) u109 109),Z7364,Z247⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4881 u76 76) u109 109),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1868 u116 116),Z5530,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2914,Z6874,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z421 65),Z4322,Z7568,(R u65 Z421 65)⟩,⟨(R Z1312 u58 58),(R (R Z5016 u78 78) u106 106),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u57 Z2102 57),Z5705,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3351,Z6961,Z3351,Z3351⟩⟩,⟨⟨Z625,(R Z4571 u106 106),(R Z7728 u116 116),Z625⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5275 u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u112 (R u110 Z2491 110) 112),(R Z5832 u109 109),(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩,⟨Z3570,Z7097,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3801,Z7267,(R u1 Z36 1)⟩,⟨(R Z967 u84 84),(R Z4804 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1790,(R Z5443 u102 102),Z1790,Z1790⟩,⟨Z2719,Z6809,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z312 7),(R Z4068 u78 78),(R Z7421 u116 116),(R u7 Z312 7)⟩,⟨(R u7 Z1139 7),(R (R Z4927 u78 78) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1922 u102 102) u109 109),(R Z5560 u109 109),(R (R Z1922 u102 102) u109 109),(R (R Z1922 u102 102) u109 109)⟩,⟨(R u121 Z2962 121),Z6894,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),Z4364,Z7599,(R (R Z487 u76 76) u78 78)⟩,⟨Z1358,(R Z5045 u78 78),Z1358,Z1358⟩,⟨Z2207,(R Z5740 u102 102),Z2207,Z2207⟩,⟨Z3390,Z7016,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z714 7),Z4610,(R Z7756 u111 111),(R u7 Z714 7)⟩,⟨(R Z1579 u63 63),Z5315,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2548 121),Z6718,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3612,(R Z7134 u111 111),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,Z7297,(R u65 Z68 65)⟩,⟨(R u20 Z985 20),(R Z4840 u76 76),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1823,(R Z5468 u106 106),Z1823,Z1823⟩,⟨Z2825,Z6831,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z331 71),(R Z4116 u78 78),(R Z7477 u116 116),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),(R Z4949 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1992 7),(R Z5657 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6919,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4472 u102 102),Z7623,(R Z544 u76 76)⟩,⟨Z1381,(R Z5211 u102 102),Z1381,Z1381⟩,⟨Z2242,(R (R Z5764 u106 106) u109 109),Z2242,Z2242⟩,⟨Z3446,Z7049,Z3446,Z3446⟩⟩,⟨⟨Z769,Z4684,Z7802,Z769⟩,⟨(R u127 Z1598 127),(R Z5355 u109 109),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6741,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3661,(R Z7161 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z163,(R (R Z3974 u76 76) u78 78),Z7322,Z163⟩,⟨Z1049,(R (R (R Z4860 u76 76) u106 106) u109 109),Z1049,Z1049⟩,⟨Z1839,Z5496,Z1839,Z1839⟩,⟨Z2863,Z6857,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z363 71),(R Z4272 u102 102),Z7513,(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),(R (R Z4991 u78 78) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2054 u48 48),Z5677,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6939,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z561,Z4505,Z7691,Z561⟩,⟨(R u20 Z1403 20),Z5255,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u112 Z2274 112),(R Z5793 u109 109),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3515,Z7072,Z3515,Z3515⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4741 u76 76) u78 78) u106 106),(R Z7825 u116 116),(R u65 Z849 65)⟩,⟨(R u65 Z1695 65),(R Z5378 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2655,Z6760,Z2655,Z2655⟩,⟨Z3713,Z7188,Z3713,Z3713⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35628 ok35628)
