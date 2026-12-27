import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s31104 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 442379) (lf 90117) (lf 90117)) (node (lf 11476967587) (lf 909815090625380360) (lf 11476967587) (lf 11476967587)) (node (lf 1026937276495052932) (lf 6789140491931134230550) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1957999) (lf 7969930289725995352120) (lf 1957999) (lf 1957999))) (node (node (lf 81000833945388945089052676) (lf 10469425180) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129204361732267) (lf 1044942872669356040) (lf 129204361732267) (lf 129204361732267)) (node (lf 1495239061920104460) (lf 7674674281662374150170) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3326223)) (node (node (lf 46732801187861) (lf 112162668904506) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719405) (lf 6789149493632830849036) (lf 3288719405) (lf 3288719405)) (node (lf 6107586627) (lf 8191120070829955956772) (lf 6107586627) (lf 6107586627)) (lf 3195205)) (node (node (lf 18143888187405) (lf 16108044394) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559221) (lf 6125057704176870785044) (lf 12953559221) (lf 12953559221)) (node (lf 5973352481) (lf 7969903258232626429990) (lf 5973352481) (lf 5973352481)) (lf 3457387))) (node (node (node (lf 1204359) (lf 9328967752) (lf 1204359) (lf 1204359)) (node (lf 810742502000967812) (lf 765703198936973320) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933166964805) (lf 7674638250666331865110) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507192074449) (lf 7969930296323065118788) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 647199) (lf 11543167020) (lf 647199) (lf 647199)) (node (lf 1351106279510458404) (lf 999917870841004040) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130306155323533) (lf 8560027928508030550048) (lf 130306155323533) (lf 130306155323533)) (lf 3326235)) (node (node (lf 7822230220957683957892) (lf 1053958873923010644) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959857203) (lf 7453277316283856453644) (lf 3959857203) (lf 3959857203)) (node (lf 48934106587207) (lf 8781478931584518651940) (lf 48934106587207) (lf 48934106587207)) (lf 3375437)) (node (node (lf 103914386137229) (lf 1044912086343319560) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575611) (lf 8560054943508725055508) (lf 12953575611) (lf 12953575611)) (node (lf 128108474179749) (lf 8560172049193664806954) (lf 128108474179749) (lf 128108474179749)) (lf 3449251))) (node (node (node (lf 4630618117) (lf 131955623100427) (lf 4630618117) (lf 4630618117)) (node (lf 11208507526) (lf 936842186350477320) (lf 11208507526) (lf 11208507526)) (node (lf 48933703852041) (lf 7969885235038023893014) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941693) (lf 8191291228506517274698) (lf 1941693) (lf 1941693))) (node (node (lf 1695919) (lf 102266661453876) (lf 1695919) (lf 1695919)) (node (lf 130304007577741) (lf 7453151215494289850380) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731147) (lf 7231952427191074488352) (lf 7449731147) (lf 7449731147)) (lf 3195179)) (node (node (lf 14563942549) (lf 15301640264) (lf 14563942549) (lf 14563942549)) (node (lf 103366241058964) (lf 8560172032700990390284) (lf 103366241058964) (lf 103366241058964)) (node (lf 52232909840411) (lf 8781415882289246978086) (lf 52232909840411) (lf 52232909840411)) (lf 3539285)) (node (node (lf 4228112407) (lf 1071938082556772360) (lf 4228112407) (lf 4228112407)) (node (lf 869299194305118384) (lf 7674728321559367811092) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1908841) (lf 7969876242132420296752) (lf 1908841) (lf 1908841)) (lf 85770967367708))) (node (node (node (lf 1630343) (lf 131956696973323) (lf 1630343) (lf 1630343)) (node (lf 3825508361) (lf 936849882931986440) (lf 3825508361) (lf 3825508361)) (node (lf 129207314784459) (lf 6125057707475405668378) (lf 129207314784459) (lf 129207314784459)) (lf 3178761)) (node (node (lf 11879587985) (lf 128654940913716) (lf 11879587985) (lf 11879587985)) (node (lf 7449468971) (lf 7674539165976971395084) (lf 7449468971) (lf 7449468971)) (node (lf 5436465225) (lf 6272640672762163413028) (lf 5436465225) (lf 5436465225)) (lf 3522869)) (node (node (lf 102815008792731) (lf 128657088397396) (lf 102815008792731) (lf 102815008792731)) (node (lf 1414164371814629418) (lf 7674521155976508391444) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853149) (lf 8560118003799113007142) (lf 14832853149) (lf 14832853149)) (lf 3408225)) (node (node (lf 2214830097) (lf 720660604922314760) (lf 2214830097) (lf 2214830097)) (node (lf 46734412161093) (lf 6051225692985136201750) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407411765419) (lf 7305793459875714990136) (lf 131407411765419) (lf 131407411765419)) (lf 98965106638900)))) (node (node (node (node (lf 286731) (lf 131953878056971) (lf 286731) (lf 286731)) (node (lf 3020202019) (lf 1044923081459761160) (lf 3020202019) (lf 3020202019)) (node (lf 47833655337027) (lf 8560027923010472411158) (lf 47833655337027) (lf 47833655337027)) (node (lf 1648378493627121710) (lf 8560289150480558047288) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 112711552966797) (lf 10469572636) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167055019) (lf 972886377069330440) (lf 129205167055019) (lf 129205167055019)) (node (lf 121510062301387) (lf 7674728324857902694426) (lf 121510062301387) (lf 121510062301387)) (lf 3277077)) (node (node (lf 12147925139) (lf 125356808634426) (lf 12147925139) (lf 12147925139)) (node (lf 132504104607919) (lf 7674593209172499939340) (lf 132504104607919) (lf 132504104607919)) (node (lf 1531272257522516036) (lf 7453277329477995986980) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3211591)) (node (node (lf 1279039888305586188) (lf 720652908340805640) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12685058205) (lf 6272640663966070390804) (lf 12685058205) (lf 12685058205)) (node (lf 6913040483) (lf 8560226090190170095654) (lf 6913040483) (lf 6913040483)) (lf 3244399))) (node (node (node (lf 1335435) (lf 1105992) (lf 1335435) (lf 1335435)) (node (lf 8412526040113556504708) (lf 882796790993436680) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874311) (lf 7969822184643240591382) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507057856689) (lf 8560289157077627813956) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1187975) (lf 1053947877464555564) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 1071984262045827080) (lf 97318390292645) (lf 97318390292645)) (node (lf 8117504253868195217548) (lf 7305658338692754096160) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3490077)) (node (node (lf 10256632915856606773254) (lf 1053967670016032868) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3691405347) (lf 7010591487311040937996) (lf 3691405347) (lf 3691405347)) (node (lf 47834326425623) (lf 7969903257133114802212) (lf 47834326425623) (lf 47834326425623)) (lf 3490125)) (node (node (lf 8117414157133615939732) (lf 720657306387382280) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819325087) (lf 7453277320681902964756) (lf 12819325087) (lf 12819325087)) (node (lf 129757741613220) (lf 8191264189316566958122) (lf 129757741613220) (lf 129757741613220)) (lf 3383707))) (node (node (node (lf 11074117765) (lf 119855827861590) (lf 11074117765) (lf 11074117765)) (node (lf 3825524773) (lf 855780690384781320) (lf 3825524773) (lf 3825524773)) (node (lf 1663051) (lf 7674755344256643710998) (lf 1663051) (lf 1663051)) (node (lf 1958079) (lf 8781695128555888640080) (lf 1958079) (lf 1958079))) (node (node (lf 2214731789) (lf 12886376500) (lf 2214731789) (lf 2214731789)) (node (lf 8707709976289488486564) (lf 8559955859918876213260) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448523) (lf 7305766425083811184672) (lf 14027448523) (lf 14027448523)) (lf 3326251)) (node (node (lf 118757994446996) (lf 116561923440716) (lf 118757994446996) (lf 118757994446996)) (node (lf 34638441930775) (lf 8191246158425383026700) (lf 34638441930775) (lf 34638441930775)) (node (lf 1558295504352788506) (lf 7453277330577507614758) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3473751)) (node (node (lf 10805829783) (lf 747680004065902600) (lf 10805829783) (lf 10805829783)) (node (lf 869298094524989600) (lf 7674737328758622568468) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7047258185) (lf 7969885249331675054128) (lf 7047258185) (lf 7047258185)) (lf 10469212171))) (node (node (node (lf 221195) (lf 128651921014886) (lf 221195) (lf 221195)) (node (lf 7046897713) (lf 1071957873766367240) (lf 7046897713) (lf 7046897713)) (node (lf 129207314768067) (lf 7231871359099246788634) (lf 129207314768067) (lf 129207314768067)) (lf 3326217)) (node (node (lf 1204243) (lf 1572918) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 6493974566855176880140) (lf 11879702699) (lf 11879702699)) (node (lf 132505178595533) (lf 7231871364596804927524) (lf 132505178595533) (lf 132505178595533)) (lf 3359035)) (node (node (lf 102815008776339) (lf 835670) (lf 102815008776339) (lf 102815008776339)) (node (lf 105016045559963) (lf 6493947549655459119124) (lf 105016045559963) (lf 105016045559963)) (node (lf 995415378645057692) (lf 8781505954281794551846) (lf 995415378645057692) (lf 995415378645057692)) (lf 3391845)) (node (node (lf 12953329823) (lf 891797393312530440) (lf 12953329823) (lf 12953329823)) (node (lf 46734412128261) (lf 7010456384819777716246) (lf 46734412128261) (lf 46734412128261)) (node (lf 129758144315562) (lf 8560172056890246201400) (lf 129758144315562) (lf 129758144315562)) (lf 1053941275965161483)))) (node (node (node (node (lf 548899) (lf 12483387450) (lf 548899) (lf 548899)) (node (lf 3557072901) (lf 792723697592205320) (lf 3557072901) (lf 3557072901)) (node (lf 98531217785703672605851654) (lf 7305658333195195957270) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507192090831) (lf 7674737351848366751806) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7527046286980976582794) (lf 119857237147676) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8633913991695816810634) (lf 936859778536783880) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 130305886871749) (lf 8191246166121964421146) (lf 130305886871749) (lf 130305886871749)) (lf 3227927)) (node (node (lf 10537312389) (lf 116561118134344) (lf 10537312389) (lf 10537312389)) (node (lf 132504104607889) (lf 7231889365801174908940) (lf 132504104607889) (lf 132504104607889)) (node (lf 121510599237829) (lf 7010591500505180471332) (lf 121510599237829) (lf 121510599237829)) (lf 3342663)) (node (node (lf 121506840682651) (lf 792710503452475400) (lf 121506840682651) (lf 121506840682651)) (node (lf 34638576148527) (lf 7305658332095684329492) (lf 34638576148527) (lf 34638576148527)) (node (lf 6913024035) (lf 8781623047872106397734) (lf 6913024035) (lf 6913024035)) (lf 3342703))) (node (node (node (lf 1597603) (lf 112159246565452) (lf 1597603) (lf 1597603)) (node (lf 6912532515) (lf 972868784883023880) (lf 6912532515) (lf 6912532515)) (node (lf 57729259986953) (lf 7969849206241004863510) (lf 57729259986953) (lf 57729259986953)) (node (lf 1085498367919587504) (lf 8781560015069509140550) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1302667) (lf 116559775957036) (lf 1302667) (lf 1302667)) (node (lf 103915460059301) (lf 6051198665889813790732) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854109071898083468) (lf 7305676353091263610912) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3244321)) (node (node (lf 86871553228934) (lf 15705047146) (lf 86871553228934) (lf 86871553228934)) (node (lf 1387137825643986964) (lf 7674674273965792755724) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1777753) (lf 8781623046772594769956) (lf 1777753) (lf 1777753)) (lf 3244369)) (node (node (lf 1302559) (lf 828743699054886920) (lf 1302559) (lf 1302559)) (node (lf 106115691421857) (lf 7231952420594004721684) (lf 106115691421857) (lf 106115691421857)) (node (lf 57731273252903) (lf 7305739412282139934768) (lf 57731273252903) (lf 57731273252903)) (lf 112159246352395))) (node (node (node (lf 13221798021) (lf 704523) (lf 13221798021) (lf 13221798021)) (node (lf 3288653833) (lf 936845484885409800) (lf 3288653833) (lf 3288653833)) (node (lf 99739700883462732043010058) (lf 8560262110191096102934) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3162371)) (node (node (lf 3288473609) (lf 112162266251316) (lf 3288473609) (lf 3288473609)) (node (lf 8707709976289488437388) (lf 7453160222693544607756) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893198023) (lf 7674737335355692335136) (lf 13893198023) (lf 13893198023)) (lf 3457325)) (node (node (lf 118759605141652) (lf 13691043916) (lf 118759605141652) (lf 118759605141652)) (node (lf 11437260579666835947558) (lf 7969930265536739541004) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 122610245001371) (lf 8781442903887011250214) (lf 122610245001371) (lf 122610245001371)) (lf 3359067)) (node (node (lf 12819095707) (lf 882787994900283400) (lf 12819095707) (lf 12819095707)) (node (lf 5033746499) (lf 8560199058696801173524) (lf 5033746499) (lf 5033746499)) (node (lf 1908964) (lf 7969903263730184568880) (lf 1908964) (lf 1908964)) (lf 918828887084204043))) (node (node (node (lf 1269899) (lf 131957099675659) (lf 1269899) (lf 1269899)) (node (lf 1400875) (lf 972881979022753800) (lf 1400875) (lf 1400875)) (node (lf 8634058123378647646346) (lf 6789167515727921758234) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3260685)) (node (node (lf 5570224147) (lf 704566) (lf 5570224147) (lf 5570224147)) (node (lf 11745452199) (lf 7969714092754625363980) (lf 11745452199) (lf 11745452199)) (node (lf 1080978823360118928) (lf 7969741127546529169444) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3506491)) (node (node (lf 8043492070650799079562) (lf 14630568026) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 104466222637210) (lf 7969687075554907602964) (lf 104466222637210) (lf 104466222637210)) (node (lf 14967070927) (lf 7969876236634862157862) (lf 14967070927) (lf 14967070927)) (lf 3539301)) (node (node (lf 12953329809) (lf 738678302235164680) (lf 12953329809) (lf 12953329809)) (node (lf 125907840311491) (lf 7010483406417541988374) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906726093) (lf 7969885253729721565240) (lf 15906726093) (lf 15906726093)) (lf 12080021515)))) (node (node (node (node (lf 1204357) (lf 1572999) (lf 1204357) (lf 1204357)) (node (lf 125906229436579) (lf 936838887815544840) (lf 125906229436579) (lf 125906229436579)) (node (lf 113263053914246) (lf 7305676347593705472022) (lf 113263053914246) (lf 113263053914246)) (node (lf 16040943823) (lf 7969885260326791331908) (lf 16040943823) (lf 16040943823))) (node (node (lf 385041) (lf 16107405340) (lf 385041) (lf 385041)) (node (lf 26941055131685) (lf 972891874627551240) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301381) (lf 6272631663363885400096) (lf 121510062301381) (lf 121510062301381)) (lf 3162395)) (node (node (lf 14295408773) (lf 13691781196) (lf 14295408773) (lf 14295408773)) (node (lf 8855301943827497320592) (lf 6789194529629104635916) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 120960776315076) (lf 7674674287159932289060) (lf 120960776315076) (lf 120960776315076)) (lf 3244363)) (node (node (lf 103914386186381) (lf 909804095508938760) (lf 103914386186381) (lf 103914386186381)) (node (lf 1432179319744348190) (lf 8560036929110215540756) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1603338648727339044) (lf 7969822195638356869162) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3424627))) (node (node (node (lf 2483101701) (lf 13691314252) (lf 2483101701) (lf 2483101701)) (node (lf 56628540137507) (lf 792726996127137800) (lf 56628540137507) (lf 56628540137507)) (node (lf 57730333745221) (lf 7969876227838769135638) (lf 57730333745221) (lf 57730333745221)) (node (lf 811091) (lf 8191327255104513048646) (lf 811091) (lf 811091))) (node (node (lf 1433735) (lf 11543560236) (lf 1433735) (lf 1433735)) (node (lf 103915728511141) (lf 6789068428839538032652) (lf 103915728511141) (lf 103915728511141)) (node (lf 6376005711) (lf 7305703374689027883040) (lf 6376005711) (lf 6376005711)) (lf 3260711)) (node (node (lf 12416458903) (lf 14227767368) (lf 12416458903) (lf 12416458903)) (node (lf 101716973625493) (lf 8560145011103226118156) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973385289) (lf 7305676356389798494246) (lf 5973385289) (lf 5973385289)) (lf 3391829)) (node (node (lf 6375612447) (lf 936830091722391560) (lf 6375612447) (lf 6375612447)) (node (lf 106115557171377) (lf 7969822183543728963604) (lf 106115557171377) (lf 106115557171377)) (node (lf 13208364209916567371814) (lf 8560118009296671146032) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 1105931))) (node (node (node (lf 319495) (lf 14630469643) (lf 319495) (lf 319495)) (node (lf 7046750217) (lf 855785088431357960) (lf 7046750217) (lf 7046750217)) (node (lf 120410416455883) (lf 7231844337501482516506) (lf 120410416455883) (lf 120410416455883)) (lf 3285391)) (node (node (lf 5436219409) (lf 8634103146174271488052) (lf 5436219409) (lf 5436219409)) (node (lf 4228259887) (lf 6272586616372495335436) (lf 4228259887) (lf 4228259887)) (node (lf 16040714439) (lf 7969930276531855818784) (lf 16040714439) (lf 16040714439)) (lf 3391797)) (node (node (lf 50031738724379) (lf 14227783764) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526453) (lf 8560262104693537964044) (lf 12953526453) (lf 12953526453)) (node (lf 120960977551514) (lf 7453313359374526644262) (lf 120960977551514) (lf 120960977551514)) (lf 3490139)) (node (node (lf 14966841503) (lf 972859988789870600) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 8781587009179482718228) (lf 1613893) (lf 1613893)) (node (lf 61030076604459) (lf 8560262124484747264048) (lf 61030076604459) (lf 61030076604459)) (lf 1053936877918584843))) (node (node (node (lf 42333143965709) (lf 1966091) (lf 42333143965709) (lf 42333143965709)) (node (lf 90067113590792198824411146) (lf 909834881834975240) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 7305703371390492999706) (lf 44535388921869) (lf 44535388921869)) (lf 3211535)) (node (node (lf 84672462880915) (lf 15704342582) (lf 84672462880915) (lf 84672462880915)) (node (lf 16040452263) (lf 7453223273088327909388) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 7010528450110397169700) (lf 5839167571) (lf 5839167571)) (lf 3277119)) (node (node (lf 1286173) (lf 128658162139236) (lf 1286173) (lf 1286173)) (node (lf 12953559227) (lf 7231844334202947633172) (lf 12953559227) (lf 12953559227)) (node (lf 6376071201) (lf 7674737338654227218470) (lf 6376071201) (lf 6376071201)) (lf 3457383)) (node (node (lf 2885984291) (lf 828750296124751880) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 8560009908611962896406) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175177901) (lf 7674755362948341383224) (lf 16175177901) (lf 16175177901)) (lf 9060401206))))) (node (node (node (node (node (lf 155653) (lf 1138742) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 936836688792256520) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172895966150788) (lf 7010501420816051503126) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076833871) (lf 8560226100085774745656) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 81000834017446539126980612) (lf 102265050841116) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102815948431523) (lf 1071964470836232200) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495237412451287052) (lf 7969822186842263846938) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3178773)) (node (node (lf 10182836931262867980292) (lf 116560715481146) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3288702993) (lf 7231871351402665394188) (lf 3288702993) (lf 3288702993)) (node (lf 6107586579) (lf 6789194542823244169252) (lf 6107586579) (lf 6107586579)) (lf 3227973)) (node (node (lf 1279039888305635348) (lf 666609712007053320) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953559213) (lf 6493992585651732906004) (lf 12953559213) (lf 12953559213)) (node (lf 729121) (lf 8560199068592405823526) (lf 729121) (lf 729121)) (lf 3506539))) (node (node (node (lf 1335431) (lf 128649974579211) (lf 1335431) (lf 1335431)) (node (lf 1026919682631049378) (lf 792724797103849480) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729259987013) (lf 7969786155846221561878) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507192074417) (lf 8560226106682844512324) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 647215) (lf 102266124582956) (lf 647215) (lf 647215)) (node (lf 1351106279510458380) (lf 1044953867785797640) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 121509793800333) (lf 6494001599448057430048) (lf 121509793800333) (lf 121509793800333)) (lf 3375389)) (node (node (lf 1237015) (lf 14228652116) (lf 1237015) (lf 1237015)) (node (lf 3557187619) (lf 7674638245168773726220) (lf 3557187619) (lf 3557187619)) (node (lf 52232775721031) (lf 7674737337554715590692) (lf 52232775721031) (lf 52232775721031)) (lf 3391821)) (node (node (lf 121506572181645) (lf 1071933684510195720) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575599) (lf 6789194534027151147028) (lf 12953575599) (lf 12953575599)) (node (lf 130307497435301) (lf 7674737340853250474026) (lf 130307497435301) (lf 130307497435301)) (lf 3187075))) (node (node (node (lf 2483200005) (lf 14228185172) (lf 2483200005) (lf 2483200005)) (node (lf 11678310534) (lf 972870983906312200) (lf 11678310534) (lf 11678310534)) (node (lf 57729796874249) (lf 8191246163922941165590) (lf 57729796874249) (lf 57729796874249)) (node (lf 1810621) (lf 8560262138778398425162) (lf 1810621) (lf 1810621))) (node (node (lf 7600842271574581133446) (lf 918839889180065844) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 103915460010125) (lf 7674512144379207122956) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989319) (lf 7305739403486046912544) (lf 6375989319) (lf 6375989319)) (lf 3244331)) (node (node (lf 14564139157) (lf 835656) (lf 14564139157) (lf 14564139157)) (node (lf 846777897163456660) (lf 7453376395475658784780) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1558297154224275530) (lf 6789194543922755797030) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3359063)) (node (node (lf 6375596055) (lf 693636807732150280) (lf 6375596055) (lf 6375596055)) (node (lf 869299194305118368) (lf 7969876226739257507860) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 57731273498697) (lf 8560172052492199690288) (lf 57731273498697) (lf 57731273498697)) (lf 85770967498780))) (node (node (node (lf 9740205138888510980100) (lf 15301640199) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7046897701) (lf 972878680487821320) (lf 7046897701) (lf 7046897701)) (node (lf 120410416439491) (lf 6272631660065350516762) (lf 120410416439491) (lf 120410416439491)) (lf 3211529)) (node (node (lf 14027071633) (lf 16107601972) (lf 14027071633) (lf 14027071633)) (node (lf 4228243495) (lf 7969687071156861091852) (lf 4228243495) (lf 4228243495)) (node (lf 5436448841) (lf 6494001601647080685604) (lf 5436448841) (lf 5436448841)) (lf 3359031)) (node (node (lf 120407194837147) (lf 16107864148) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414164371814629402) (lf 8559964871516177481748) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832804045) (lf 8781478932684030279718) (lf 14832804045) (lf 14832804045)) (lf 3490145)) (node (node (lf 1297054836638056464) (lf 765696601867108360) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 55530505183301) (lf 6125012669280108625942) (lf 55530505183301) (lf 55530505183301)) (node (lf 130857723322570) (lf 7453367412465659838520) (lf 130857723322570) (lf 130857723322570)) (lf 98965375074356)))) (node (node (node (node (lf 548875) (lf 131953878720570) (lf 548875) (lf 548875)) (node (lf 3557072931) (lf 1071944679626637320) (lf 3557072931) (lf 3557072931)) (node (lf 47834058006599) (lf 6494001593950499291158) (lf 47834058006599) (lf 47834058006599)) (node (lf 1648378493358686254) (lf 8781650079365475319864) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 6346382602072256233604) (lf 112160655638556) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129205167022243) (lf 999907975236206600) (lf 129205167022243) (lf 129205167022243)) (node (lf 130306155323595) (lf 8560172040397571784730) (lf 130306155323595) (lf 130306155323595)) (lf 3326229)) (node (node (lf 14295408787) (lf 12483084346) (lf 14295408787) (lf 14295408787)) (node (lf 106114751766673) (lf 7969741114352389636108) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531272257522515988) (lf 7674638258362913259556) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3227975)) (node (node (lf 88521223397525) (lf 738667307118723080) (lf 88521223397525) (lf 88521223397525)) (node (lf 12684992669) (lf 6494001592850987663380) (lf 12684992669) (lf 12684992669)) (node (lf 7181475939) (lf 8781587019075087368230) (lf 7181475939) (lf 7181475939)) (lf 3260783))) (node (node (node (lf 1597579) (lf 1138760) (lf 1597579) (lf 1597579)) (node (lf 1026919682631049348) (lf 891803990382395400) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535120453641) (lf 8560117995003019984918) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507057660081) (lf 8781695121958818873412) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1302673) (lf 12886310956) (lf 1302673) (lf 1302673)) (node (lf 103915728511147) (lf 5534689831825006821388) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707800064226900869260) (lf 7674593220167616217120) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3522845)) (node (node (lf 10256777031044682629126) (lf 15302393956) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1482805) (lf 7231952416195958210572) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 7969930278730879074340) (lf 52232641372183) (lf 52232641372183)) (lf 3539277)) (node (node (lf 8117414157133615939724) (lf 738671705165299720) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 864796144299262110) (lf 7674638249566820237332) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57731273482311) (lf 8560199070791429079082) (lf 57731273482311) (lf 57731273482311)) (lf 85770966892555))) (node (node (node (lf 13221601413) (lf 9060532310) (lf 13221601413) (lf 13221601413)) (node (lf 2617548809) (lf 882802288551657480) (lf 2617548809) (lf 2617548809)) (node (lf 58829174317131) (lf 8191264178321450680342) (lf 58829174317131) (lf 58829174317131)) (node (lf 1827007) (lf 8560289168072744091736) (lf 1827007) (lf 1827007))) (node (node (lf 3288473613) (lf 1053941275965325364) (lf 3288473613) (lf 3288473613)) (node (lf 8707655931444491223180) (lf 8781316788803793485836) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027448519) (lf 7305793446681575456800) (lf 14027448519) (lf 14027448519)) (lf 3375405)) (node (node (lf 972878685320429716) (lf 13690912844) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 31339772698647) (lf 8560181039900245147660) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610379350219) (lf 7674638259462424887334) (lf 122610379350219) (lf 122610379350219)) (lf 3490135)) (node (node (lf 12819112095) (lf 765694402843820040) (lf 12819112095) (lf 12819112095)) (node (lf 1597507) (lf 7969885233938512265236) (lf 1597507) (lf 1597507)) (node (lf 16108036324) (lf 8191246178216592326704) (lf 16108036324) (lf 16108036324)) (lf 10470121500))) (node (node (node (lf 352267) (lf 1106022) (lf 352267) (lf 352267)) (node (lf 7046832137) (lf 882809985133166600) (lf 7046832137) (lf 7046832137)) (node (lf 8043708269824413548682) (lf 7305658335394219212826) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3178765)) (node (node (lf 1543675923) (lf 589878) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 7231844329804901122060) (lf 11879702695) (lf 11879702695)) (node (lf 132505178579089) (lf 7305658340891777351716) (lf 132505178579089) (lf 132505178579089)) (lf 3391803)) (node (node (lf 120409073901723) (lf 15704342614) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916399583387) (lf 7231817312605183361044) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826911) (lf 7305793449980110340134) (lf 1826911) (lf 1826911)) (lf 3424613)) (node (node (lf 10805813393) (lf 909811792090447880) (lf 10805813393) (lf 10805813393)) (node (lf 55531042021381) (lf 7231817313704694988822) (lf 55531042021381) (lf 55531042021381)) (node (lf 130857655943338) (lf 8781532985775163473976) (lf 130857655943338) (lf 130857655943338)) (lf 131953475354635)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112163072041036) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6778429477) (lf 828752495148040200) (lf 6778429477) (lf 6778429477)) (node (lf 98531217821735768226848774) (lf 7674593214670058078230) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132507192090799) (lf 7969930293024530235454) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7527046286980775231620) (lf 125354795368476) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8633913990596238000266) (lf 972888576092618760) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 112713566560397) (lf 8191327230915257237530) (lf 112713566560397) (lf 112713566560397)) (lf 3277079)) (node (node (lf 12147990677) (lf 1572936) (lf 12147990677) (lf 12147990677)) (node (lf 864788446912544912) (lf 7305676342096147333132) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510599237781) (lf 7231952429390097743908) (lf 121510599237781) (lf 121510599237781)) (lf 3408201)) (node (node (lf 86322065875085) (lf 828739301008310280) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576148511) (lf 7453232284685629177876) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876069) (lf 8560289140584953397286) (lf 1876069) (lf 1876069)) (lf 3482023))) (node (node (node (lf 7158066364012550996100) (lf 1053954470104891403) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3691372583) (lf 999890383049900040) (lf 3691372583) (lf 3691372583)) (node (lf 48933703852101) (lf 7305793441184017317910) (lf 48933703852101) (lf 48933703852101)) (node (lf 1085498367919390896) (lf 7969930297422576746566) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1433739) (lf 11543429164) (lf 1433739) (lf 1433739)) (node (lf 95119232770189) (lf 6124985642184786214924) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 7453250305681208459296) (lf 1695823) (lf 1695823)) (lf 3277089)) (node (node (lf 10805764245) (lf 1966272) (lf 10805764245) (lf 10805764245)) (node (lf 1387139475112755220) (lf 7969822179145682452492) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 5973401685) (lf 8560289139485441769508) (lf 5973401685) (lf 5973401685)) (lf 3293521)) (node (node (lf 2214846491) (lf 882786895388639240) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 7305739396888977145876) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029808365639) (lf 7453313364872084783152) (lf 61029808365639) (lf 61029808365639)) (lf 9060401163))) (node (node (node (lf 1105927) (lf 1138774) (lf 1105927) (lf 1105927)) (node (lf 7046832167) (lf 972874282441244680) (lf 7046832167) (lf 7046832167)) (node (lf 99740291179273090748661770) (lf 6051252716781923729434) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3195139)) (node (node (lf 5435957257) (lf 116560312827956) (lf 5435957257) (lf 5435957257)) (node (lf 1433647) (lf 7674521151578461880332) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 7969885240535582031904) (lf 14966972619) (lf 14966972619)) (lf 3506477)) (node (node (lf 1269787) (lf 128656551526476) (lf 1269787) (lf 1269787)) (node (lf 11437233557518980268054) (lf 8191291194421656813580) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 122060556427466) (lf 7010591501604692099110) (lf 122060556427466) (lf 122060556427466)) (lf 3391835)) (node (node (lf 14966579355) (lf 891795194289242120) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 8781559987581718446100) (lf 13356277955) (lf 13356277955)) (node (lf 1966313) (lf 7969930285327948841008) (lf 1966313) (lf 1966313)) (lf 1026915279751708683))) (node (node (node (lf 1400971) (lf 15704612970) (lf 1400971) (lf 1400971)) (node (lf 58827831877675) (lf 1044939574134423560) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478159274122) (lf 7674611231267590848538) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3293453)) (node (node (lf 10134659219) (lf 14630469686) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 6125057699778824273932) (lf 12819226795) (lf 12819226795)) (node (lf 1080978823360118928) (lf 8191102056431446442020) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3522875)) (node (node (lf 8043618172539944263818) (lf 128657491050586) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 855787295844155546) (lf 6051252713483388846100) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14967070879) (lf 8560172046994641551398) (lf 14967070879) (lf 14967070879)) (lf 3359079)) (node (node (lf 864779649745649808) (lf 747685501624123400) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125908377182403) (lf 7231844335302459260950) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906726061) (lf 8191246182614638837816) (lf 15906726061) (lf 15906726061)) (lf 12080734260)))) (node (node (node (node (lf 1335429) (lf 1572875) (lf 1335429) (lf 1335429)) (node (lf 99517413499013) (lf 972867685371379720) (lf 99517413499013) (lf 99517413499013)) (node (lf 13356253318) (lf 7453250300183650320406) (lf 13356253318) (lf 13356253318)) (node (lf 16040943791) (lf 8191246189211708604484) (lf 16040943791) (lf 16040943791))) (node (node (lf 647185) (lf 864790096044785708) (lf 647185) (lf 647185)) (node (lf 26941055131661) (lf 999913472794427400) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323589) (lf 6493992592248802672672) (lf 130306155323589) (lf 130306155323589)) (lf 3195163)) (node (node (lf 14295670933) (lf 116561118150740) (lf 14295670933) (lf 14295670933)) (node (lf 1080969475564880016) (lf 7010555458514021908492) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 120960776315028) (lf 7969822192339821985828) (lf 120960776315028) (lf 120960776315028)) (lf 3260747)) (node (node (lf 103914654638229) (lf 936825693675814920) (lf 103914654638229) (lf 103914654638229)) (node (lf 11732412989545260630046) (lf 8781397857995132813332) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1603336999258325028) (lf 8560118005998136262698) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3506547))) (node (node (node (lf 4630585349) (lf 13690830859) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 828755793682972680) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166948361) (lf 8560172038198548529174) (lf 48933166948361) (lf 48933166948361)) (node (lf 679987) (lf 8560262136579375169606) (lf 679987) (lf 679987))) (node (node (lf 1695879) (lf 128654404042796) (lf 1695879) (lf 1695879)) (node (lf 97318390243469) (lf 7010429357724455305228) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 7674638256163890004000) (lf 7449747535) (lf 7449747535)) (lf 3309863)) (node (node (lf 14563942551) (lf 128649974693960) (lf 14563942551) (lf 14563942551)) (node (lf 103366442524836) (lf 7305793435686459179020) (lf 103366442524836) (lf 103366442524836)) (node (lf 1549287205854937160) (lf 7453250308979743342630) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3424597)) (node (node (lf 2080595991) (lf 972858889278226440) (lf 2080595991) (lf 2080595991)) (node (lf 106115557171361) (lf 8560117993903508357140) (lf 106115557171361) (lf 106115557171361)) (node (lf 13208337187768711561254) (lf 7305793455477668479024) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 85770967105564))) (node (node (node (lf 581639) (lf 14630871130) (lf 581639) (lf 581639)) (node (lf 3825606693) (lf 882806686598234120) (lf 3825606693) (lf 3825606693)) (node (lf 129206509478091) (lf 7305631313796454940698) (lf 129206509478091) (lf 129206509478091)) (lf 3318163)) (node (node (lf 10805715085) (lf 125356405981236) (lf 10805715085) (lf 10805715085)) (node (lf 7449485359) (lf 7231817308207136849932) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 8560226086891635212320) (lf 16040845519) (lf 16040845519)) (lf 3424565)) (node (node (lf 85231410240267290920763402) (lf 119860995244116) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12886417588) (lf 8560289126291302236172) (lf 12886417588) (lf 12886417588)) (node (lf 122060489179290) (lf 7674674288259443916838) (lf 122060489179290) (lf 122060489179290)) (lf 3539291)) (node (node (lf 8191210140627843104918) (lf 999881586956746760) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 42336097181763) (lf 8560262109091584475156) (lf 42336097181763) (lf 42336097181763)) (node (lf 1630363545429098570) (lf 7305766438277950718008) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 131952938418187))) (node (node (node (lf 42333143932933) (lf 1966219) (lf 42333143932933) (lf 42333143932933)) (node (lf 90068884478223274941366282) (lf 936856480001851400) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 7010591495007622332442) (lf 42336231399437) (lf 42336231399437)) (lf 3244303)) (node (node (lf 1220629) (lf 1966134) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 8560027917512914272268) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 7453250307880231714852) (lf 6107603027) (lf 6107603027)) (lf 3309887)) (node (node (lf 18143888236565) (lf 16107995236) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107381) (lf 7305631310497920057364) (lf 12685107381) (lf 12685107381)) (node (lf 778321) (lf 7969885243834116915238) (lf 778321) (lf 778321)) (lf 3359083)) (node (node (lf 2886000675) (lf 855771894291628040) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276964839618) (lf 6125057705276382412822) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15906676941) (lf 7969903268128231079992) (lf 15906676941) (lf 15906676941)) (lf 9060532278))))) (node (node (node (node (node (lf 548869) (lf 102263641784378) (lf 548869) (lf 548869)) (node (lf 93469629776035) (lf 972865486348091400) (lf 93469629776035) (lf 93469629776035)) (node (lf 1026937276964839556) (lf 7231862349700968775702) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61030076833839) (lf 8560262128882793775160) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 95118293082253) (lf 954868684588482588) (lf 95118293082253) (lf 95118293082253)) (node (lf 129205167038635) (lf 909835981346619400) (lf 129205167038635) (lf 129205167038635)) (node (lf 1495239061920055308) (lf 8560117997202043240474) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3195157)) (node (node (lf 10182981046450943836164) (lf 12482953274) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106114751783085) (lf 7305658327697637818380) (lf 106114751783085) (lf 106114751783085)) (node (lf 1744981) (lf 7231916400593078714404) (lf 1744981) (lf 1744981)) (lf 3342661)) (node (node (lf 1279039888305635340) (lf 675616911396012040) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953559197) (lf 7305649324896429572116) (lf 12953559197) (lf 12953559197)) (node (lf 663585) (lf 8781559997477323096102) (lf 663585) (lf 663585)) (lf 3539307))) (node (node (node (lf 1597575) (lf 128652189450312) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 828753594659684360) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 8560081966206000955414) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507191877809) (lf 8560262135479863541828) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 81605370723245044590002182) (lf 954868685662224428) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351104630041640972) (lf 1071975465952673800) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130305886822541) (lf 6789149504627947126816) (lf 130305886822541) (lf 130305886822541)) (lf 3440925)) (node (node (lf 47832446984211) (lf 1572950) (lf 47832446984211) (lf 47832446984211)) (node (lf 3557187603) (lf 8191147079233580695564) (lf 3557187603) (lf 3557187603)) (node (lf 52232775720983) (lf 7969885242734605287460) (lf 52232775720983) (lf 52232775720983)) (lf 3440973)) (node (node (lf 6936696433977169445004) (lf 675621309442588680) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953575583) (lf 7231916391796985692180) (lf 12953575583) (lf 12953575583)) (node (lf 129757943210180) (lf 8560181056392919564330) (lf 129757943210180) (lf 129757943210180)) (lf 3219847))) (node (node (node (lf 4630683653) (lf 14227767307) (lf 4630683653) (lf 4630683653)) (node (lf 95668720124038) (lf 1044928579017981960) (lf 95668720124038) (lf 95668720124038)) (node (lf 57730333745161) (lf 8560181045397803286550) (lf 57730333745161) (lf 57730333745161)) (node (lf 15839494332) (lf 8781695125257353756746) (lf 15839494332) (lf 15839494332))) (node (node (lf 1187857) (lf 954868686199095348) (lf 1187857) (lf 1187857)) (node (lf 130303739076749) (lf 7969660049559096819724) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731143) (lf 7674674284960909033504) (lf 7449731143) (lf 7449731143)) (lf 3260715)) (node (node (lf 14564139169) (lf 15704342600) (lf 14564139169) (lf 14564139169)) (node (lf 31339772796951) (lf 7674737324360576057356) (lf 31339772796951) (lf 31339772796951)) (node (lf 1558297154224275482) (lf 7231916401692590342182) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3408215)) (node (node (lf 6375858207) (lf 720658405899026440) (lf 6375858207) (lf 6375858207)) (node (lf 869299194305052832) (lf 8560172037099036901396) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7047274597) (lf 8781532981377116962864) (lf 7047274597) (lf 7047274597)) (lf 131951864545291))) (node (node (node (lf 1138699) (lf 15301640203) (lf 1138699) (lf 1138699)) (node (lf 7046733833) (lf 999900278654697480) (lf 7046733833) (lf 7046733833)) (node (lf 129206509461699) (lf 6493992588950267789338) (lf 129206509461699) (lf 129206509461699)) (lf 3227913)) (node (node (lf 14027202705) (lf 12482723894) (lf 14027202705) (lf 14027202705)) (node (lf 7449468967) (lf 6051252709085342334988) (lf 7449468967) (lf 7449468967)) (node (lf 5436416017) (lf 6789149506826970382372) (lf 5436416017) (lf 5436416017)) (lf 3408183)) (node (node (lf 120407060603027) (lf 14630469718) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414162721943142426) (lf 6051225691885624573972) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832803997) (lf 7305766428382346068006) (lf 14832803997) (lf 14832803997)) (lf 3514795)) (node (node (lf 10805829789) (lf 828746997589819400) (lf 10805829789) (lf 10805829789)) (node (lf 55531042054213) (lf 6272586621870053474326) (lf 55531042054213) (lf 55531042054213)) (node (lf 130857723322538) (lf 7674728341350577111096) (lf 130857723322538) (lf 130857723322538)) (lf 918833285130780683)))) (node (node (node (node (lf 286739) (lf 12483354682) (lf 286739) (lf 286739)) (node (lf 3557138469) (lf 747687700647411720) (lf 3557138469) (lf 3557138469)) (node (lf 56630687899719) (lf 6789149499130388987926) (lf 56630687899719) (lf 56630687899719)) (node (lf 13503516619794991923246) (lf 8781695115361749106744) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7526974222789667537028) (lf 116558702215196) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 6862972516324592599178) (lf 1044943972181000200) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082829) (lf 7674737332057157451802) (lf 114912724082829) (lf 114912724082829)) (lf 3162391)) (node (node (lf 99516339626131) (lf 128655343566906) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607917) (lf 8191102043237306908684) (lf 132504104607917) (lf 132504104607917)) (node (lf 1531270608053633044) (lf 7969786163542802956324) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260743)) (node (node (lf 88521223397517) (lf 747674506507681800) (lf 88521223397517) (lf 88521223397517)) (node (lf 7084401006900703232156) (lf 6789149498030877360148) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 7181492323) (lf 8191327237512327004198) (lf 7181492323) (lf 7181492323)) (lf 3285391))) (node (node (node (lf 1335443) (lf 112159246434380) (lf 1335443) (lf 1335443)) (node (lf 3154436131) (lf 909818389160312840) (lf 3154436131) (lf 3154436131)) (node (lf 57730333745223) (lf 8781478923887937257494) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789224625) (lf 7969903275824812474438) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1433745) (lf 11543314476) (lf 1433745) (lf 1433745)) (node (lf 97318390292621) (lf 5682263784414951669772) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 7969741125347505913888) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3178785)) (node (node (lf 10256777044239291965446) (lf 128655746220134) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1387139475112869924) (lf 7305739392490930634764) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 12617996333166656897094) (lf 8560226089090658467876) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3178833)) (node (node (lf 8117414155484147122316) (lf 747678904554258440) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691421881) (lf 8560081965106489327636) (lf 106115691421881) (lf 106115691421881)) (node (lf 61029942616135) (lf 8560262121186212380714) (lf 61029942616135) (lf 61029942616135)) (lf 9060139019))) (node (node (node (lf 11074183301) (lf 16107233366) (lf 11074183301) (lf 11074183301)) (node (lf 7046750245) (lf 891809487940616200) (lf 7046750245) (lf 7046750245)) (node (lf 58829040083011) (lf 7969930271034297679894) (lf 58829040083011) (lf 58829040083011)) (node (lf 16040845503) (lf 8781695132953935151192) (lf 16040845503) (lf 16040845503))) (node (node (lf 5435957261) (lf 12080185396) (lf 5435957261) (lf 5435957261)) (node (lf 8707709976289488486540) (lf 6789077436038792790028) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966989007) (lf 7674728328156437577760) (lf 14966989007) (lf 14966989007)) (lf 3391789)) (node (node (lf 118759605059732) (lf 119860458373196) (lf 118759605059732) (lf 118759605059732)) (node (lf 30239992635415) (lf 8560199054298754662412) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610379350171) (lf 7969786164642314584102) (lf 122610379350171) (lf 122610379350171)) (lf 3178841)) (node (node (lf 14966595743) (lf 792716001010696200) (lf 14966595743) (lf 14966595743)) (node (lf 4765294659) (lf 8191246162823429537812) (lf 4765294659) (lf 4765294659)) (node (lf 16108036324) (lf 8560181059691454447664) (lf 16108036324) (lf 16108036324)) (lf 810742494416699403))) (node (node (node (lf 614411) (lf 835595) (lf 614411) (lf 614411)) (node (lf 7046897673) (lf 891817184522125320) (lf 7046897673) (lf 7046897673)) (node (lf 8634004080183119200394) (lf 7453232287984164061210) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3195149)) (node (node (lf 1812111379) (lf 13690830902) (lf 1812111379) (lf 1812111379)) (node (lf 12819243183) (lf 7305631306099873546252) (lf 12819243183) (lf 12819243183)) (node (lf 131955422773452) (lf 7453232293481722200100) (lf 131955422773452) (lf 131955422773452)) (lf 3440955)) (node (node (lf 120409073868947) (lf 1966166) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911211163) (lf 7305604288900155785236) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376087639) (lf 7453367402570055188518) (lf 6376087639) (lf 6376087639)) (lf 3457381)) (node (node (lf 12953329821) (lf 936833390257324040) (lf 12953329821) (lf 12953329821)) (node (lf 97926090784102505085681668) (lf 7305604289999667413014) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175177963) (lf 7453376419664914595896) (lf 16175177963) (lf 16175177963)) (lf 12080021511)))) (node (node (node (node (lf 1106053) (lf 12886007894) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 891802890870751240) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768159698950) (lf 7969741119849947774998) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194319) (lf 8560262132181328658494) (lf 16175194319) (lf 16175194319))) (node (node (lf 139275) (lf 10469818396) (lf 139275) (lf 139275)) (node (lf 8633913991695749628042) (lf 1044946171204288520) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121509793849485) (lf 8560262112390119358490) (lf 121509793849485) (lf 121509793849485)) (lf 3293463)) (node (node (lf 14295474325) (lf 954875284074168396) (lf 14295474325) (lf 14295474325)) (node (lf 1080969475564880044) (lf 7453250294686092181516) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 119311307415701) (lf 7305739405685070168100) (lf 119311307415701) (lf 119311307415701)) (lf 3162443)) (node (node (lf 103914386186389) (lf 882782497342062600) (lf 103914386186389) (lf 103914386186389)) (node (lf 11732412989545260630046) (lf 7674593213570546450452) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 57731139018789) (lf 7453277332776530870314) (lf 57731139018789) (lf 57731139018789)) (lf 3359091))) (node (node (node (lf 872488965) (lf 131955086647372) (lf 872488965) (lf 872488965)) (node (lf 6912663591) (lf 1044926379994693640) (lf 6912663591) (lf 6912663591)) (node (lf 57729796874309) (lf 7453367393773962166294) (lf 57729796874309) (lf 57729796874309)) (node (lf 1085498367650955440) (lf 8560226107782356140102) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1695883) (lf 119858310889516) (lf 1695883) (lf 1695883)) (node (lf 130303739125925) (lf 6272559594774731063308) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465227) (lf 6789194540624220913696) (lf 5436465227) (lf 5436465227)) (lf 3211559)) (node (node (lf 12416376981) (lf 13690830920) (lf 12416376981) (lf 12416376981)) (node (lf 103916265447589) (lf 8560117989505461846028) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106603593) (lf 6494019617145101828134) (lf 48934106603593) (lf 48934106603593)) (lf 3342673)) (node (node (lf 2214846487) (lf 891794094777597960) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389089) (lf 7453313349478921994260) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029808136231) (lf 7674674293757002055728) (lf 61029808136231) (lf 61029808136231)) (lf 9060532235))) (node (node (node (lf 73735) (lf 131956025802763) (lf 73735) (lf 73735)) (node (lf 3825524745) (lf 1044931877552914440) (lf 3825524745) (lf 3825524745)) (node (lf 99740291233317385855918090) (lf 6125039693076896153626) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3227907)) (node (node (lf 3288604689) (lf 12080300084) (lf 3288604689) (lf 3288604689)) (node (lf 3288719403) (lf 6051225687487578062860) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 8191246169420499304480) (lf 16040714443) (lf 16040714443)) (lf 3522861)) (node (node (lf 32437673631771) (lf 16107798604) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515577) (lf 8560226075896518934540) (lf 1515577) (lf 1515577)) (node (lf 122060556427418) (lf 7231952430489609371686) (lf 122060556427418) (lf 122060556427418)) (lf 3440987)) (node (node (lf 12819095703) (lf 909809593067159560) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 7969930269934786052116) (lf 13624713411) (lf 13624713411)) (node (lf 16108036324) (lf 8560226095687728234544) (lf 16108036324) (lf 16108036324)) (lf 94567328956460))) (node (node (node (lf 1663115) (lf 1966087) (lf 1663115) (lf 1663115)) (node (lf 58827831894059) (lf 1071961172301299720) (lf 58827831894059) (lf 58827831894059)) (node (lf 1679437) (lf 7969759136447480545306) (lf 1679437) (lf 1679437)) (lf 3326221)) (node (node (lf 10403094675) (lf 15301640246) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 6272631652368769122316) (lf 16040452267) (lf 16040452267)) (node (lf 131955422773392) (lf 8560036937906308562980) (lf 131955422773392) (lf 131955422773392)) (lf 3162431)) (node (node (lf 8043618171440365453450) (lf 16107913306) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103366643761306) (lf 6125039689778361270292) (lf 103366643761306) (lf 103366643761306)) (node (lf 122610177917086) (lf 8781532975879558823974) (lf 122610177917086) (lf 122610177917086)) (lf 3408231)) (node (node (lf 1335331) (lf 765699900402040840) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 7305631311597431685142) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175177957) (lf 8560181064089500958776) (lf 16175177957) (lf 16175177957)) (lf 116557292929078)))) (node (node (node (node (lf 1597573) (lf 1573003) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 999889283538255880) (lf 125906229502117) (lf 125906229502117)) (node (lf 13826056326) (lf 7231916392896497319958) (lf 13826056326) (lf 13826056326)) (node (lf 1080995317913600174) (lf 8560181070686570725444) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 385035) (lf 8633886968994110799916) (lf 385035) (lf 385035)) (node (lf 24741897609229) (lf 1044949469739221000) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 7305649331493499338784) (lf 114912724033677) (lf 114912724033677)) (lf 3244315)) (node (node (lf 117110136348821) (lf 1026937276158738516) (lf 117110136348821) (lf 117110136348821)) (node (lf 1080969475564863632) (lf 7231916387398939181068) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 118761551593620) (lf 8191183121224739258404) (lf 118761551593620) (lf 118761551593620)) (lf 3293515)) (node (node (lf 103914654638221) (lf 972854491231649800) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691405487) (lf 6494019607249497178132) (lf 106115691405487) (lf 106115691405487)) (node (lf 1603338648727093284) (lf 7453340383171314171946) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3539315))) (node (node (node (lf 1409392645) (lf 13691347020) (lf 1409392645) (lf 1409392645)) (node (lf 95668720124038) (lf 891806189405683720) (lf 95668720124038) (lf 95668720124038)) (node (lf 57729259970569) (lf 7453376400973216923670) (lf 57729259970569) (lf 57729259970569)) (node (lf 203416228479026) (lf 8560289158177139441734) (lf 203416228479026) (lf 203416228479026))) (node (node (lf 1433759) (lf 16107536428) (lf 1433759) (lf 1433759)) (node (lf 130304007577765) (lf 7231790286609372577804) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302214727) (lf 8560081971703559094304) (lf 5302214727) (lf 5302214727)) (lf 3457321)) (node (node (lf 14564139159) (lf 704584) (lf 14564139159) (lf 14564139159)) (node (lf 103366442524820) (lf 7674728317161321299980) (lf 103366442524820) (lf 103366442524820)) (node (lf 1777876) (lf 7969759143044550311974) (lf 1777876) (lf 1777876)) (lf 3473749)) (node (node (lf 4228112411) (lf 999880487445102600) (lf 4228112411) (lf 4228112411)) (node (lf 106115557105825) (lf 8781478922788425629716) (lf 106115557105825) (lf 106115557105825)) (node (lf 13208364209916567142438) (lf 7453367408067613327408) (lf 13208364209916567142438) (lf 13208364209916567142438)) (lf 85771235541020))) (node (node (node (lf 1237127) (lf 125353654534244) (lf 1237127) (lf 1237127)) (node (lf 3288637449) (lf 891813885987192840) (lf 3288637449) (lf 3288637449)) (node (lf 120410282221763) (lf 7674566195271317061658) (lf 120410282221763) (lf 120410282221763)) (lf 3350935)) (node (node (lf 11879456909) (lf 1053941275965571124) (lf 11879456909) (lf 11879456909)) (node (lf 3154468903) (lf 7305604284502109274124) (lf 3154468903) (lf 3154468903)) (node (lf 8781650092566125297862) (lf 8191327234213792120864) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3473717)) (node (node (lf 85232590831888008332066826) (lf 125358553464916) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1531963) (lf 6124994653782087483412) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 7969822193439333613606) (lf 14832853205) (lf 14832853205)) (lf 3277151)) (node (node (lf 1318945) (lf 1044917583901540360) (lf 1318945) (lf 1318945)) (node (lf 46734143692867) (lf 8781695095570539806740) (lf 46734143692867) (lf 46734143692867)) (node (lf 1630363545429098538) (lf 7969849224932702535736) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 11543085067))) (node (node (node (lf 42334217805837) (lf 94568469331996) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884532267569981440010) (lf 972885277557686280) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388872717) (lf 7305739400187512029210) (lf 44535388872717) (lf 44535388872717)) (lf 3260687)) (node (node (lf 29139004465171) (lf 12886425658) (lf 29139004465171) (lf 29139004465171)) (node (lf 8781505959783715651750) (lf 6272640659568023879692) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107619411) (lf 7674611236765148987428) (lf 6107619411) (lf 6107619411)) (lf 3350935)) (node (node (lf 18143888236557) (lf 15704342630) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107373) (lf 7674566191972782178324) (lf 12685107373) (lf 12685107373)) (node (lf 6376005665) (lf 8191246172719034187814) (lf 6376005665) (lf 6376005665)) (lf 3391851)) (node (node (lf 6644129827) (lf 882793492458504200) (lf 6644129827) (lf 6644129827)) (node (lf 954875284410613892) (lf 6272631657866327261206) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906676909) (lf 8560199078488010473528) (lf 15906676909) (lf 15906676909)) (lf 16106569739))))) (node (node (node (node (node (lf 155659) (lf 1053944576715079738) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 999887084514967560) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 7674584207470803320854) (lf 1630279) (lf 1630279)) (node (lf 13503516619794991923246) (lf 8781623057767711047736) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112711552868493) (lf 12886179868) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816082649251) (lf 936857579513495560) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912724082885) (lf 7305793443383040573466) (lf 114912724082885) (lf 114912724082885)) (lf 3227925)) (node (node (lf 10182981059645083369476) (lf 119859250413626) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 132503030849709) (lf 7453232280287582666764) (lf 132503030849709) (lf 132503030849709)) (node (lf 48933972254741) (lf 7305703376888051138596) (lf 48933972254741) (lf 48933972254741)) (lf 3162439)) (node (node (lf 1279038238836817932) (lf 693631310173929480) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685058221) (lf 7674584206371291693076) (lf 12685058221) (lf 12685058221)) (node (lf 1585318751787155488) (lf 7969930279830390702118) (lf 1585318751787155488) (lf 1585318751787155488)) (lf 3211631))) (node (node (node (lf 1204363) (lf 16106717195) (lf 1204363) (lf 1204363)) (node (lf 1026919682161262724) (lf 855775192826560520) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933703852103) (lf 7305739397988488773654) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507057856721) (lf 8781623064364780814404) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1187979) (lf 105564659695660) (lf 1187979) (lf 1187979)) (node (lf 1351106279510409228) (lf 1044957166320730120) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8707854109071898132676) (lf 7231871362397781671968) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3473693)) (node (node (lf 47832447049751) (lf 14631305306) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959873587) (lf 8560081960708442816524) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 8560181053094384680996) (lf 48934106488855) (lf 48934106488855)) (lf 3457357)) (node (node (lf 8117288054694580748428) (lf 693635708220506120) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819325103) (lf 7305703368091958116372) (lf 12819325103) (lf 12819325103)) (node (lf 129757943210148) (lf 7674755355251759988778) (lf 129757943210148) (lf 129757943210148)) (lf 3416479))) (node (node (node (lf 10000375941) (lf 14228217940) (lf 10000375941) (lf 10000375941)) (node (lf 3288653861) (lf 828759092217905160) (lf 3288653861) (lf 3288653861)) (node (lf 99135754527527676485877828) (lf 8781541974282720559126) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1958111) (lf 8560262142076933308496) (lf 1958111) (lf 1958111))) (node (node (lf 1140957193) (lf 1026926280237154356) (lf 1140957193) (lf 1140957193)) (node (lf 6936768500368374268044) (lf 8191020978444014092300) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449862223) (lf 8560118000500578123808) (lf 7449862223) (lf 7449862223)) (lf 3309867)) (node (node (lf 101165808402580) (lf 1966152) (lf 101165808402580) (lf 101165808402580)) (node (lf 34638441930791) (lf 7969885229540465754124) (lf 34638441930791) (lf 34638441930791)) (node (lf 1558297154224209946) (lf 7305703377987562766374) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3424599)) (node (node (lf 10805829787) (lf 738672804676943880) (lf 10805829787) (lf 10805829787)) (node (lf 869299194036617376) (lf 7453376399873705295892) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7047274569) (lf 7674737344151785357360) (lf 7047274569) (lf 7047274569)) (lf 10470088732))) (node (node (node (lf 106507) (lf 15301959780) (lf 106507) (lf 106507)) (node (lf 3825606665) (lf 1044936275599491080) (lf 3825606665) (lf 3825606665)) (node (lf 129207314800843) (lf 6789149501329412243482) (lf 129207314800843) (lf 129207314800843)) (lf 3260681)) (node (node (lf 936845490254913676) (lf 116561118134326) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 7449600047) (lf 6125039685380314759180) (lf 7449600047) (lf 7449600047)) (node (lf 12396576851988690042896) (lf 7010510435711887654948) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3522871)) (node (node (lf 120409073885339) (lf 15301640278) (lf 120409073885339) (lf 120409073885339)) (node (lf 105016045559979) (lf 6125012668180596998164) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832738461) (lf 7969849215037097885734) (lf 14832738461) (lf 14832738461)) (lf 3375461)) (node (node (lf 106113677910173) (lf 882790193923571720) (lf 106113677910173) (lf 106113677910173)) (node (lf 55531042086981) (lf 6789095455934860443670) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071986469458493610) (lf 7969876246530466807864) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 1026919677798285323)))) (node (node (node (node (lf 548883) (lf 12482723851) (lf 548883) (lf 548883)) (node (lf 6778363941) (lf 765702099425329160) (lf 6778363941) (lf 6778363941)) (node (lf 98530627489893313900199942) (lf 7231871356900223533078) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175194347) (lf 7969876249829001691198) (lf 16175194347) (lf 16175194347))) (node (node (lf 7527046280383705464964) (lf 10469687324) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633859947400709554314) (lf 1071965570347876360) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121509793849541) (lf 7969885237237047148570) (lf 121509793849541) (lf 121509793849541)) (lf 3211543)) (node (node (lf 117110136283283) (lf 16107651130) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030833297) (lf 8560036924712169029644) (lf 132503030833297) (lf 132503030833297)) (node (lf 1531272257522401300) (lf 8560081973902582349860) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3293511)) (node (node (lf 103914654638235) (lf 765688905285599240) (lf 103914654638235) (lf 103914654638235)) (node (lf 1564735) (lf 7231871355800711905300) (lf 1564735) (lf 1564735)) (node (lf 6913024067) (lf 8560262118987189125158) (lf 6913024067) (lf 6913024067)) (lf 3309935))) (node (node (node (lf 1597587) (lf 1026932871938015243) (lf 1597587) (lf 1597587)) (node (lf 3691307043) (lf 936839987327189000) (lf 3691307043) (lf 3691307043)) (node (lf 48933166964745) (lf 7305766419586253045782) (lf 48933166964745) (lf 48933166964745)) (node (lf 1085498367919587536) (lf 8560199086184591867974) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1695889) (lf 112161729380396) (lf 1695889) (lf 1695889)) (node (lf 130304007577771) (lf 5903624713299868942348) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854107422429315212) (lf 8560036935707285307424) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3211553)) (node (node (lf 84023517546408279781031942) (lf 1572966) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1387139475112869908) (lf 7453313345080875483148) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 12617996333166656897046) (lf 8560262117887677497380) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3211601)) (node (node (lf 8117414157133615890572) (lf 792714901499052040) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115691421873) (lf 8781442893991406600212) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029942616103) (lf 7231952435987167510576) (lf 61029942616103) (lf 61029942616103)) (lf 12886007819))) (node (node (node (lf 13221666949) (lf 1106006) (lf 13221666949) (lf 13221666949)) (node (lf 3825606695) (lf 909823886718533640) (lf 3825606695) (lf 3825606695)) (node (lf 58829979623499) (lf 8560226081394077073430) (lf 58829979623499) (lf 58829979623499)) (lf 15973728446)) (node (node (lf 2214731785) (lf 8633995059783214399540) (lf 2214731785) (lf 2214731785)) (node (lf 8707709974640019669132) (lf 7231799293808627335180) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040730831) (lf 8560172043696106668064) (lf 16040730831) (lf 16040730831)) (lf 3440941)) (node (node (lf 118759605141654) (lf 125358016593996) (lf 118759605141654) (lf 118759605141654)) (node (lf 34638307581975) (lf 8781559983183671934988) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510733373595) (lf 8560081975002093977638) (lf 121510733373595) (lf 121510733373595)) (lf 3277145)) (node (node (lf 10671579287) (lf 828744798566531080) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 8560181044298291658772) (lf 5033730115) (lf 5033730115)) (node (lf 16108036324) (lf 7674755358550294872112) (lf 16108036324) (lf 16108036324)) (lf 94567328710700))) (node (node (node (lf 1155211) (lf 1138790) (lf 1155211) (lf 1155211)) (node (lf 10920940896786848202788) (lf 909831583300042760) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 8634058124478226456714) (lf 6494019610548032061466) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3244301)) (node (node (lf 1812127763) (lf 14227767350) (lf 1812127763) (lf 1812127763)) (node (lf 16040468655) (lf 7674566187574735667212) (lf 16040468655) (lf 16040468655)) (node (lf 114912791199888) (lf 7674593222366639472676) (lf 114912791199888) (lf 114912791199888)) (lf 3473723)) (node (node (lf 6862900449933387776138) (lf 125358956118106) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 104466222637226) (lf 7674539170375017906196) (lf 104466222637226) (lf 104466222637226)) (node (lf 12913148743045081579550) (lf 7674728331454972461094) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3506533)) (node (node (lf 106113677893777) (lf 972862187813158920) (lf 106113677893777) (lf 106113677893777)) (node (lf 97926681079912863791333380) (lf 7674539171474529533974) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906726117) (lf 7674737348549831868472) (lf 15906726117) (lf 15906726117)) (lf 12080701492)))) (node (node (node (node (lf 1138821) (lf 12886007910) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 909817289648668680) (lf 125905692565667) (lf 125905692565667)) (node (lf 113263053914246) (lf 8560036930209727168534) (lf 113263053914246) (lf 113263053914246)) (node (lf 16175194287) (lf 7674737355146901635140) (lf 16175194287) (lf 16175194287))) (node (node (lf 253969) (lf 128653330300956) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 1071967769371164680) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 6125057710773940551712) (lf 130305886871693) (lf 130305886871693)) (lf 3326231)) (node (node (lf 12147925125) (lf 1053954475876499532) (lf 12147925125) (lf 12147925125)) (node (lf 1080961229026328720) (lf 7674611223571009454092) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 121510330671253) (lf 7453313358275015016484) (lf 121510330671253) (lf 121510330671253)) (lf 3195211)) (node (node (lf 121506572230805) (lf 891789696731021320) (lf 121506572230805) (lf 121506572230805)) (node (lf 1432179320012783646) (lf 7969741118750436147220) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1603338648727339076) (lf 7453313361573549899818) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3391859))) (node (node (node (lf 1409359877) (lf 131955086163979) (lf 1409359877) (lf 1409359877)) (node (lf 30239724199971) (lf 1071947978161569800) (lf 30239724199971) (lf 30239724199971)) (node (lf 44535120437257) (lf 7674728322658879438870) (lf 44535120437257) (lf 44535120437257)) (node (lf 1085497268139327664) (lf 8781587036667273412678) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1302663) (lf 125355869110316) (lf 1302663) (lf 1302663)) (node (lf 103915460059277) (lf 6493920523659648335884) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465223) (lf 7231916398394055458848) (lf 5436465223) (lf 5436465223)) (lf 3227943)) (node (node (lf 14563860629) (lf 1053958868151468104) (lf 14563860629) (lf 14563860629)) (node (lf 103916265447573) (lf 7453340366678639755276) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973401673) (lf 6789167522324991524902) (lf 5973401673) (lf 5973401673)) (lf 3375445)) (node (node (lf 4228128799) (lf 909808493555515400) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 7674674278363839266836) (lf 106115691323553) (lf 106115691323553)) (node (lf 13208364209916567371846) (lf 7969822198936891752496) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 16107233291))) (node (node (node (lf 188423) (lf 14630838362) (lf 188423) (lf 188423)) (node (lf 7046897703) (lf 1071953475719790600) (lf 7046897703) (lf 7046897703)) (node (lf 99740291233317385788735498) (lf 7010483408616565243930) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3260675)) (node (node (lf 5436088337) (lf 119858847760436) (lf 5436088337) (lf 5436088337)) (node (lf 3288719399) (lf 6125012663782550487052) (lf 3288719399) (lf 3288719399)) (node (lf 14966972615) (lf 8560181050895361425440) (lf 14966972615) (lf 14966972615)) (lf 3375413)) (node (node (lf 32437539397651) (lf 1053958868151484500) (lf 32437539397651) (lf 32437539397651)) (node (lf 3825655861) (lf 8191327223218675843084) (lf 3825655861) (lf 3825655861)) (node (lf 999920078253801626) (lf 7305739406784581795878) (lf 999920078253801626) (lf 999920078253801626)) (lf 3473755)) (node (node (lf 14966579351) (lf 936831191234035720) (lf 14966579351) (lf 14966579351)) (node (lf 13624729795) (lf 8560226080294565445652) (lf 13624729795) (lf 13624729795)) (node (lf 1925227) (lf 8191327243009885143088) (lf 1925227) (lf 1925227)) (lf 1053936879865249836))) (node (node (node (lf 1155085) (lf 1966215) (lf 1155085) (lf 1155085)) (node (lf 58827831861283) (lf 891820483057057800) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535388921925) (lf 7231916395095520575514) (lf 44535388921925) (lf 44535388921925)) (lf 3162383)) (node (node (lf 10403111059) (lf 835638) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 6493992581253686394892) (lf 12819226791) (lf 12819226791)) (node (lf 131955422757008) (lf 8781397866791225835556) (lf 131955422757008) (lf 131955422757008)) (lf 3244351)) (node (node (lf 8043618172539877081226) (lf 15301656676) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 104466155389082) (lf 6493974571253223391252) (lf 104466155389082) (lf 104466155389082)) (node (lf 6376071249) (lf 7453376409769309945894) (lf 6376071249) (lf 6376071249)) (lf 3424615)) (node (node (lf 2617548835) (lf 792721498568917000) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 7674566193072293806102) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175177933) (lf 8781541992974418231352) (lf 16175177933) (lf 16175177933)) (lf 116557561364534)))) (node (node (node (node (lf 1138823) (lf 9060401224) (lf 1138823) (lf 1138823)) (node (lf 125906229436549) (lf 1044925280483049480) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453701) (lf 7305703369191469744150) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507192107185) (lf 8560199085085080240196) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 385031) (lf 98967589650476) (lf 385031) (lf 385031)) (node (lf 26941055082509) (lf 1071971067906097160) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301325) (lf 7674584212968361459744) (lf 121510062301325) (lf 121510062301325)) (lf 3277083)) (node (node (lf 117110136283269) (lf 116561118281812) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691421747) (lf 7305703363693911605260) (lf 3691421747) (lf 3691421747)) (node (lf 120960574849172) (lf 8560118002699601379364) (lf 120960574849172) (lf 120960574849172)) (lf 3342667)) (node (node (lf 121506840682637) (lf 999876089398525960) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691405471) (lf 6789167512429386874900) (lf 106115691405471) (lf 106115691405471)) (node (lf 130307766132933) (lf 8781505956480817807402) (lf 130307766132933) (lf 130307766132933)) (lf 3252619))) (node (node (node (lf 2483134469) (lf 116557292945492) (lf 2483134469) (lf 2483134469)) (node (lf 95668720124038) (lf 909820588183601160) (lf 95668720124038) (lf 95668720124038)) (node (lf 57730333810761) (lf 7674737329858134196246) (lf 57730333810761) (lf 57730333810761)) (node (lf 1941725) (lf 8781695123058330501190) (lf 1941725) (lf 1941725))) (node (node (lf 1695903) (lf 12080037940) (lf 1695903) (lf 1695903)) (node (lf 103915728511117) (lf 7305577262904345001996) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989323) (lf 7010591498306157215776) (lf 6375989323) (lf 6375989323)) (lf 3162411)) (node (node (lf 12416458901) (lf 14630469704) (lf 12416458901) (lf 12416458901)) (node (lf 101167217803412) (lf 7969876222341210996748) (lf 101167217803412) (lf 101167217803412)) (node (lf 1794139) (lf 8560054953404329705510) (lf 1794139) (lf 1794139)) (lf 3490133)) (node (node (lf 6375596059) (lf 1044916484389896200) (lf 6375596059) (lf 6375596059)) (node (lf 106115288670369) (lf 7305793440084505690132) (lf 106115288670369) (lf 106115288670369)) (node (lf 13208364209366475784230) (lf 7674728336952530599984) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 954848891969896476))) (node (node (node (lf 1368199) (lf 1053967664244621323) (lf 1368199) (lf 1368199)) (node (lf 7046832165) (lf 909828284765110280) (lf 7046832165) (lf 7046832165)) (node (lf 129206375243971) (lf 7969714100451206758426) (lf 129206375243971) (lf 129206375243971)) (lf 3547567)) (node (node (lf 14026940557) (lf 12080431156) (lf 14026940557) (lf 14026940557)) (node (lf 4228243499) (lf 7453178237092054122508) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 8560262115688654241824) (lf 1712209) (lf 1712209)) (lf 3506485)) (node (node (lf 85232590957989897410068490) (lf 14227914836) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576050203) (lf 7305586274501646270484) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853197) (lf 8191183122324250886182) (lf 14832853197) (lf 14832853197)) (lf 3318163)) (node (node (lf 2214846493) (lf 1071939182068416520) (lf 2214846493) (lf 2214846493)) (node (lf 55531042021443) (lf 5903651740395191353366) (lf 55531042021443) (lf 55531042021443)) (node (lf 1630361895557480490) (lf 8560145035292481929272) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 11543863340))) (node (node (node (lf 80999653353768227677749252) (lf 98966515908636) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102816082665643) (lf 999906875724562440) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495239061920104516) (lf 7453313352777456877594) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3293455)) (node (node (lf 46732801122323) (lf 12482838586) (lf 46732801122323) (lf 46732801122323)) (node (lf 1450033) (lf 6494001588452941152268) (lf 1450033) (lf 1450033)) (node (lf 5839151171) (lf 7969759141945038684196) (lf 5839151171) (lf 5839151171)) (lf 3547567)) (node (node (lf 15944730714125) (lf 1966182) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107357) (lf 7969714097152671875092) (lf 12685107357) (lf 12685107357)) (node (lf 778273) (lf 8560181054193896308774) (lf 778273) (lf 778273)) (lf 3441003)) (node (node (lf 11208532131) (lf 891800691847462920) (lf 11208532131) (lf 11208532131)) (node (lf 1026932878448541828) (lf 6493992586751244533782) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906480301) (lf 8781560007372927746104) (lf 15906480301) (lf 15906480301)) (lf 1105974))))))
set_option maxRecDepth 524288 in
private def p31104 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d2a39fc7650e7d1ca63b287288d531d9435447818f261e023bcc7930ef11c9e3c987268edb1e4c3b646578f52195a3bdc7a90ef51dce3d487728dfb1bf43c847358dfa1cd2382c6fd0e091d7e3af878e8ebb1e343ae474f8f1a1d3a359c78d0d65194e3d286528e031e94380463d8f3a18f23cac79b0c79195e3ca863c8027195c00946558caa004a329c6530025194632880129ef70bcc30783a105293ba607780571dd13dde0d98f769d9b0dec7664eab80e63aaa756c0731d593a760398e9c9cc301847304e7181c639c2235c07508d5024e0378092811f01bc047446d80ea11b2238c07508e1090602f82408487017c121429580e60a52146c07305190a3e039828e852301cc148429380e60a4a098c05d02610236037808c811701bc045409180de02420b8c07102e105be038816e82eb01c40ba441b80c2106a20ec0610839105e1eb8416848b017c12242c3858619127bcc2fb1e253dbe14b8f6e9eef01a4076817b02b53dd62f886449ee71b74368c7930da13ca61c182c8834f17ec32241a5834e190c0d24f21837a3ca479081e29e5306f402c834f1e513dc62d083fe9edf0cac1104f6d8d221bda7b5c60f0c9d3da607184f08df71d7c37d4f678c860f0238fc6fd0e3d1a663d18698825303ac0944e5780e2074c7b146c18d8209f233ec0731cad029633e80a49ecb039426580c29ec703947b0c4cd01853d7e77e80828d131e343444f5d8856139a7adc06b1e113d161a786589e831c1c330465d80aa01b432e8f488e171a6c384467b87a23d0233bc0a50cf61e7c38586770f4619842158f451e953d660728f568e2f1e9438b4f5780e60ba4061446f80ea11ba7aac30f01853d4e02a8f529dd70294775812a9ea7018c002840e88e701d42394f5180be0bac0614f4f837a01a4077834f1e113d3601a80829e9312d402a83d11e913d2e02a8f4988561042396c72d09cd3d1e27580c29e8b001403146818d0202927a1c05502553d062ec84569e7f19dc05247978f4e1e5c31e4f3d8c5a0c6a37cc78d0df13cee31683169e730a5c1894ee38026029477186528d8f1d7c3634ee780e63b9a381c79f0e053cde10082cc9e6b188c73647118dfa1c4277ecefd01493cce02482b31e63080411046798cf20292772c35f014a3b940ad4f2f806e0154067817b00c61a140814f2d81ba0c4a795c6650cdd3ca6077812884f30d7c13c4f2789fa15b42a2423f80be08fa792c06b04f11bae3d386ea9e47015406781b503c604a4790c6910d613c7e39a86fd0ce93c76363875f0ce53c6e06e82bb06253c0e03780dd05763c0a35ec7930d7904d609a8133078508fe175823e9e0f0c841068f068ea71e9c3a9467f8cfe029239cc7a70e713c66190832e9e2f0c841b14f1586420cb2342c6850f4a198a789c4cf01853c460ac8f0c9e1f0ce41104f0d86423c1a360c0a51dc61b0235fc7a30d7d3c2e0fd85b504751ade3cf86b68ccb1e7c3324f0980ae0294775812e9e0f0cb476783628dd31ea4374466d8f4a19b2782c5991d0718f474187669e0701240454f018f4a1b0277fc1b302fa02940408efd8cee1e8c335465d8e22029432e86809df719ec0524ef98f3e1c2a77bc3d10a56105277ac0570cb13bce02b81289de301d4777c4c901853bb677580a48cb3196405246918f3e1a42775c6910f3e19ea32cc6590cf91a363d1868c8d3f0bdc11ec05f04791a4e3c6869e8cb3196434981289dd306ec094469b8f4a1a6a773c20105291c1e3d187069dcb1a6c771c7a50cf105ce03881729dc302ac1894edf8d261e3435c4edd8f4a1a12741c7a90f2908ae039822a8d7701d4741465b8cb61aea3bec7a70ef908ae17982908447088c00d822a82ef01c407b81769db7017c17b823f83fe08fa76cc01d00620882373c07102ed197e32f86e69d9f3b3c3744ed782b2060a36cc7a70db13b5607181f29da710342964ed180920892371c7a90dc53b3e3d486d69d9b046c19e4ecb89f6142a764c55f0c893b1e18f823506a11e663cc863c9d8b13ac31946a58d4a1cee3d0873a8ea31d443d486a29d8715141b18ec18eb21d943784ebf8e6e3af63d487509d7703841894eb98a8a3ade31e87550f421e6275ac52d0e6e1d0e3d487429d671a9436dc7a10db53ac6188830901853abe1c286449d5b0bcc1464eab85e20a3a754c5630bf60fd425344f78be2157c23084a689db13b405784f69d4f14d4752c4f90a113a8e00c802f07f93a861b883751d3f01cc10082f3051d3a7610082b105193a6e1d083709cd70f5c7354e9980ea13441eb84729d2f3a5c54c842915113a5e7478a9d085a2a1a74ac37d06e93a4e05580af0ae91bd63d186f49d230e0c3224e8f887e109c546441980c21062746c70d1d171e343494e8986f60cea743c1d702613a1605a80bb0065105e03084d1082d3a0e26984729d0322f41be890e9cff18bc31b82ef1cfb136c0614e7b899a39e60e685749cef22cc1be89049ceb02a405b81f29ce722ac1be88fc9ce3133427a4e6f817a07ca736c0e1077e0c6a735c07509a211aa731c07507aa398a734c4cb1ccf01841e984189ccb132c27a4e63890e13242354e618996105a72fc21f043200ca72ec5671cb70e2c3224e598ace191272bc2f505211da63d387689cab113c2a4424584060bc41224e538ada394627e85429c9f14dc271840d088d) (ReplayFast.packedGroup 6 0xa43ef83831e1a0d6411e87f318c2089c2fe8fc11d213186037807300e20b3c2fe886704262f86630834f17c13c361c1835500de01cc1ac87f31e1a081c10982cf0bfa219a85dc0b1004e04c285cc5f9059942de13983650bba1e043774fc19f8221ea85ac76d0b2d42ce107905a9ecf190c7b38139078934fe11a8d3e9f83190c31f806f00e60c341664c7584e631d263dc07500e63f0209ac64302692ca65948c7a8dd71bac3724f2b806a018c7958792a1630e1465fc1ed07852b860c0817b15c1320e307863295e305fc5784b29965205f465f4b339772320c0bf8b32a15f012c04750ad83fe08f2855d04907160232854c05903ee1942853c0e1077e0c4a852c4c107a216d420a44138b6a104a851c0ef1dd5428603684bf0e29427e13590851ac1427606580d51311426e2bc85811535426606e82ad011d425e0e8836d02dd425607090938396030a848c0e1211f0734061508d89b21072845c2e9051e0c5c2f685e2a1130ba4154908784020a32842d08514aa09546a7508584d2093c1338a34a107162c2cd508188f211dc55e4dc19b82103a83fcc45188e16bc608507d85ae0b6c5cd507b88f2020278ec1fb00fe3c747925079837603bc0ad507785da0eaa83ac4ef137136466a68d9101a213047754f65808a3d92839c5d90c1141c603982f3018541be2f885e4a0db15840d646858876141c3428062a0d703ac0778aac8d0b1a14082506985860882833c6530cc53bae02b8eeaa0cb021c1664eed839e03dc098412d836a3bb4096506383a20db417983aaa0c30b0418ec0dd011d0c5618e80ad0629417e2b38089035d41766ae83491829416e2c48598a0b313e4299850aa0af1dcc3b34f058b123c1282ac1130679414e08d905186b20cf2827c0f502dd41362f68644a0970834152502f8eca1dfa202d02f09050fee1fd801d0809412606f808ea08f0f541fe50458dc20cb2821c55d0a35410610e834086870d641a1503f82ce06b281ec73b0a1d40ee1c08644a0730e0419e50378ef61b2a81ac3f50b5140ce7678f18a0631584816502f8ef61c82816c1670aa93d561838f54a0570df432250298c2e030a813c11d0681409608a851aa0471b4437750218202061a80fc6d5054940761b48644a0370c341e246a38dd21a8a80cc2850bc9405e142836ea02b0c34319501386420d92808c2f5201f0804147500d80da01ac804500b8c960dc2804c58b0bbd401e2fc8e90a00b13ec2a4500380de036c0615001803208827ffc6410c86129a7fec55f0ab13e8e0f18fa300fd3fee025808c9ff30d7c1cd4ff7867201341134f61839a038c7b04e8d80ae14ac3d18e8d025d30966128431183d3fd60c0807e9fe70b641ca4ff1807610942088dc19e82018a6ddcdc11b9210ec6dd4dc1884a10bc6e04b43969e16d45a14fef85da0ecc79e4fed85de1894267861c9fd7073c07b816e9fd317fc2574fe783820d3c7794fe581ea071c0c5816e9fc7088c1c4833d04453f86066804108fa020a7efc5ef0bd13f76320862e9fb715943224fd9857e1912772c06b05be3b92360c06b05be0d7c3604fd7893e067c0464fd5877a1912165c2c105953f4e17683129fa305e419581029f9f3dcc1504f3d81ca3cf27e6c3b90c893f2e01a843708fa018c7e4cf2b01013f1e2f885e89f8b07541768fc387660eaa7e0c60f0bcd3efe1778623062d3ef631586449f770af43224fb985c23bea7dbc0c109dd3ed631684f49f6707641d54fb1873e030a7d7c2ed03b23d8a73ec1d91cf93eb61e6840e9f5718440614fa98bee19127d3c0f302613e9602883fc9ef3075402e8f789f4719b43574f6f82063dbc03f4e7d85f639f27d0c4d708393e7e343866e9f3b17b42f44f9b87a63e6626b84189f2f1a640ae4f0f8cca1a1c3488f0f00c53e5619083609f2711f40404f918ac6146a7c7c6ad03c53e360958edf04753e2e0958e8b00253e1e7c28f869f13132c2774f8781b613d27c2c6270c89068e06f81a3093e02327c1c03107fd3e06095868d0d053dfe295812e9efb1c543964f658a0e04127afc75f0c111a2634480129ebb0d741d54f4f8ac619127a6c4d91ccd128632b86d68597128404742c7859619041634f4b833a022a7a1c5a108011d2e3a587949e7f06cc33886b303c53cbe2f982cc9e1f041429a812a9e1706740cf8644858b012416284a5011d0b0e16282c29dff12943224ef78dc61b5a74bc0e309dd3a3e0338f5e9d0f032477f47a981b23d7232ec4bd0cb909e603582788cf701b433d456f898e15ba3d3c2e31e9d1e9602d8f0a8f4712fc77b47a181da3cba3cfc5c11d2d04a60da81288f3b01847b2479b836a3d0a3ccc4b71e951e4e0338f4c8f230134787478f88823a3a3c6c05d1d0d018e02a806282b701a40ad408380ce020a13dc06b04f50576034815c82bf01a40af441180b6104203fc06700fd114e0368452881f016c207441580b61052209c05b082508ee02c823a825f015c097412b80ae04aa096c05702591146036845088ab01b422a408180ce020213ec06b04f9115e03684568eef1e843cc476b8f421dda3a3c7a10e8d1d963d0876a8e471e9c39146cd8f4e1b3232ac79f0ca91a1e3cf86868e2b1e8c79f46518f46194237fc7a30e291bce37f86f28dc31bfc37046d58dfe1b52355c6ff0d551d8e3b287628eb31d943ac474b8eca)) (q (ReplayFast.packedGroup 6 0x279401e817f010206ec77e5195804a00542fb859f07fd464e53284e309ca21dc02e89cf136203ac28280bb016e15d40a38e7502f2464c4c9803d1f3f02047cf8104a32702ec012819d031a19142ac91918bee17b4236518f80ce01b43d889930926297a8c6c7b31dd5462e02e89cf037606d44f289f9031e39d28c4c2e505ae29a43118a46a30f446c3225185a2e62972833d06700c5460e0308a5d0852299a8c0c061137e10a44da517f80c201744ee842913a545f60308a09085227fa8bdc0610b8e103454651799d220c5a8bbc5890b2d45d61c1830d079145ce21584371bc144ae8958644a2e3157c81d516d80c245b48b7c42b086e2efa8b6c06122d726d420f89b2a2d31cd427347fb869e1fea8b3c06122ce38f42218a8aa2cf10ac2148aa6a2cb17f43224e3980c22a842158e389fe30f347f8516380c2017c515916199d609746a34d4b80c2017c2138441145533be02f8a2f19de09746a5481f8a6614e440f515f89420cb28aec2470496294a8adc061154a16d454451599532455e6c3915584a2374a8a9c31f04263c128a8c70107d9453e030805d1542276c2938a8aa29b02ec05484ef1d92452e05d80a909ea17dc2775149848e295282fc38b20bd451e24c8644a28b018402f843104b235e28a1c37b0c8945061c48e58a27f27cc12989f6a27b09641358ca2a2770aa4189513987420de41e251378ac2191289acbad135e09645c55131a17a3c62897c05f225e44c4899ccef04b22862898c05f049a0994517512f80be2a74896cd89049634b2895c5ff044944a61868224a24f091c523511d80be289488e8d42a24b09441258d02a247092c54e512180c229741258d14a23f018452e82511b61447612e8ce4a23700540118227070e08923a5c74b1da5436e05d80a921b5446605d80250912153c2354f538cce1c342158f529fe706dc7f9511786fa0dc288ac3cd0842103a889ce850831444626c8418a21f32f41288caea21b124c885c3d508d54426076817f02b9441e16d80cb1df5441622986070ebe1c72881c08b011e44061bf8e58a1ff15040af439b838a0b9c1cd50fd837603bc09750fb85ba08ea87cc05b0b6a01b42ec81fb21f21b2613d86c90dfa181a87cc3031e0f3c1c30350f787f201342d450f5832a413a879c7810ead43c63bd86d6a1df017c876c23d0052030a75cc32702b23ae2875c5450ea31d440c250e986f21912873c3e521c7162c2cb50e1839641c2864c461095d411e2e185890b2e11fc822c7290edd37ae2d385a500a2411a6cbc2810bc93546025809299d337ac53484251bed339e5128d55084a355a63dcd371ab217646b14c7386c221ee866887a98e3162c2cc90450ee1319603780730bfa0874167480b86c24334405436186c2204260dc5d91aa130161a48ce694431d0c29748478bf610021b0c803064e2f8485d807500de01cc3ef88471a76216c510883d180a21cc139844f18362c546cb834900fa0d843e586ef070a159432287812191301663d887a944334ec42d87df016a029c03a806f002e01cc0148563144221cc7ef85f10bce219c256864509ea0e141c086250f961fcc1148159042a3192510c7df04e6158c69d885b0fbe01d4037801700e600a4038887b0bee1914257838507020fd43e587f30452219c0ac821518c5211e43d884719d2438c3ef880317c242ec03a806f0bee2884256855f0ace216c3e5815921c20c9c039807104e631cc6388be50af60d247614a218bee211c87180b300ea01cc014882b0a72288411e8c051fbe21cc87390e50b1a21ba873c50907b21692872c32721a9301641588470fbe00ac00b802910ce100411283e51809438e03a807109f63ff442d4a218fbe02cc03a8073005218b431085e710e609cc11e807310de08d469b8d3504ce2882674c80317c242ec67450e198f621ca689c381067530161078c0499d320f442380b50166029c0158017005220ac1fe84ef047a138c1f08d6f186e0d2c6f24c059a2630141a58ce8a1bf0b7438a50dd87a23b8a86dc62109e931ee2f68c7aa1b31e5486bc73f0a11435639f8794a1a717d432250d18b32433e3b686dca19b0e0c0378073061a42e2865c31f065d42fe2608fc18c163c1e3af867e9b3b2dcc0be8ab099f3083c670c58b0b312ff667c8bfd069e338269dc07500e231862ae855897c30d5485d881110062f8463087cb02b2216c69d855d108e42fc1938101065e1b7c39f905910a534ee40890bb17c231843e5815910b601d4038855898c3200c059802918c208f47838d3b1f821f7a69dc56110b6159c41e807500de005c039802900e20a5c3c88225034a3f7c1da887304e6113c69d8d9c98c3200c059806f005201c463087df047a3c1c31f85650ace1584423883d10b6432c86680fb03da0692866c4fb00ea01cc28683e710ce0d647ef87f310e60834139844f19f5432e193807500e61cdc374887b18f621cc139844f06c234ee60d834f1a75432643d85f50bee17b4433883d10e6431e2c58273218b113c2ef50c38a16430619790bd8dc21d02632c06f00e601c456a8c6305363192783c38500de01c40f681aa98c30e14037807300e20b1c16783bf0c7e06aa5f0cbe118c20d541ac8f070fe52f866308803016600a403890bd047a2f8410690bf86b21fca85ec297002e00a4786c3590441318640180b3002e) (ReplayFast.packedGroup 6 0x9646bd4b9b869a01840a18e3a971f2da40cd8425086210bc5c781431c492e3e217843116d2066c0a18b8f027e337a5c7c42f03362da40a18431017602a42708e4709de12745ac80c7090e390c25e806d00be363c725805d171e014c435840d0b6a2a3c726864d1c292e3e0a18c5096d3138405d80a900be2da45c7843117ae2e6427a8b9b17ba16d44354b9b80be2e645c9c62504a22eb25c7cb6900c2017c5c88b8784b22f3a5b4c4e1017602a40308b69179213d402f806117222f245bbc62d04a22e9a5b4c4e1004a00540118425085e1f5c5e08bd516d214445bb83ff171e2e1c88d912a971f017c1258b94971317fc7484b7780be2e542d08b5c96d310943eb8bc100be2e545e68b5d84962e1a3ebc0bb015213bc27a862d21b6452c02f87d7171e09445d247d788ea18b4243849d09323e145cf87d716d22b045e98067098a2d725b4cb9f00da12f45aecb9d016e02a4029802107160e0c0b781f304a22ddc55b8baf16d200d41728e868faf02dc054805f00ba014c0108b8b16ba2e4c55980d120fa12f401a87d7052e0e2c1c18e8f02de07cc0dd81b518a91f5e02f8b9b172602e4011828d0bce2e2414d85d90fad2e7e05b80a900be0174029837f06fa0de40f98b9d16ea2e2c5ae8b931566033c0da907d00da12f401a8e8f1d0e0a6c5b3836b17112e765ce8251175d2e765ce825117512e762da82e5098a02e401183d1220a175c2ec828f04a22e720cdc4e1017602e4054806100be008c0cd8bb717662e3427a84ef084a10c423a8bb11776121c24c90db176a3e145de84bd07a20b942da91050bae17645cf829506fa0a3a0cdce1b0282138405d80b9016e02a4030805f0046447c1a68d5d1be2380421284ef2296436c6f384751c0e121c24c8645098a0b942da8dfb03360f4476a910506f2175c2ec82951b31447e88f8445085e37d288fcdf10862381270dc05d029e018429e85151c3637a66f4843d084a37d26f4cde1086237a270dc0bb01520184270911d09ea017c3168813084a386a88ecdef1f3f10946f24f439c062f3471cc24b1a31386e6aa8cd584a236ba5e6c025002a3d0a5e3d125223906860d0808a970b37bc5afc4f51027018402f8d5704b2447c3168df4832b02dc0108015032a43d41bd812089c3138403087b514ba11048b9844310252d26030805f1073447c6ab481380c229746fa8df100be355c0128015049634542d0911b08020ffc8d087b78a221912270c7b500c201748d384e116be20e462144e189ca138c3da8239234e1edc29e81450886138426f80bb016e01845a4916d179a2f3c5bd85110aea14fc4098cd5001e000c0778b6d0aa22f1c228871f0cea2e140408abe99ab01845bd81b500be2e440298835157e2e1602f806117220054011824b04a22e145d38c918b420aec112483580ce00d4040866f0cd61a4438a82331de5204e05b8061004205e46488abf02fa2db42a8816f19aa20d41bc881299ab46842564c91816e02a40108015011a022c24984a51ffa40ac0b74b4989ca138c3da8239234e1edc29e8505028a10dc05b80a900c2008400a803701d620e466a8e1b036a144462d8b491c7205e40bd808d1922124c2a981709c7300dc08286870d62078a62dc1811f3d20e611c84e30f6a469c3db853d028a137c05d80b70aea157428f8839106a46843224835804a005441a83fe907320e4320855d0a3e02a400a8e3918b6124c045837d2331316e03084ad0aa21f1c56ecadd18b605fc5764add830205ec56e4e398c820dfc8cc8551092606923dbc4370886110405d80b700c2017c01280151c7238ec70c8d7b0aea410c3db8400a34f04fc11c84410f6a01840a1858519a520d632285fb0bea20d28d2c59f0c8946862fb8876a2cf157c8ce47b18f6235ea77ec4610bc52a3e1a782e302591ede2d087b18496349211cc239069b14dc427423989c61ed40308a8b0f62017c515805d13a6138427280bb016e014c0128a89028605144da89ff01d606d477e853d0aea14fc2ae851f0f6e196477d86790d020d341a787170dfa29b43268a8f0c12182c2eb858d04721d2c27f865508a200f45428997092611b23dbc05f00c21edc5154efd80c201744e981b501d6017c5158eeb0f6f0b941718a8f0c9a29b23d8c06100da01a43d887b7150a27a42fb8551233929fe2ff808909611ed643b842b0852138427184e514fe459c3da8a669063009400a85f70bea0ffa3dac42900be10ac51a917f084e2a8c26f8143028a26fc8be80eb036a1ed4539864d155218bc2da85f710611ed6029834f05c619648c6840d0f6929fe20f842b084e02ec05b8efd14fa296c53f91a10aea15740a1851ea34702ec0129190a343107c21584270a7a29f28cfc3d108a146562da860a9dfb3bf429e9194a14706ec851519d816e00840b891010dcd466e27d85090e6e3af42a2817b03c546662af80b700423ff4256819902dd4656215842723293bf621584271dfa465671c805f146201744ec86470c96456c3fd8a709dfb465428885151dfa10ac40c8645016e02a4010801521d20eec1c18385011605bc3e39197a32626a44c1817d134d464e8c9898902fe27828c9c18102f6261a77ec41f0856138427184e5016e02a402f805d00a6008400a8a25139e296c28a85111362463c8c9887723124654874864507060e14045816f1326))) (q (q (ReplayFast.packedGroup 6 0x18440f8a5d0876378240fc42f0842296a3dcc7b1066e04b40308bb914c637c471384251bcd1ec619b812d017602a427784990ac61ec43dc806113762f2c2128bc28f6304b431f8337017602a42778643229a4674244849f0ace158c24c847501e201740108015027e04841ac87b90f62205429589d9084a30e23dcc81f225620fa3d8c06100be01740298a89188235ec6698b471c5a323c0e180cf097e1e4607789bc866f04b40788061004644843c8813f066e426c6568bb10f6238cc21b8b9f1c311ec6030805d103e10ec2208e17187e145c292883e866f04fc19b881f085e109c2918421107e145c53d4337a342017c0118a8f084a10ac19b412d81e204b43d891210f221ee45cd813f151d2e6e5cd8427027e39325cdc061150e15dc54447b980c21ee46568b9b08822e961288dc6973701845cd8cac8f73017c217842b22ad1ec609680f10f621ee4030805f17aa36dc88f8bd5017602a427a84df084a1f5c8ad825100be008c5d28d70a2b7137c030805f00462e946dd511f97aa017c88f84311bb209446c7511f97aa018402f8db79b922f6e1288d7a97ab213c217806100be01742928c1f04a23042425cb91027e32a23dcc7b1025a017c3dc8d5d107309446db47b980c2017c21788388f6303c403087b114ba2f5453147b18f6204b407887b9027e212c5eac523109d212e03091aa8f73018402f805d14a62a244ec8a310a561ee41298aa28f73017c51890db22b6212a3d9c42d087229da3d8c0f100c201744da89a50a56213a096c0b90152018409687910f6226d44dd842d084226fc3d989b28f6304b43c880b901521ec42128431085e2f6c5e187b38c5a3cf48a491788f631e4405c806100ba2ecc5e58445179e05241df8f3c8f2301843c887b1179611045e447b1885e10ac5ea479180c21ee44da412d81e2008c3d987b122421e4409f812d21362a3c2138e4d8af2280a096c3b91c36017c7268e13085e10ac0964e4d80c22f7465647b1817602a403091a7223e02ec05c80a900be0174011879107723cf427a86250f6210c42178d8f18a2393429585b510951ec6030805f235211143d851a980c2017c693824b1afd469e05d80b9015201848d3813f07723cf427a862523522a248d5c57913fd46a602f805d23522764518915b0a56212a8d4c42d0af228228d3c0bb0152018452e8a63085a3ed453347b3817602a43d991211f7a13d288fcfb5223d44860309121234e10bc2158e00a34f37c42208dee8f671ecc07851a180c2384c3cf91a7084e2a727fbcff71c32111470e4ff7887610f471d4cd9884a10c42178e248f670184322813f22961ecc70d88310c5233645d8909a99b33364709c42f23413366030879f1fee2a3a3d9d14b076646ac3d98a8f084e066c8d44a8f940a15f454c47b38986017c02e8053085610bc66c8d87189a384c067852b0f662a3a8d5d14b00c2426c0cd8bb0a13715ac03089ff21362a228d4c42d085e2a728d3c0610f3e2a8a8d0c42b0862391a8ccd0cf0b391e4615c87909c87390c3225149817602a424d883109e144ae29a8842a24f0bfc1289162a243018452e8a63084e298283ec37d02dd3fde0308fc1951a108454041a1815200540d04e4387723cf2713c025002a126428b83fc9c3702e4054831a8c4f02ec0548627091613c26a5c06100be10ac6a54dfb804a005420085fb07f93316662842b19853336665842b19993666533842314b533563168cd49b23158c28c4d4b9aae110c6fa8bcd2241337e1a78e10973f2e7c5eec24b17b932b6030805f1af6352c6bc4bdd9a4a11046914bb1976211042218e3a976338cc2228e3497272e4c5ee4ba384a22e8a4dec17d10691ee64dd8427137103c605d80b70152018402f805d00a61384078834d0f7226e44da89b1134a26f44dd84f509de11d40a289a9036a14f42ba85630a7e147c243849d136e260c03684bd07a22ec422880c90c5a436c38f89af20fa1a02005c05d134a06d405d80a909ea017c4d68061136a014c31690db135e270483e80d5098a16d45e984150016003c7754bd38e1a3be47458efb000e04aa5d8c05f135a01844da8bb5137d1ee61a680f100c21ee452e806102862a223dcc34d0f712ebe2118a7a975b2aa42118a828f7313840788bad176202ec0548a6109ea2ebc533862d148e035402f8a2521b629a42da84c5231201744e781b500a61ee47e04bbd8ebe182a5d8c0f100be050c5188bb1176b16c44354bb181e2138454c805f14622a8c86d915b10d52ebe0788a630846296c28a853c975b2eb4531814113f12eb60a1813f14092ea68a48a34973b017c8938a2496d30fd42e8419b817202a431485d50bfa0c5a078c19b16d2050c0784b8f8e2e1ad2078cb9d085e10945c78b690336138405d80a900be008c07884f5066f361c7108b9f049634aa078cb9d085e10945c78b690336138402f802310d603c419b8ba5825a2e7e2d08ff6866f388486d8e26825b04b4125825d1b0e18b46a6412d99e234ac128862d1a1903c626286010f7210bc21280bb0152017c20685b50b66361c6b884ef229618b424c84870c8a35346c0833705b61fbc02f8d4d01a2017460a8053027e32b40da812d1b220c7c07884a1065d2e761a68b8f09c202ec054806100be38cc6bd84f50c5a2e6e1288dc8971f2da40cd8b8f1736050c222806100be) (ReplayFast.packedGroup 6 0x2e405b80a900c2017c010817903022b74582816f04a20de41be8313163d0656030805d13a6002c52e81950f8227fc0da80eb02563a2c3478997025a2a1a4cbc06113fe02ec05484ef229613d44d289b3007a01144cb849d14ed26ce23a866d00c201744e980eb00be28ac0298805132e127453b848d13662a1451e83cf109126ce05480150116017c0308a2b134e0ab450a89a9848e2932402c1811009269e05480150566022a4d2c4751dba19b4030805d13a627fc075805f145603ec05c8053002a008c0bc905f0ace20fc4cb849d091a29dc5428045079e040c424806d00260cac51e81f7051a28541bf82291f0a1692424c06b03f6194a41fc03d100b032404047c180c21f040a28a888f8314e4030805d0a6203ec05b8021107e26944cb87c113d205c40c681488f83018407d883f134a265c0548015134e023404585ff0f8226a44248159205620124d4c061093e128c543843314ed269e030805d13a603ac0dd812b0d1e3b744d289970a6203ec0bc8105008a010c53b8a15029202a41628f0a934b018402e89d301d626944f481bb1f0221aa4d2c03d00c201744e980eb00be28ac05c80b7004205c43738179020a1a0c343868d0cde3f9c0958a6d012e06d41b6807f13fe28f414b829b214e293241fc531208620fa435c03d02fe04123d8c0b70042063c1b4816e866f0054011833520d1068e0648c5a832b018452e80bb015214dc544819509de13d40d1853d0ac63e1402f8061145601744e987ff069e29b41d68818834745ec43541a18ac60fd428f419580c22a1c52e8537151205144ff812d8afa1382078c5630a3d002e03080f1025a065419b87b1034226d44d3800b084626ca005c05d028a050c4d289a90a56002a0d0c0bb01521ec427a84ef066e0654078806100be017402980151362297451289cf14b6130c6cc81c30a560f3486d862d231233a452385b5082a1c445b18993034612347c28a5f034243e415b8a3a8f630cdc0ca80610f62297452d841f14c11ec60ca83370f6227025cdc06113fa280c20f89fe972b01845ca8a77150e10d45464b95951e2a0420f8a9c9727107c5174b919336107c4ca4b879496107c5284b778c5239b25b1c06705ae032c34049b5828626d24dec2d713792d8602e89d116bb107c4eb4a8f88522eba4e0d16d137126f616e8a389367050c4df49a7828626ca19bc12d00c2017c19b89a71aae050c5c849a7817626f405484f5134e10f419b812d102602ec05484f500c2050c5bb8bce937b269c21b8337025a01846f78143179126de14f8082934f0cdc0ca812d00c237840a18bbe8faf0b5c7434337885610940ca80bb0152018402f8337223a0cee6f48d5519aa13d219bc12d032a1094215843102862f043eb8bc4832b04b405d80a9004a005419b833b07fa14540ca89a7085610c42778bd6934f009400a83fd0a2a02ec054918120e906560968025002a0cec1fe851507fe0cdc0ca80f1017602a42d0814509de269c4d4857d1371269e02f842b16ba2e5219dc195025a050c19d47b980ba06e40e189c486771ee419b83d901e2017419d852b134a2d8421887d716c50cee3dc80f1066e130c0ca83d9025a017c02e89a7086226dc3eb8b61172a070c19d8ac3094612944dd8251175526ee05c80a91f9a3f64189433b87b21f5c23a8035018e26ec5d5819b06763f3402f8b95017202a40298e1b0626188c14b8bd905ca3a3a19dc05f172a01745b08475016e014c01085670abe05140b88b7d06762dba4ddc05f04a22e524dbc9a708ea130c05d80a900be01745eb8b9916c6121c24e84f503862f4456483d1136e42945c949b7818e01b402f8b990172014c01187091df21c5c3368efb08a61e4c16e85d7052e0a3c5d049a788ea130c05b805f00ba014c01089b9134a26b44dd8499090e12740e189b713060f444de89bf0b621e8c384871708a214fc2a089a70f2205c40a281ae937b02ec05484f500be26b402990db0c5a27044d790a51df2441a3dcc0f1066e0654096842b0f7126ee033806d1306124c4db47b98afa05144d44337832a04b40788061066e1ee45e4857d028a2dea3dcc1950f63050c0964791816e0084373837f02e10cee0678790866f04b40ca814300c226d402f8b91017602a427a8251174e18b45c34195817602a419d819509ea01844098a5c832b0cec3d8833701e21ee44d88025002a0ff42438a5f08ea02ec05484f5032a299c5e6862d173a284a0cac3d100ba273c02f8a250986014c2d887a30e121c5c228854113ca06547de881f84a6291a3dcc0f109860cec01280150f620ff424e80bb0152017c02e84310f7230ac6b08b35038614ac06384f5103e09446dc481f80be358402e8c2b004a00541fe84871bfa014c3128e0d05ca2f4c85247b986761ec45e680bb015213d43168bc68f630cec09680bb0152018402f851513622ecc5c68431177613d43168ba2867704b4030833b0a2a26c45d9842b176d0cee02f87b1067629846ad84311e850cee07887b1025a10ac19d47b180c237bc0308d4b14b90cde09680f100c2009400a851107fa12643d88337176637bc0a0857d19851ec601280150a220ff424c8a61067726c40a0857d13f10cde0128015025a14441fe85670932190c010842b08622edc7018121179a0cea096c0bb015204b419b87b10f72207c24c84ee903f)) (q (ReplayFast.packedGroup 6 0x8b46cd8659055206d40e08313198e0edc6ef4337838614ac0954195817602a4030819507b60cdc8b98b84866f0f6c5a483db032a002c02e8061184e03ac19b881310d237bc0698aed1be6070c25c8b3b017202dc05483b70ce607cc1d5837f0f6e14f259dc05d00c2309c02f8d5700a6376c171834f0f5b1eb432c4aed87b601840ca88691bde15ac2704869817602a45af4813801601741ed87c181f605321edc337032a02ec054806107b6204c57687c11b9211042228dc71b9a13bc030805f1a8e02ec054849904962cec68347c195da204c19b87c103291efe0548025002a02341fe81790f7d1f06030805f0f8221a42228b4584a235fa3e0c3db0f82094465647c1817602a427780bb015212643e08b3b8b42446c7c284f4965b00540118bcd0b42089c282832b020d2c7e05d80a9002a3f5c7c3849d21552bb60a2833694db0a7c03f4813866e204c0ca486980c2017c5ed481387b6018402f81451b762f6c030805f087609446b543db87b60efc05c806116ee452c33987ab8f5610dc21e8e348f57385c2218e1c8ce702e40548025002a20c418c85ff0bfa0ffa1edc061017602a41ed8673028a13bc5d846c7857226ca339c3bf01723cf40a28061004a0054656867307fe16845ee46738ce6110421d8e168ce7386421b8e3287b70efc05c80b701520e5432290a7071607ca1cac0b70152159c0f94337832a002c030805f066e330c65487ab19720e541ed82bb0d8d0f6e03080b901520054045808f0ace204c66b89bb0c520c5a1cac06100be32a401b8aed018e0e541ed866f00fe0a5c33986c784963272339c0b9015200540118a6c87b70e54030805d17ea03ac02f8ca9006e1a1c348824b020a3f9c12c8c9d0a0a332466b8bcd1fde332c21b8cd0872b0184576805d17ea03ac02f8ca9006e02dc010817915ba05bc1ae83db19920704171834f1fce1a5437d839487b7008405b816f06ba02e405480610766425c6588f3900be018465481fb05ba031c0338053004a005479286c30d8e1954339824b0f26096464e847507b6335c7b88cca8f57065419b87aa9027110c21e8cd1093a332a3d5c05f00c209446544337866e1eac0ca806100be04b443447bf8a0a04123d5c12d163e1eac3df8337032a002c030805f00ba37bc6bc8c3f01d6204c1d98cdf1e45204e0308b2d191a018405c80a906260c6c2fc8813228a38d2409c05f00c235e405b80210c46191471b856105ca1b9c1ae8812963f1eac19b81950016033c07d806100be01740a38b1f025a35e461f8c8d165a0ecc7908e10965b00dc030805f1af2033c05c80a90496348c18982bb052e2d1479f807e963f0654005812d004202dc0b7835d00c2017c6bc881305c60b7470890971b45204e030805f1af2033c01b80b901520054011824b1a46204c536cf0d0625204e14b82bb05522d1478e8da28f570cdc0ca800b00c2017c0bc8181102635e45a28a6d1e061eaa536c06100be21a65d28d78902700840bc80b70016065421b881302e206043df833700c202a402f801510d232b45828d6b011a129451e864490d3002c05b81790042065421b8443102605c422081810f7e01844348b3b16962d1c51e8a6d150b066c3224a3d804a00542af89e98a220ff2256c55f095921a63df80a9002a023404585ff016e00847648170902705ec0bc80610152017c00a8add18d631f4643808d094612944dd825118f11efe19b81950d5e04b402f80611af21efc12889b30572371a3dfc06100be35e43d5c24b1a450da605c80b706d20eaa357c00b01f601740a345e7816e02a40108015033241f40454337832a02ec05c80b70152018402f805d0042008c19b81b5036606dc0dc8c1117da30bc62186af0c821e441b4855102de30f4326838b188e13d414685e71832204c2ec907f10d11abe19b81b500ba01840d98bed032a0174030805f182202ec05484ef229613d41ee825918890f768b38f84866f065400580cf006e02ec05b80a900c20084277914b09ea11d419b86af138219142b185670abe12640b88add0f561efc4f4843d07ba28f43378805169618b4536c251163d28f601b806100ba014c12889ff188a18b460f49ff8d2203ac094822f0ca927a60308b3b190e3cfc40249c1817602a48a584ef093e1912357c0bb015213d4277819500c2002c02f86af160a127424f8d6b1f0a10f46bf46af80ba018402f8c1101d602ec05484ef08ea033c01b8181100a316c33785051e1e14f46bd4337817602a427a914b032a002c067806100be0cdc35789c110262c144cbc18103c5204e316881304a2092c3e08997066a0e0c1ad49c1817602a427a914b032a018402f89e9087a27046bf49e9866e02ec05484ef08ea065400580cf006e018402f805d00a627a46088b051afe03ac0c0880518b619bc343869102061e6c0948265063e0cb485e8ea693d302ec05484f5229606544e0c061102609441258259132e373415c8d26932f190c03089b3134a341a19bc0bb015213d48a581950c8602e40548813066e1f047e682bf06251f06893806113811abe0ca800b019e00dc357866d00c202ec05486410c861f044cb8ff501020a5c23a84f1102626944d991271383458c4dac24b1a0d26ce00a8023066a08824d2c0b901523f3418949978c86190403080b900be2cb4582825104b22c7c7218b4a8f83) (ReplayFast.packedGroup 6 0x92c3fa8d0a8ff310ac897422f84a210942158431015208bc71182c51baa0aec4d2422f884a10ac11787f504a236fa3fac19b137508be215803701d602a40298025002a2cb416285a10d0626ec1ff868d092609446e7806d045d1eee212842b0862017c3dd87f5167a2c245aa85a122362a141288b228feb10c4215842501d6017c3df8d890f5a35ba3dfc18100ce033c01b80eb00a60054011822f0d1e19b476e8f6e845f06d4067803701d604a43cd8233045e10242058ee28f7710c4215805f225a10ac3dd87be8fc3141429e47bf8f6a33ba3ddc42b0496094468587b5950a066c3d8c3b9134a1abe1c3835a8b3f1094215843101d6018402f8ccd1956336c3578aef0b3e1eb60638037004a005401185a1165a0ffc112868708ea0a5c33787928d5f017c65580a90d5e327c16289bb04a232ea357c05f049632aa1cac1950002004c218842b084a0514030805f072a33346558cdb0a222f342cfc24b193d0e56009839507bb144429e4395832a10ac212800b016e00841ca85670abe05c4644817b0f8d0e5600983950aca14f21cac195084a10ac00580a9002a023459e81810f8d0c660c0817b15c5004e0ca8013085e002c215800101f601740a48319072a206402f8d87077e45521cac42f084a02ec05484ef2296191402f839509320ed46b88e0f069e1ffa18cc3bb1031004e00981950a4e213a116c48d1329004e00580fb00ba004c0a44043875a0da2009c001032a004c8d083dd001603ac54c84b7008602ec05c80b70152014c0f98179045a0c6453884e507560d742cf80a51dd61a4c295914f20f239e40b389ee8b3f00040098a99038608e21eec05f146202e416b82e514a63cd45524319816e02a402181f3045a017c518805305c60d3c0e084e50cb108b60338069133a06344f7404380be28c402983bf076a294c53882d701b20d3c0e087ac8027017c5188001001602ec05484ef2296004c1da83bb14e219141a7835903da158c3fa87bb02021f82009c195016e02a400581f3017613bc1ca8043133a019c01e914b00be28c407580b900a6008c1168aa11cf614fc322818f07160dfc4f7828d03764424521869d0d2607ec3488013081204aa116c1950a562052021c0bb033a0cec7c38a7d08462a8a000c1950016017400a8023045a273c07583dd14c2107c25b918314b61ed40e1852b1026291c000803d0086264c6488a128003167c23a8001045a002c02e89cf01d60f745308195096e107c52d87b5038614ac4098a470f621a3c76e866d0d5e460c02f8a25017202a402987bf1bf62f3450981f70ca60f4452f848f09263f544c980cd01063bac14b918906311efe02e89cf01d6017c51280b701521414082817903e60edc52c834f0ff1167e116800b00ba273c07583dd224229840ca84b7083e296c3da81c30a56204c52387b10d1e3b743579183004a00541fe83ff0a0a14442cf85a11faa284c021810502f239d2000c7b10d1e3b74116819507ba298420f8a5b001601744e780eb00ce00048c7899308ea1efa409c05d139e017c51282d701b246323dac22d032a0f743da8a608f6308b40ca800b00ba273c075805f144a3f9c52c83370c9629921eec22d0f620f7434a875f032a366402f8a25017602a403084f521b6462467484c523290f7605d80a909de065403087b1045a366435790db19d2131405d80a909ea18b4523805f144a462402e89cf001603ac7f38a5914b6011405b805308ea204c4c9806707ba032c2448f850762462c0f9871502f219ac0404813893e02ec7c3819d076239d21eec195045a297c25e806d08ea002c3d88a5b008a0f346cc805d139e03ac02f8a25017602a4029807710d2452c25784f50c86462431683dd148e279406581bb0cf11ec6005805d045a273c075805f144a065405d80a900a60cec4c9803d0ce611d4243849914be12f41e884f50f6e27e4434868f1fce204c52c81bb13ca1ec47c28fbd103e299a434c06700be289405c805300461c5c33686531092114c0fb8a3b0bae284c14782970552020c0658a46902708b4029800b00be289402e89cf0676264c3398475032a121c52f84bd07a21edc4fc80eb1fce04ac52c852b14ca39ec7fe87b122991ede01e806701d606d440280c90cde19ac34886550e2a08dc7794673817602a4277433b817602a4339422d832a02ec0548061085610c411680c7067637a47018b350ce71274277433b845a033c06880c7032a10ac212833b1b6a36bc58c8b1f19690cee05d80a91f6a08b406780c7032a10ac0548061002a448488e8b31198a13c419d86290c8a0afc7a5433b80c20654215911d045a031c59880cf06763312278c025002a128c4f4433b817202a400a831b062e07b41de82c1011a128c322422d832a10c4215806100be0054011822d224244746ad8e030496094468c8db5179a1684288822522363eea116c195084a02ec054806100be0cec0128015229208b41ed8bc70b420ffc88d914687b7452405d80b9015218b479e84f1062e1264748422d832a10c405d80a9045a37f424384ee845b0654218800b00be35841288db90496347c02e8c2b01d600dc029806d097a0f44116868f1fce377c1ed8cc7025206d44ff82331df50f6e05d80b9016e02a41db84ef09ea07cc1ca831307163ef2116c05d1856017c6b080b90152014c3298849045e)))) (q (q (q (ReplayFast.packedGroup 6 0x26444d082d701aa18ac1ca83ad06d2464a3c4c0bb015213bc23a81b500be014c0c080c90f6e0e5451a8a2305b61fe237dc22d13fa01142118a090c560eb405d80a909de436c2468a0b098a0da43c4462b817602a427784f509123e12116c0eb00a608b41e684230f86028c050809b098a102c315812b0d2a1bec3f088130f7e282486d8a0a9027295486d8a568f7f017c3df8a350ff3436c51b47e194e6436c53a47bf817602dc0548021069e3fcc0f1835d02f206040bd816f09de12344c3422d81d602ec054805f00a628a44fe8a4b05ae06d406a862b03c6060411684ee8f5b065400980430b3e189c0cd8001028a002c075805f00a61eb43df84bd07a21f0c51489fd149629ac16b81b501aa3d123e1c0eb00be014c02287c313e627dc4fd82d703823f9c1a786590d1e427476e8653109207dc4fa87e113e11f0e02280eb00be014c0da87c31492288c7f3834f05c61a3c32c8edd0ca6212406481f71472264450887e19e663f444d347c3836a011407580fb017602a402f805301aa1f0c51382d90c56078c0c084ef0a7a263424f851e8f8703540da805305ae27fc77d47bf80be014c5008a2d14f2293c53781b50846035416b834f152a196426290db152d1eee1b38e9c8f5b00042cf80b9016e1eb41d687bb07561904054801506fa440a3ddc6430c8202ec05484af09dd1ec60da80d51dd51ebe11085a88f5b000400980430b3e051400580bb01522704277914b095e159c2af919d23261f1a3c4d19300be014c4f989f713c2427416b81bb0729189e31387891381189e3c4806900da019c4ca89871332108c88c89a10c4e19123c4c06900ce01ac05c80b70042008c3c48987131e0dac146838b02dd1e26034806d015200542f390ab091a27aa2cfc043032a1e242cf806700d22e442f389ed083e279a2cfc789032a010c2cf819b170e0b5c0098001028a2e6c06a81b5001603ac02982bf0f5a29ec3d783cd008a21223d7c05314f629041e680450ca607dc50c82b113651e260ca80430b3e066c5c382d7002600040a28b9b01aa06d400580eb00a61e243d68a7b079a01143d7862b057e078c424865302f2060452081f71722269c50c47af804601ac03687af14822a448d186331ef60f1215fc68f057e19e23d6c043002600040a2812d17351e2602185d317290e5607587150d060e52315c6b10d5a1a4438a82bf881604aa0cdc043002600040ca800b057e2e540cd862b0ba519c60648fa283372e540cd86430f6118ae0ca80430016000400982bf028a2e6c315812d14f518ae0ca80430016000400982bf172a188c338859f028a2e6c20f8a850c560054035806700da29044cd8a91092a4262315c00b032a014c3154671953e107c541462b85ca16d426283cd008a27fc3c4860a8b3f017c5c98a28857f051405d80a900be08bc15f862b0c4a2eb42cf8643229a13bc8ce8567093e464c3e185ad0b6a28d22cfc2bf0c561ec47de42bf817602a427a422f817602a47da4043802600040a28195017602a42128431045e010c15f833b199e167c7da8cb68b3f017c19d8251194d0afe021822f032a10c4212800b002600040a280eb00be0afc6578ca715ce1eb464b83db04ba328a15fc043045e06542188425002600040a280bb01520afc2cf8fb5199d167e21881450172452433984991f9a3cf41258ca11c363ef415c89a4857f010c0098001032a002c15f814504a210c40758ae9197a092c3d68c9a857f010c0ca8425002600040a28251196d010e117819508621094005803701d602ec0548053019e06d402184ef09ea11d424c849f09121eec1288671163a36f40c084bd1069010e067822f032a10c4212800b000202ec05c80a90046167c12884ef229613d423a8043067612343df862d0c4a387c7158645097a0f442da82e5220a0afc2eb85d9051e36823dfc0bb015213bc246833b09ea06d4005819500a6370c6de90db1f0a01b425e8dc50bce0b9463b871502f63e3a021c0bb015213bc23a84f500a609442188425008619c458e87bf04963412338c1b5019e03ac3168625168238ac0c084c51069010e05d80a909de11d427a914b04a210c401b80eb00861a3c3368edd100a092c338862d1f7a269415c8afa8ce32c9c5968af6808702ec05484ef090e11d427a914b00a6094421880eb016e0cdc3cd8fe70812102c3db86710aea156432287e100862c6a3f0c62d1f9a0da459c467196b618b4592459f845e065421884250016004c00081b5019e00dc29880eb017602a402f84ef08ea167c3dd84870fc22c3c6c1880518b612f41e8866f0cd619c434886ff0d660cdc8cd84508fc302ec05484ef090e11d427a914b036a033c01b80eb00be436c3168f85103e1fe457f87e118b51fe602f881510261fe240fc4c5097a361240ac06700da2c1a409c0b900be008c16c82db05aa35a46a083670bc60a523fcc0cf006e017c02986790cda3b744028b2d04ba2bca3ddc0bb015213bc23a84f500be014c6b98b0321b618b403388051aea351433584c505b61c522cfc0bb015213d48a584ef036a033c01b80eb00be014c24e848d1ae635b486d89bb1f0a01b425e8d751a8a179c16d8c690cf205ec76e83958fc20412117c195086210ac212800b002600040a280a900be0e542cf87bb045e36246b787f519de0b142d09186845f10ac128822f0ff2) (ReplayFast.packedGroup 6 0x17c029863f0abe46740d184990912303c61d8acf17d630d41178067097a1f5c60e41a38ac611d402f805d0252304c6278ad317de123c5e68067100a03b46248239180d056e096815b09e2127c094415b884a10c402e80bb0152056c27a833b1f0a30ea0adceff025104b6218842b00ba02ec054805f004a005427781291826313c1ff85a1056d02e600980bb0152017405c84ef025a275a05cc00b002601740d18985030200f4033805f1392066c0ca80b900a6008c23a88050cd61a6437f812d13ae452c32284990abe12244e8919d13aa0f3421189c3097a114c4ee80ed03663a1c0ad85d7045e26f41ae82948347004c02e819b032a068c09489d709e245fc54289cd1dfe45fc02e805f1392009400a83ff0b42091c4e341a380ba02ec05484f509de0cec24f89d11f0a108c4ee419b802600040ca800b017602a402f805d00a605140cd83d9084a01142118b61139227140d189dd09de08bc86d89cd13be035416b84c50b6a08b42f3848d138627540d990be845b017402f89c9045e273416b89c501aa11d40d186430c82014c4c284af03023a1c11689c30f721e442a889da833700040a2805d0026065400580bb017202a402f80530046066c4e489c50346274409689d709de0cec23a8487130a275401e8181097a0f44402866b0d321bfc22884530a7e175c3c889c301da06cc743815b05ba0d7414a89ca8337017402f842b086208dc0948c4f1826066c15bc24b180d08de218823700ba10c4030805f056e305c125825118121b1c61242b780ba017c117819b056e092c12e8c0a856f017c02e8bfb04a22ffa11bc05d00be303c61d822f04a23072116c05d00be2724029822f139a0b5c33c866d14da01fc4e382971365068e05c805d004601ac0338069139626144e182b706d60a320cdc5a1223504a602e8b61084a10ac61b40d9831a0232021c4fb0a11004e009800b01d600040ca805f004a00540a280430336036409481a300ce01dc01e80cd045a08dc31f8511147a0ff45e6919d08ea464c096808113e628044f882398cd60f448544237801606540098001028a010c06c819b0252068c11680cd00ce12dc26f87b509c60da44fb8237038618aa11bc00b032a000400980430336036411c8128845b10a402f805322fa28d454a84790d5d068e0ca800b0002004c021819b01b204a40a2805f034604b44f941a3832a002c00080130086066c06c8129096e051407581a31402262403684f109c213940e1852b109a3bac41882d7137627da0d1c00b032a00040098043033603640968129828a009400a812908020ffc2888475034608b411b8a911406266c25282bf01aa0e5215fc0eb057e0e564dd8a50857f06d41e884bd00da02ec05b805305ae1ec415f852b0e2e1bec54d4237828a04a40128015034608b41ff847501d602ec05b8053067626642488988845b017c517833b1319068e00a802507fe11d4200850501d6017c01e822d034627ca116c03d00ee005401283ff08ea03ac05d80a900a61abc5018a0109ea12f41e8822d046e27dc84e8659038606ec0e08a0713c227ec3c4864d0f0e4654505423787b62ed4504422d85ae0b944fb8625141504a60a280eb00be014c0128015045a019c01e8673152228bc50184bd07a206d40c080c90d5e11d41fe8505020a0e54341868d0ca208dc09446738ce60fd429e478980a600843368849010227d40bc90968cb3014c357803d00ee019c07580210cb20afc1a7866d109227ec04089f502f2425c8c946af807a019c07581b501921abc402422d828a03ac05d80b700be014c116833b0ce626644c4898d08ea124603684bd07a206d4248899101aa0b5c3d882bf0a561c5c4cf86fb88a2189e29f8574892319cc24c805f067626348a483db1f9a26842d88816845b0514075805f152228bc501899b097a0f440da84f109222944116812b0d2e1c4420a85b10fea2a72248ca91097a01b402f8a2f01d60b5c3d8822d8a562a6c27880bb016e02a400a85750a7a0fd42ac808f0bce459206cc19b0086004c0008145001603ac0ca80fb017602a402f8025002a08b406c83fd08d6141428886fb145e280c0da862714a2124416b80d51336023c046838b0352154454d84c30a56463237dc19509c620b429584e08c4f00540cd802501b20ffc05d846d0bde004c1fe85110c4d124601e853f01d6280c0da8181020a1a0c3468699066e057454d855113d903660cd848f0922189c06c46af8cde19b434882bf0256028c20487b68c4f00047e680b901521914357831281b3066c2498013045a010c000814501b2019c4cd812d131103660cd8493091e11d4009822d008600040a28195001603ec05b80210c4e280c4fb8989096e45f406c862b038606ec50389e10aa21e440d781708c5700f402f89f305ae03ac02982bf1d1e3b7414f8b2d13e1189e0cd849308ea08b40218369025a266a2cfc55102e10da60da8043001603ac0ca805f00a60604064883f0cda04b415f8a2f05ae2942116c4870ce5066e02180130002051400580eb032a02ec054805f00a6066c2cf86270f5a08b437d81b509de11d424683691452292c4ca82d701aa060441f866d057d0da605d80a909de123423a81b501d6014c1e6804508460da4051809b098a0afc33688051342436c4d14369817602a4277848d036a017c0298789131a)) (q (ReplayFast.packedGroup 6 0x6414a80bd02dd207e05680ab052a00b40b74813902e157c4028feb0c8a0e0c404853d1025205e07a8120902b14e4299893c90270d6c0a54809838e07ca402c55f20551ff629c88cc8ff301447b847f5837a3b92360c1bd0d811fae0698f528fd344f488747e780ce441a3f2c3e3208d1f860e18e8c8fb70b7c7fc47a989761ea232ec0d30cb9117e070845e8473137c11c40538be6014a3ecc0ed10d500fe01f89b68faf095489247d388622a3a3e8ccd91fed1f360df90fe8f8b157c8644413898a104a3e1c0cd1f251efe17690948f77039479d47b9807a3fd23d8c0cd1f9509e616f82788cf712f433d456f838a15ba3d2c2e10f491e8e02d87a28f5b157481641a380a2068a0adc4b502b5167e0e9859e8f3f0e2482a4793807a20123c1c56714fd1ca62f98d968df70e0482946d381be42aa363c1cd1da90b2e06f82ca8d5f031c3c946a786f23a6a339c5ef0bc518ae17987ba8b2b0e1c632412d825a17b42f788610b2a18ac033806d00d617cc3ed8215054a1abc369412d8b2a01a4036806700d619cc37d86a7162a2b7c39486c7025a1f6c40a87830dde1e44404836d166e1ff4776834f15a11b1e033806d0c5617f436347298df61a9c3944789851e0bd417486348e53019c03685f90bea1654394822315f11ca62fa85f90f591a9e37d85950e5218ac23a863f00ce01ac3cf87890fb61e0c35386ef0f2220243dc87c50f621ed474c846f08e22c4c26483d5162e2c4420f88268f7301a40338185030e040407d88410f6e13242bf858516a51ede23683d50a3d1ec63d880c1051e0a44018902d08e11ec6237846d006240b414947898f121bec033806b0b2a1e7c2fa82230f5a2bd23c4c5950f3e18ac23a87890036007414780c108d91e262ca879f0c5611d43d880310f1211b406082908f6316543cf812d0bea1bec033828f04520ba43d6898b15e6094457b47898b2a1ca43cf86fb0c5611d403480670062080423684d50f122b541b6864e8f1317d43d685948df7165439487b10f6e037c06d80dd0ce61bec036806b0f1236a46d3857d19651e26056812d051e08043c447b78ce61bec31584750c7e01a403690af0122023c02387b90fb61e0c37787570f2220243db8855200a147c42047b98c5617d423a808f009201b403587b90f5a33ea3dcc475011e012400d812d051e0ba43d6806d1a12285c1288cec8f6f059c2ab47b18b2a1ca4339862b08ea01a403587b9015e037c237846d0062007437d878701261ed43db85950c5611d404985f504521ec23dcc62b08ea01a4035879f0122023c00d801d009211c423680c109920a3c3da87b10f6f1f6c404878306421bbc1b247b58c7e40b23d8c06900d617d43d68c631a0233f40c6857d19311eb6109820d0fa51e7e33986fb8df618aa339c62b00da019c03586728f2301a403590128f1f011c28f4787815a02bc147803108d91ca62ca862b00da019c03587870ce721c433985f510be085415286d30e52120c1f188228f0f165431586fb10f217d43c3878f044601b40358cfb0f2218a46d58265147d1e46035806d19f63654035806d04ba28fa3c7c7870b2a21e431586fb00da019c096878f015a0a3c10087890c5203745a68815049a2be23c7c5950c561bec096878710f217d43c7879f04461e423cfc06700da04b440a86290c3e2d345a785af10d91e46033806d15f220541238b208f1f04b43158475011e006c024828f05d21e2603687890f1e285c1288d088f1f091c1258a4e8f1333b46a4825d14591e1e2ca88790bea18ac37d84750c8201a4033806b09a611b42378031003a1544114878715b2318c8308c6f04ba278a3c3c2930f0b0a3c17983708f07019c03586d120951bee03680670bfa17e4363c861201a1e0c357c72909060f8c413467390e217e43ec4659842a0a92315c62b0bea17ec41b462b8c5620bc2fb88608c57019c035862b0cb217dc2f888710fb6403410a901f0f091966315806700d620dc3e885ed042a20cc1529037201918ae2fc85ff106d16563f585ed0fd217d43f3900d0f061ca403680670bee1f9424185f90f9a01ac3c286d50c561654152462b8bf21f342fa87e70bda1fa4806877f0eca33e22f3c37b06dd13c62e290b289cb0bac12144e1805a0064113449181b63d2a22fc3bf03e50f6e0ff8240872b17bc2d3436986f60dc21a6cfa702a10cee06f80908633135417a85e10c390afe0fd90fa856f013409042b586322bc462f423988561eaa116c22d0f3d08de1ba82a91d4108be1168a9d0f1e2a8a116ce131761080e4af83e712a1068e15485a103370804112419583a6413a0adc3cf08ee1142096c2031d5504a62d08051044a0ac415a8645093213b2077d16104a226d205cc5f108be178a054c5331245014e14282c88027012c045400b80d203bc0dd8ee28003017c02e819500260004005842f084a10ac2188c151872313462883db04a2308a005c05d069a2762000c05d002600040ca819b0016014c0a289c480a7017405d80a9004a0054215843100a613bc0948c4f07fa0ffc28891a480a7109421580b900ba014c02e814509322fca05cc43100ba02ec05480b909ea05147c28bf8817310ac02e8053828a2fda005c19b00ba004c0ca800b00be02e401b8425085610c4096815b00a6068c6098c4f150a094461041a3a2961912029c47500ba) (ReplayFast.packedGroup 6 0x120c42f847108de135432783a107aa08a4463847108de0f5401784d5099202fc22481710fca17e474a862f0c6609c42e082a90b5224ac2c590090efe1d9410985988fcb11243d7892b123224bc3f2891290bf08a44e088c9090608a44e085f70ac619148158917124e1124495858b06ba23a4739831f042a1e1c3aa885e9393011c06e808a8f0b1e141ba49c18bee158c87448c78aca045428f489b817e05c2216c43f087210b470b4483845215742aa816b09061cae39590e88f0f1b6c3b283311392166a395c3a10f0d120e114855d09061cac2fa902b0e4317d4390472b919208a424184490aba17d41fa851f01f624bc2c688c70c0223a42ed9035063e1dfc103889a890708a44e088c91256120c2ae855502d6206445584590bee01d422488c70c02185c395448384521eb4443892b0b1627044648449123222ac03e821509060f8c48949c987b203ec28f49c18bf208a42ae902a900b1574028804d0a3d1ebe2fa87ae845308a4402484190820a3a494c5f508de11c426484d5202a1eba490c5f9202920164918921126208a611483a11236193c4028928934b269487149b587ca439c4d2d0d70edd261627c8964922f17d448b492989aa11ba490c92904522484402891b08922612496c5f7220124a64908229100a232448dc3790742193c1b784d50c2e246c23948058bee2012490c22908de135432783a1119211241d089a4923f07b40d7491d8a720f9428448059cba201248dc031051d245e3d789d908e51ed605780c1062518ee26a862e845308a431f863b11ce1e1c1d089228c7708a43da863f11ce1e1c1d08887045218fc4738787074217dc2fa85f908922324455892b0c7624623c3c5f7234617e432080750c9e0dbc26a86170f0e030a48ac271201124461d0836e91b3430428748a789f2195a44ec9c90edd08a6114855f113a231c30088a71242112448f89111236163420685db0efe1dac46c472b9e8e1caa473c16b0aa91cae2c582150bb640bc39548dd881a23662e385b6914f08a444e89310abe227422488a7118e1804474892f063e16342ed877f0eee233e27c892491970c7c32b48c78c9e40742aa48c5846a10346a348c3846a33d2453c89d1191229646d85c311bd221618f832c8e57162c841859907b21704258862f0c6e01dc30082ff0bb640dc1534229938222748188721045222144e0889d0e4208a43958921113a112448e88a5122a239c10a807d063e229c36e88a986ae0cb2453c58b0eda1c9c3c0859911861202395c9c1113a1c8411488c48e431ebc4f44229845240c444e8886845322744e084490e4208a448b88a9125224b41f3821500fa1624241c483208a166a31dc3e700fa1caa114c9c10e42040444e8449045224641f388c70dba1cf4286863b09f20cc410a88a6918f162c3b687270f02438c23f88c39396176a44dc6db066108a644e89c10e4204044a788b700fa05e44ec846d006200bc00e8229012604841068ab08e4322742248721113522761bc89b49137233c44e88d911ba0f9c03e858909061c943b285970b86232a390c0750892231c2c588c307ce226c03e84830e4a1c843b2877b21c6176c2e086010c9e18bc31883a70752132407287ef018527ae82290e293d3276423649e78c0218ca4f1c0490125277e0da8eea8e57120c39586ab2042054c2aa47af806200743d749d9818202bc4ec49dd80fa120a4edc21500fa0a924ecc31310a91ebe1ea87ae93af0ff42d449c7809202324e0c37d1382271a4eac4df090127064e0837d20620dbc4da838f1192221c08088e9125e0c7c11a8357139f0d4477b90ca939b1dbc3b886e10e7e0cc431d850c9397180426f85c10c5d272639f850e938327041be89c7936a248a4e0c37d138226d449849c1a0620df422489b504e223244438101125e23a42c685df0efe1b6c1ab90ca937b11b442ac4c910a926de109905a8fcb138c3f249b58c8a153c35349b3899211b2419c1011065266e2998966902f0f9c752481387ae13442364805902620144cd89b513760df403a83a7075226cc05789b703e6006474a8eed06b6205c0a349bb86fa0dba4dbc37d06de0ea40b88374936b0df418682c9059a125416149b39eaa419406149a78706406a352c6a520b121c62b184870a31217e72989249027204c72e885f10e12626760836490e311244c48963113225b44ba887111c5217e4d389b310be248a4d3c9a713670c6449949a790be269c4644871820221c24d3c449134b24c44c2c927125e249447484fb1309268e18f8eb6933f0074113499b804a266a0f2c1e50185266e05d847293333b3c7ca49958e7e1dba4c4c9890c9e0bcc14a803108e602fc27490150755262626a82f5052a00c42394987839e03dc0b849859ca60c7c2c68eb692af081c2d448719ca63afc82c486b81c613d218cc3a1063108be0b89116845b08b4117486989f6401475f850890bf0a0c1be830d10be11cc01788691d2212243198f7b222d21a61b6817110c3071c1e2485f89d2215626a86329027204c2af8e5a909f0d340a7484da0263b3c78a48498eee1dfc2ef4841840216a241fc3e51d4d204e40988378abe155241ac31f0eed20ce37090ca906322640808962905f071c061482d8a7a0522411c5391289207e29b89569027201440f88231025209e17a863086330c6432748238036))) (q (q (ReplayFast.packedGroup 6 0x6340c98150963714ac8514b1988ba129a58bc27305492c4e23486729623108c544495b8ac205944ad8985949e15624adc56114f2155423681651d0905860b0898512b52c260b18554960721542374afb8b8e34fa523c03700c521a6523886895f3083478a4af7918209cc4704af58852110c52e4af18f1a051a576c5e90c260a320ccc1990c892ba61c49026959f075c0a74a47959e291a571c4cd09dd2b4e569863695bf0be411e4ad389de133c3184ad19b5a38541af8c9494c7357468d824b14c52b3e12e824714492a965338db904a2358251fca3f11dd291e6a187d7148d09a6842826d04d2095c51141eb8be619120f2c1eb03c9296652c8d4304b2291a548c5671fd129e62b085528d8307ec3604a7185de0c6a52cc25304d62892516ca3711910e761ce8fb0942f0e2c042830b0599274661b89d1085630ca501c1670ab126d645c821511bd268e67f8d290bb234c2453c3d3083521a65098ce504a2340a3f6c44f12950006000882886530f9c1f28934832313f4250416189f62962054c191065202a44bc411d84023b42054c32903220dfc05488db12563a6c4bd8167125a25bc4a78977089e259c47a858d063e2a3a054c0a9065206441bf811d06823a840b081670fda24aa196ca91065920d675883c88ffb07b41e247ad80a20ffc395c03104490ca63fe87ad0a7e02a439586a702a621a419488bb114222cc501858b09fa268a194c15306fe085441a88f107420c7c194836e906b0dfc79387550eae1b6c3c08835145a23e241ac4fd0b1620d447d83a113820dbc4768271218921a62b2837f11c223542c58f2707421d5c1b78781022a07b413885df035e113c50b89c111a11ff639587ad126223242c58933125a24944748919063e2a6a3d6c7fd0e5602a43d688b506fe21a410a86a707420dbc479831f065307b4194486981521eb446b47fd8152249c3d6c16706fe0dc432587ac8e5702a41bf811d067a0d6439547ed94e20e84100836e8e5724c41bf811d06823a840b38153040e162c49383eb0b321d9c75e8f2712490fae2e4891287bf229c3b3432984e20db41e183c506aa0bfc7e7832c824b17dc25840a9815206441bf895d12f20ca446d81251d36054c0b3896f09f60f7c3aa897711ea163441a43df9e4e259a194c79f024b064449540a981520dfc74d816702a60e840bc832910d204941ef896512d622cc47884fb0b16085418f90b106aa457a1efc37f1d36059c0a983df117625cc47c82151e4e1d5436d8a2c87bf13e4299858b07be15b479389b50eaa0f9441a88ea87bf13e445a88f3063e195c4b8876709e10ca64ac896112b623bc2c584fd1e4e1d54858883506b2234a092c8d511ae1fc43f688e1117e1ff427c856d1e4e162c4da872b0eaa0f7c1f581250e761ddc194905890d31e7c054c0a9124624c4464858b124a22ac27c821511d20c7c31e86e1146e0cb2054ca7906fe24cc491892d124e24944988919015221a254fc31f0f292a6e2278a8e952f13f43954a91a19e420a395c72b0a892a3e27e8eb71ca52a162c585dc8b7308d42dc472b8e5614ba528c4d30ae9292687985da940f14344ca90e2936b2944525491582a63c9a23fc44f08fd21a622783e7008621a439e81530f0224541ba49a58a7226d24a6c3e7008620b64ca859c832f0f9c4d24191929a1e7c1bf891b140e24cc8698a49032e0644776882c95070c7c27d90c291b30f8446c4a7f89f2436253cc37f02ce3a8453ac113068129ce05f84ee94e30e842f38a6f051d29262fa8a4894df030417a8a6d8aea193a3cfc3590f3d29ae269846e94cb13242374a518eaa1cec02148a9863e0834454494d86fe25340b38a511d3624ca528c56106fe434a527c4d308d929261ba837105e62922344c3e11d4d0ca61948689020528b618f837f065a24c41aa83a1197d253648d8a07129a28f446988d1119a235c47084fb14a1253648d8a65145a24fc4798973129a14e41f0831f12e216344c290d8945b281c27d8a6d14de205418f84fb14d6113c5278913128616345164a6b863e24c44a288bb07420f8428487410dc229aa537c4fb11f223ac51f8a5094db22bc48c895311da0e8418f89510b1a195c36b8a6ba1620d544e54a659236281c49188ef12b625844a4831f12be16345168a5989fa2562516c7770eaa28b252bc4fb089e295629c8a4f87c2138c5274a2d945a3952528c3e109c6113c527c50908fe1c9c39e4a4b89f615120d6c1a9035a036c0474a4990820a3c520c01b00620ff251fc53911d528f6466853911a528de1ab88e88e871d0c7694815902a28da51dc023040a0a1c06148399aba20e45314a3792b214dc49c4a2d82a61a9a4f6c44f13d9289e0e581a8942f0dbc1e282e901ba0c5a505c07100e60dca503c37f0aca434c46383f5022a24cc1bf83a103da06bc1e280dd215d280e45a8f271165280606080af062d27fe1d083c293fb006c04749fb85d20a3a4fac0c10ae927be1fa83d508d927b62718e4093b307bc1e2491f822a247a4e5c20d0659246e2fd9100922f0f5423849118a5a1cae3a3875486330de418c89108907011c04542298e5608a4241891708de135426489211261245e3958483123624c2114c48304522704498472b845215742aa816b0e56120c498485f8bf240aa3f2c2eb0c61120e241885f08de135432783a11192) (ReplayFast.packedGroup 6 0x2b642278159100d2b9e15a8b7095cb01bc038856518b5292601584188a87113c524854295bb09641358b8a947317fc72e401f803e00ac00b8029004e444a43dc07d09092076037807321711eae2e084310f550a666ce8b6482af2b94629817f16e5019612c826b04ca338a00fc07300e2055c032801f10223a54054401f85320964136815710e620741ae8055016a02cc058801f014e01d4037807300e243b485d8be11ab22c046338d571a6e30340638035097a0f4413b82750015217625e90dc80cb0194408884b903a20ae1d0886680cb055c439829904da09640598029047a0192410caf91ee62e120abccc9104101963e5829900ca055c0378071160a31ac0be817f1095055e14c84311055019602a807500de019403980711ab22c046338d571a6e031c01a815502ae12f41e8827504ee3b8a3eac17f15cd0a6614c87d50166029c0398071062e0c4c4c78c73075e0dd23eac87b10391f3e56e8b6c8533208466b885d0f9e1e8c14c47cf80de01cc2fe8a388533005c014822105321f542e387ce90bb02cc0588c7307550a66037807310ba33644c582991321336614d829d1421335e410881d00de01cc43383610bfa0e0c1664cd58bf228e61be82cc941f1454200498f998a219e039807106e70de41b947a380e601c41bd83748e171e8c38587cc90bb263c507829f1471208641085c510cd208642e85c91041334e2fd85a699a317ec2d24ccd8aca332e1c290d2999301cc03a8fde80a70a141be8053065f0b3c192c0dd011903f619280fd065d33168668360997f13542a94cbd8aa239e22cec485208a167265dc0cf00c51d36383874c997324840544cb79e82302a2cbce830b2d32d624e8ffa996704044684cb181a61faa656c1011111266e4cd895c99572ebc3174bf7808a2fda654c321194f09cc1b24c9f850a0a2c1124c9d986613943184c99838e1a9a64ac38b1fb531c61098357063e31c2648c3a1078106567fe81950aa5286650c842f1a45323e00d8f82991b17f42d345198ac60fd428c4baf89b62eba5b1c1d316c5322611a832706a12ea66448ba9143d322664482510496343a644ccf504ba353a643c05500ae016c4e949c5837606cc4e24c7d8aba191263cc63f0c860b3263bc049209131be75284f91d69316603982f517692b5e0c0817b15ad2dfe17a829496eb132c20e4aeb95d6360c71785b51c892bae5758d770b5a3612575c5b10b5e38c256dcadb02fe05ec5754adb95b6060462c4b6d96da2afa5b3cb6715652dc65628b7102fa2dfa5b6cb7b02fa2db25b3cb6702fa2dd2634c02f0261083e106820f11b531964bd85c512fd20962ec8824961f09445874c638072018a03fc03500fd317e2f78b5b1ec5316e1c281aa98a3134c8854be9836e2fa2627c3d1097a1042626c03500c531260b78c4580323112623c02f003217c42f783fe86c70c9c1b14c45805e0ffa5fdcc01068e2fea620cc411aae0d3c6ed4c4186960d246b246758e0a19d261dc3d5149d30e62f785e4986f131c3064c358bf23ca2619c2f9048530be08090ca985712d42734c258066042419e4c2386f60d02610c4d308d5307e1388f9490ab215430885e2983b014459c45459d82151260cc54118cd305e2da85af1be930560e3807101c63bba609c1c702dd2e8e01b80ed02f6033c0ae8ba300c514960e18525025530462619114981f12dc2939114981712f41e8840e981303b40d9815c980f03dc2cf4685806e1a125ffc3b10c892fe60e18f7e97ef0f34210850707d92f6606f84c9091a023400e846a8b7f16fc5ec835297eb183c3184bf38c1e17925f7c55d0aa916f611a85bc8e731ce43894bed869e37725f5cbdb1e312f768658bdba17a41625ecc5290cad2f5e0b3903106fe402a5eac56520492f4e0ac8f2697a310947114bcf8aca3aba5e6cd570a56357a5e5c3210cad2f1e51285b514b91df682b85ba8ed31da43be905b150a081c13882c8978b183c3394bc38bf20c343184a9186fa405a501c5f320311f6e0de87da8113022454847c58ac2280a065c5fb2069014e1be8052807f032c01f47b98be21f12064c0c90f712e7e2fe8b9e977f0dec19e44ab8aba1462254c4ab0c7e12a23f5c4370076018a3cdc7eb08563a2c3cd800f000637025ddc06921452ee6185830501852ede1c38644976b038c7894bb39dae3acc78c4bb18c2a40a222cc4590aa52ebe1779090975b0e941d180c293ff0de44ff4b118fa229f45888aa297570fcc2d24ba7834a2e96776814697471a6c3314ba1899213ba5cfc2170b4d2e761c585f51cb12e6e8448295015a030417a84ef0c692e566978aa30496363a5c9c2cf05a20c1c14a4b919dda05325c3c61316b618ca5c2c273054117761398af921e21772581c46f0f6a2c0a108c2111e292dde1f9851e964b17d45924b2d8bea16a40278b2c967301d459c4b6383b20dc2596c5f5165a275a5b0c2e905212d7e3d7846c96b70ba417785e496ab37ac3394b5385d20a32539c0ab14e52d3e02885a4969b02f477047c380821f0a5a5c20105252d2605680c109de18ca5a3c1d10dcd2cf6139884c967700b480047ed92ca1fb44b54a939b022a4c1288dd096730f540194b3787aa21542354b2d87aa16a2592c01b0062275a095c0eb02552c8e18682d0964313a43194b1f85e60a5257bcaf7113d2c762ec827a8327)) (q (ReplayFast.packedGroup 6 0x16405286930d021c7c13c809d157603a40168ac107ae0a541ae87cd0c962b1a1ebcac1159612cc034803900b21a0438f867f0ebe175c33983d70a822b1c26b8abf0b6a181a1ebc4b3005e006422b8455079e11d41ff8abc84f312cc074802d09b2136c26a8abf158e2b042a087cd07a21a8204ec0a31566016407b8aad00d200e4074802d071e06f413c856f07ae1a4c04e84b309b2136c26a8681157e2b1c560871f0a821f341e8835f0eba115a04fc2591305027613c864704f215bc07b8aad00d200e40de80a315660164017809d0d021c7c1eb8693071e03a40168ac70d822b042a087cd06be2ad43ed85d7013d1b0655686c10d8b11cc41b846c8d8301642eb85e10d822ad204ec647013a2b1a1ebc2790ade03dc55681bd01462acc02c80690072029436284b707ad1b16017827901ee2ab40de80690072028c55980590ade02940138021036202745638ac31ec6361204ec4c3013915be0108027036203146ba80c3099e2b0a13cc0f7155a06f41c780a3156600e40748021004e00b40d88acb04f203146ba80c31586132c26684c9157e2b1c56085b50a8215bc2918ac50d8a1e2c38d8c370cf61d762eb87db15691b166ba8ac3099a2b1c2648ac10a821a4c0ae81e102762aba2b7d0a50eba15ba13ccacb01ee2ab40348039037a028c55980590d7219fc3af802f0d8a2b1c13c85b508362afa13cc039186e175c13c46c581462acc35c802f1f322afc3628ab904aa260a362c0a3156616d402c80f7155a01a401c81bd1df6199477c8ced0822260a35cc4c50982346c55f427981ee2ab40de838f01462acc02c8069007203a4017802d0fb62ad40fd835f0d721b141a3827904fa2ae414b85d91582260c69180a50d260944125815f156e2ac429f8b3b08e60d643da4d23805e12ec2628ac31cc22afa362c069007203a43628f010d2619e40af84c5098214fc55f8e9915811f6e14a9117051d1ae615f86b90df21f6a350c45706ba348a01cc03905a6028e016823c80732acc17182d705ba2aec55b8ab5130600e41b68367014608dc0fbc24b1561028e55982e315760b945658d3f15660b7455a82e51596178456085d705c62aec01c836d155a0d7405180e9005e15043e686a10e3e027e22b83d1013b444455f403995660b5c55b81b1004e0b4c01c82e31576008406182dd156a00b4756830b075500e655982e51596135456084d9157e0f4426d8ac705ba2ad416b8ab705c62aec04f809d05a603a40168619051e0a54154835d06da2ac455681f70f9a1a7432a8039130534261728acb0362133c6844d978bb22ad26a0c2e50a5616d46a0479d897613142608ac3157e2b0403a879c9b2b2adc17c90ad19dd361e02c8ab500d6198438a8d0b19b32aec0e08aab036e33626c2ccfd156d19de33b81c303722aac557813b0aee2b1233bc6770b6a0e6233bc06b05c2131402d8d750ced360e1db8b1d8afa2aba37bc2e116390e662728ab2801b0b8c02e8aab03820d3c1cc86f70df21a4400680a49b03193455d465b8cb60afa1ebcabf096a2b041eb84bb22222b2a6bac0d3130506c60d88abf017e1072208c063000a10420d8c1b1155635d456181c9155e075c6b4c57d158d35962e98ac88f4f107c7d641b19aea2b0c25b8d69156606c43d38aaf01ae36042958ac703b2074c55d8aad20d60b8c1a78d649b0335d456187a7155e12dc06b879b8f36260a3d3cd75158612dc6b48ab3038e07340e58983155a2b1c55d80d30a561e9a6bacd75130535de56083d7222135d66b48ab31aea2b2405f80ab04a23ed455b4d759ad209645594d738c4a13d26b6c0d1130535a605e82428ebb1d743864d6580d23bd26a7c2a9062d352e0ea81309a8b149c7798ac5036a0514557423b89a62b1a006c0071de500260e08057069e002477d8f090d6e003411d4009800e00247c64d4184763b7c87e4d3f8c9a2b1a698c52b1a0534a67e18ab89a47175c14a4d1b882e2b0268cc1b705b21c52687c06b05be3bea685c2551571342616b82dd156e3d6455a4d0784a22aca682c251156d337e2da8cde9a0704c45554d018856260a364c2e10d9133fe55a9063155933f6128898299f717dc3184cf98aa23a62677c25d156133b609e8983085e2b12674ccd903663bb45564cdf8c9a2b2a66dc0cf19b304e45574cd7a0663c5a635c36707163ab262dcc5b14fa10ac7104c5b883e109454c4aa586fa2a92584c5611611314e02884029857031c7954ba9808e0482397c477170a1764397871708a52e660278120970b11dc6154b279e3e139a587c245047e0b3a57fc2e120e528d60b583689427003c207426d84da347c6b0824b14cd09b61368259049a284a136cce504ca2892131c26319ea09b4506426384c2098c51a4aa59d2a07441b749a193422a944c8825313192a9612c826b15fd26865938b0f134129661348a5915492dce0e9854d02e51fa63f4913f14112b7664b825913e126fe132824d13e5097e89a825f137e09445cc425f95ba094c4d640659752097c0328b731752097c0328a1084bf2ea412f8265049a288a5b9c25314192dc62f68b5b0c2618c25b6c1591d852d96215841f15012c1621a8e3295b3123c2a58c50905743344158360908f01bc038906c895b01c403a855f0aae34ec037802b002e39c425688470951201e139807500de01cc038807d162a) (q (ReplayFast.packedGroup 6 0x188c53840a589ca2acc17c8ac90826188c3168309061a2b2c56182e50b6a2afc6ba81b10f3a260c02a839b082e135c5608ac700da360c55d81c5014a1a0437c86fd072e182457f835d0bae2d8455a441385f235921cdc0611492030a17cc98304b20994178cab3047e2ac211dc2db1df5057e11d8ac0824f00240d88130812b260c09380948147038c051412f85f243ba093c0e51592028e31084cf09e902760dc90a0812b2adc1288d95156500263608abf001200e626284c31596191c563400980122b2c0518ab3012a2b1c010802700722abc5d78d84807304bc0048acb0c4e0254563839b024e0274555803901d2277a004c095158e04bc1cd812702be2ab43608abf013a2aac01082f1156e395c56180090f362aba004c12f012a2b1c010815f155a0bc455b8e571586049c04e8aab01462acc1cd80390d822afc2da80091576009c84883b71a02260c26987b50826092c560870f15621d7c1548d970c0d0bc605186b8825f049c0518ab30d822afc04e8aab007204bc1788acb0b6a00243058aba825f030409380a31566025456386c1157e027455580e9012e35d46b68ac3156e1c6c17782e9025e2b2c55a86950b6a196a178c12701462acc04e8aab007203a417d82f515762ad40e0834f1eb5049e0518ab3012a2b1c3608abf0362049c6ba8d6d07362b0c55b80c10e360bbc174857515962ad42da82bf171e11c2093c6c1157e027455580a315660254563815f155a03a4010802705e206d40e08127155e2aec326898308aa2b2c56085b507a215bc7b08ac30f321c3474582551a8a2ae22b7c0ad018239e41d1816510110bc60518ab305e22aec2b7860b85da36122b7c60b0c4e15bc565460b813a2aac0518ab305e22aec3608abf012a2b1c02b80390d021bf466f864d0c162b2a178c09d1556028c559803901d20d3c178860d1596189c77a460d813a2aac01c80e91dea15be3608abf014615bc55942f181462acc3608abf05e201ac55a82f5159615be2da886c85e302743e68aaa8147028c04a8ac705e22ad417c8acb00d600e41758ab71ada0274555805705ee2aec0e086810e3e11c406081b10ae911c60af8aad0d822afc29f85510cf62b0222ac4d319790e6e0108027036203146ba80c3099a2b0a13cc4e5156d02563068cfd156e1b0455f856f159616d413c809d155614ac0af8aad007206c44c1839b00d6025455a800904aa2aec55c83b306da0eaa1cdccfd156e1b0455f856f159616d413c809d155606c41cd84710fc20d3c1a58d29157509e63608abf013a2aac07482e905da2ad455d834f04f22fe21cdc56f159633f455b86c1157e027455580e906ba11541768abb069e0e6c7b68bf888ab260c67e8ab70d822afc2b78acb0b6a027455584711aea1f84561834f08aa2aea2b7ccfd156e027455581c30d822afc295803901d20bbc2b78eeb0c4f057c556802f005a01ac0368ab5158213542f0829502da11ca238c09d155600e40e186c1157e14ac0748eea82bf189c0af8acb08e22acc04e8aab037601a43608abf007203a4010802703620bbc2b7867f0186039456184b716363bd43ae8ac68cff057c565809d155606ec03486c1157e015c01c84b309aa136c267868115822b1c561871107a214ac680840e8c4f1a4c55b415f88e22acc04e8aab0cfe057c55b8d6d0fb6260c1a7878b1575057e33f80c10d822afc2388ab3013a2aac0dd80e903620ba41768ab5157607ec1af834f1a821e9456386b50d36189c0af467f8d822afc2388ab30b6a027455580e90042009c0d8867f018a35d46b687e101862b0c55b834f069613342648abb15722b1c56083b31eba1c2a33fc09d155611c455986c1157e13140dd803900d2015c33f875f23291f6e36087db157d1f863608abf013a2aac0748021004e06c40628d7501862b0c26684c9158e1f8456047db898a0274555806903761f3607480391de91e2e1768d048ebb0d3c6c0471b813a2aac010802703623ebc0728abb1ea20d3c55946c1805e106a13ccedf057d027604e827915960bbc55b82f90d7333f455942798d821ad404e8693156e0bac559805901ee2ab41768abb05d22ad413c806900721ae433c871b157e1e941a38ab919b6260a38dc09d018200bc20c46c181ee2ab404e8693156e0bb455d82e9156a0d7c1758ab303f609e4060803901d200bc780869b04fa057c2eb85d90a7e11cc560469399fa18365598471805a090213cc09d018203dc5568021004e06cc0de8aaf15761efc17b89831a0e2ada04ec279005e027420c8abe813b009c01081b104f2030c062809d1576028c559805901ee2ab4034803901d200bc2388acb0b6a33f42628ab70f7e03944c18aaf158609540d98ab9014a19fc32e8fc50d261d7c560835d02be14fc30685d708e511c604e8649157509e604e8abb01462acc07b80af08e209e467e8ab71306095455c8fc507663a5418946a189a62b02238c09d1576028c5598d75158633f455b898308ab095412c8ab91fde2b2213cc0a3156609e44c1825507af33a455c42798966027455d80a31566016407b8aad00d200e4052867f1df61a04349875f1df21c7c13c8acb07ae13442648abf158616d422a83cd157a11c42eb860688e303a4017802d052a0a3c1ae836702be14fc23885ff091e191222ac79913050f5e07b8aad00d200e425980a31566) (ReplayFast.packedGroup 6 0x31f2097c21d025d12ee07a8170838f03d40e381708967011c046426d80fa09cc131c23515f9095e136825704c511c6136826304aa092450f44138be23bf2208c49f1f090fde1fb841113ee092c651441184ba091c4f943f7993627c41288c9687af00b400c822484cb17cc142837d059d09361eb824d15ba09942be913284cb33cc12c8a1c849b26fc132824d146615f451743d787ae3284699857d1a590f5e1eb83f7049632bc2be8d9287ef28242be8aa687af448c6c4439b8bf20c3431b43998c263eaa1a1c3f701e10c6e1c0834285f701340a642f9870e4102178c4c9091a11ba16bc07509a6423a15fc641078109e632183c28477074c52841fb861a0f020fbcc5b086e2a220d8c38506f205ba0d6c321042a32a4139865902fe0cc20d1c1012262143a0afc55f176d04be2fe85a8824f1ba460f410d8d0e041205dc2072105029600c810d035902862308fc6813f022c05680df09ee0a3a04ac0df011500e617d9092801b0374024808f1e06159c7578f1a8013035411d400797ce05f45664005870a0f12001c003130602ec55982d705ca0b8c16e809f0496095455b8acb15762ad45648ab115720ecc31182a90629000e0018ab7130609445598003156e00344c14003800600e455f8009015a06c4072879d15862b2c25a8d768007000c05d8ab28007001c0938aab00120314057898300aa094412a8ab71572039407083b315862abc0da80a50e2a3bec3308ef90fd6028455e800500063bd411a879901290296035806919fd028600480c5015e02844c14007824e2aac00480c5015e260c02a8abb0382029455b80e5158602ec559834f04b2092c5648007156102ee13c80a59306097412880a5156207fc55940a5801202b44c18251047a2aca003c0070e2a3bd4330800301431fac0318abd085602567338abe800f00240728ac3024e2aac062898300d6001c55a8ef303463a2c55e86670fd5002600486b913060024006c3db19dd002655b8399012a2b0c55b800d00c206c40af8009097612d45658ac105de01d4061400982be260c12a8ab9156e003403082f9159206c40048acb05de0e6c0618be10766219a004cab7014a02ec55a82dd012a2b0c6ba898300aa02840358efb0d6e0afc0af800d00c200240d8812f158201d406182ed08262aea097cab7014a02ec55a82dd012a2b0c6ba898300aa04bc050c15f01762ad40fd898304aa2ae455b800d00c2029417c8ac90362028466c82ed0766030c1cd831300ea2b2c14b8ac10bb21b220afc0bb156a0b744c18255157202545618d75156e003405280550966135c26884d9158e2b04565812f19d2070c555412f8bb201ac78340bb9306095455c824b156202545618ab7001a01840d88f570176135c1df8b1d158d025655b82f9159218b4732800d85f20034564862d012a13d2006c095157e029417c8ac9130606c45618d75085612dc0068ac11e923be4398812f156a01cc7a88ab309ce42040d181f6825f2afc052898315860034560812f02be2acc16e84110cba09541eb8aaa82bf02540d8805f05d643b2097c271001a2b0455f8983158610ac04a81b102be2acc0978f510bd62094565415f814a260c7a487091e020be456481fb05ba197412a839b15722b2c66c86f705da3ce2006cabf158612dc4c18d75012a0be45648055001206c403a8f511566057c00682f1156a095418d839b15720bb45658abb19b2343c35b87a508270d3c68142f185d20c6a006c095036201d47a88ab3157e12dc6ba80a5130601541788acb05de030c011805d1556104455a85e1052a0e840068aba882312dc4c18d7500aa095455c83b3157633641a78d0f0d6e0afa178c4b7130610ac6ba80a500aa0b94125825515622ae41df83b3155e2aec0db82ab156a361c6878ef908210aae1748d4e82bf02540d880751ea22acc55f80a51306095455c815f1d620ecc02e8abb0ff62aaa0afc98305f22b243118acb1586095455c824b156218a405d8ab50cee2b1c0af864505720cd41118ed9187216842588a4e82bf260c1258ab101762ad433b8ac7096e35d40528ad91fe22af205dc2e92275025655f80a505f22b2406082ab0c7e190c178809507363cf45658ac301762c3c55940bb852e12cc4c1824b15620aa455a867703f6104a04ac2f1014a0be42388ab30ade2abc04a8ac301762b2c26d8d688177260c172824b04aa2ac455c82a907662ad466c86770cba057a04ac9830ade2abc06784b3018202ec05a8055001206c404a8f63099234245658ac7158206e40368efb1df234c4852456f93060efc685447185e2190c31f8b0e85e30be405280c115923efc18b8acb130618b4561842b1aea1ed4259805505e22acc11f8ab104c22ae41df83b3155e2aec0db8245156a318c3328d0e85e3260c172825515720efc1d98aaf157606dc32e8ac109a635a2155c2f9157e0304564898305560c5c3da86291f9a2ae4130825505e10aae4c182ab057a2ac4125839885570a5c17c80a50966030456489831d220e6c79e8acb1586191415582b9156a2ac40fc867708271b2456385d90d4102962728ab305f22b24052839b159616d455f8413158618b47324413814a1394559898308260ba418982a903ed104e6ba82f9159202941cd8acb09ca2acc2da8abf082e2b044c18ab50826229c55e4413898210dc1e7872e8737)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x244c4a3865d0bee210c2af8eae967f183c209465d927219745c7891307f6251c30785ed102a14f45cc8b9b126a0ca4456888900fa2cfa5cdc33b012203743194b998c1e2e4e2e88bc2971f210c4a389131642197647f8941127a251432e88eb09f2162c8724b21870a1584826465d926a197449e4aff9ed61554831898294730e248264843927220544214a0f8ba218da421c93f16422bfc4a38913147223fc42184fb128222b444488eb02b20c9c50789451717162c13983650eee1bb2507c00106b20d841c0860f0172103c19e8117184a08044c14843928222b44668843042a283a590caff128e244c2fb85671d5d28e649c8aff128e244c40a8a3911fe24fc4448159164223340808ecb14121cdc1aa86e903f60e3c78b4b87861a17dc30786331d2212242f14b2186b20004866830d0bee07ec8ba83a503e22eb45d88b209707163486a4b1d8c1e17dc55784890c5d283e507869495ff24d447f893f128224e41f384fb128623ac2c4832715aa165a557c5ed0c1e178a39ec73d0eda2c724d7c3f921ee147a3c7c0931aa21e3a43bc0931aa2012433f432992720ca44a0485786fe40fa421ccad127120a62af8f74903307cc427480d8476178a3ffc5ed17e91fbe01d80cf20cd1f1e2128d6e8cb7196c5578bfb180508ce1e683ec816f087464640618b6a381a02fc5f71e9d01761ac8bbf028227fa012c10117b9008e82680a880430c9c119839106a100565c589af04962e0a000c87700021ffc00a83570fdd005640c86fb00020d5401287c7004617d44148819016e00844218539002a215c0b8805d01f63b2c39b87411d7a1aac50e880d07420da202ec00106aa40e440c4025903201740f68afe802b20641c08061004a00548a691710a7a0ff40fb4023800217441aa881900be005401182692252095a37ec3e50b121bf25bec58914fd2db603e82a696cb3dec4d34b6187024142591c5c522a52c762e291769637157428f4b198fd206044d04b0f8bfa3252582c09700c52bfe089814695fb2bf468a4a11849e284257ec5b51a412bbe2fc8bb68ee3097451841ad8ece1dc437486d50dc206b2576c4fd16d92b762b88bee95ab2b544bb85c912852b562e385c5128108e611c8a9d17a238d24f9c4491ca508e611c89f315192b362fd83f50b492b2e77b8352959307fc2d34ac788f21aba14cccfb15c5055e0ab8298958b2b140bf817d16f92b16001817b15dd20be038882e82af055c0c0817b15a9108e2118b048ce3389471d841f1c8d0106020867095872b0c61e84bf18852b0e26184bd18952b061ac83c6957f00f40bf907a957b0adc5cc85a89577128c7fd49e1817e11aa4e2c96d0a66258a4e1c9c513c206d44e14ab9957206ec0da81c118ad2ae655c81b3037a2fc255ccbe917bd2ade1be82851e5d2ad61d08ab386f20dba558c229038d2abe1a58c04955b38ac6d085d91c3d2aae2aa863f0bc929c67068c171ac107560ea81c907862d323e0c1a5035e15845a3412382461f02537c0e509e91ce61428c388a6b188c61c44478a6a3a9c39c844694a314dc27e856d0e95292e1c1838b110d29262e98394946714c40a54a1d82b23b5c2bf8a4a941f42f4765473b83a605ca0c1c6ed0de21cec35487591d96060c2bc8a4a8a8b15141b14a09a2623b2a503cc450e3d0b7e17182df1a6d1c8e85e83308e3f05bc2ac47138e461c4a085c10b023200ca01cc0e300711a06340871e93ef06cc5d149f388522d924ecc38513b121562f68854904b00b441247fb817a1fea3f5c2510fd527c625e919e8d93039436447a7896e1e9a0afc5ff02bd0476159811c93d7031c62649df861a30d24ebc523182126fe0bd8c08930717b45f947cd8bf21f320e3c55d0aa5062e0c581c692b717bc2d24177839e05da473c0df196904a6100812890db08045cd485d8bda2bb241bc5f91725015e2fa89d68017015c00548258032256a3fdc3a314dd1fae17f909e8fc3157c58c47db8bda2e1a3e6c38316451ee62b988e68f4b036c7fd40d981b6036211dc5510475003615d800c8f3b07a41e3407f853601fa3cdc37f07162d4a3ccc04b07aa124c1ff478b875e19123afc5510d751d7617a85e1201d07de0fb8c5b085e109c2108a7a83ef07dc3ae843b08662a1a3aece17088229da0fbc1f71c311cc68c28dee85ef0bdc121472f8bf2325238fc70f015116f62e385bc8e3717242068589046a16ea387c5ff2201089e2fc830d044e2c8a385c1530ab116f620685bc8dfb1bf441f451b9f4e146a01cc4cf00711c261f388170dfb42d439e46f98b8e08d46bf46f787aa46420fbc1f71c6507ee1c181fa8d3f1a7c122836e830704040c146c9899e35ca360c0c30ae218642a9863f0bc51ae665586368d6f013c50746b596760ada350c24305ee0dba34ac32106611a4e2fa85a686bf34dc1af8d528d0317c4880467f8bde16a233dc379192119de19387968ceb01041f6867501011976299881688e33ac400242278446089c2fc8f3684af095c238465b99ca34441a78c008143187c322409f814217ec2d487b904020124159809e82df05bc0ba81d30aa5189e0188a4119a61002306c4b10abe11cc254440f86b2344a04dc7090cc6103c04d80628c171324235460981da1a12303c06d10b917ae0e581f3015a0eaa2b7c3e7140d143e1f185c313d6121227bc3830bf2) (ReplayFast.packedGroup 6 0x13e41938b8285df0bbc30e481f903e24ec2998936903f208c40f482d87ca20b441f444787c2111a680c3e1081a111a67fc98507aa156267ec11b0341143631c850c995f13ec6574cfb8bfa44da552c11b05f1165610e8595070e31546118109025e0fc4019815f154933be808864e99b3163466c4ced8ef216ea674cebb109d334e5bb8b8e954b0a0c1ba8aa50975318e6318b8f19a5337e8698932930b26145f747e18bf60fc43f04cdd8426221266dc6bb0451336620685ba99a313941218c331691329e76d82450bcd021604280c2821f16542fe8bab173e043a0b4c02702d11b3e2fb86ce957f033455f407f818e01fa42bc56110ad209601788248c0f016c3034a3b805228ea61ac0d51a3102961c480a480a717cc02941958abe0652601ccc918052a9e7148e3d084a2a9a5c5cb8b08da02fc8278c348807013c2014c17817e305a18ec327194d0aee15d831c997b053c0798d4a997302f42ba40f382a203cc0a74cb597ce0aa4552416986fa0dbc1b8827f02d2030a2abc2290aad315610d811718452d9e2c690b695af15cc0e347d596ce2b5c3ea8c54995f113c4244cada09e0cf2655c37b1d12403c1b74849864e212258bc6d1162d19ee186867a9897312c16448d982022362651c11b1845328606d82cc8fa71f4c5694c9b8a622f5264acb8b208517fe2ff8f4e950f159453bc385022a07b45d281a88fa7037c16647ab8f561f4c53b8435150d2bd657a8a61086237ba4e3c0df138d2c56227827300fa2c5241ac5fb22e10e7e1908722873b0e041ac839f073a07c441a4c9387820f0c0f48ba293eb02f44fa4c9187164592631c3f119a1318606e84b298bf14f40a74c5b8c2a18ba62cc0bd01560c5a1d6c3ad0c89043e08782f896af2d5c649817d19b92b7e1228adf0bc91f9611e8adf0fc9315e5278228989b29cc76a4c4b938e0b3201ccbc3073600e40fd4c4989d613a40614c43815e02fc0f94c3d803e17042fc8be70c6d30de018801d0449247e1c2891e986b2fbc2698b8a984b13bc74b80e5078d305e58d8c4917dd2e2e2ae89d58e3e03d42ac41af809606ba113c383044d047e00d811e93131904318411f870e086c1a08047106d043e08f810e928318fc318480d83b2030a087c10f00651c8e27c81010e46142a3bdc27113bd11a623485e28def17dc8a046cb864e09cc4c44627988a147a0c5c947122625040c5837907420d8c4a28c17119a23ac56a8c7086c7183c2f68f6b101a0dc20c5c9411226251c0c588ff06c622b437b88890ef619043218381119a189c36589d5128a162c0d68ad50b31275644488ff167e23ac49f8159127a15b427e8b8b071e1512367c3111d891b2e47f8321111222b449a807d0d96251430789430b121e1c36787250cb20a9c13882ff1f3a18cc22489d48ef71bdc4448363115a23fc4a089470316017c49a8c17119a189c3658945186a23aa365c32100fa162c13982a5184a1b2c1b2877b02a605642ef893f0892318261ac8ff0bda31f449f8943127a2b762c4856d09fa3ae237bc363115a23fc4a08913128e062c2b28385179e017c8268935128a1bec466862711d609cc6128565064e0d940a98c35127e2b742ac86f7118d30d62c590c70f0e1dfa612c58b0dda1bbc3b286d10f02166c32c847b0bbd0d8e47f89411226251c0c584f707061cbc49f805f11d624d44a1858906c6307c4a2844f127a2a3e1938a8e983f269c3078f6b1cf624821b1c8ff127e22240ac838f06c61bc43ac893f1e4e24f25c5c9430b120c9c27e8eb9171615ac7b589448e1711243854c1d8ba21ffa60bc18b0df6244a424c2731091262622784fd02b226242a440238e5e15940114c158c1e18ba3a8c7510a91008e1bf802298231d9c3bd8a84965f02b47374b2b81ce2eb2360c6c1144f289c23c84771655289e6f1847d165d1b065988df908f6379232ec61d0c9d189e466821511590a660e88a268317197448989470d820e841bc818b0ba20a640f489a7078a088c5b180ab017a0e841bc8f6b0c9e1a9c1b782290d9202840b5828f0ad2006c313808b09510a661bc83a110ce0a64188830d17462ec4327857109a62acc3538171005a422a14cc3c503e22ec432782990c69062e29e818a93b315c432743d782e212ec1eb8c228d830e8433d830d01522abc7b5823b0d4d19ee5eb83a110ce00144ec81e7176229b432784cd10aa32e202ec05d03150c6618c855283170e844338ab506d20d642078eed0cf627fc5df82a905f6080417481e903e204240c58033051e11a4360482f81ba0242000c001105d042e000810a8d8300043604039800200e235cc0010d710b5e00082d688e30004238439980020e62604c0011de130160008c1c9807000462f4c01800231625dcc00117712eb60008bac976b00045da4bfb800230525fcc00118492ec60008bb083cb00040f24b3980022ce21cec001073920d6000883497eb00048704bf380023d5a5f8c00121212fa600090708f7f00043df4be780023d525efc00120052f460008e7c976f000472b4baf80023d8a5d1c0011d612e660008e7e971f000472f40c38002030a019c0010065210e3078a02902f153c7ce45b98eea16e239ec3e70e7a205a0cbc5c5032d197649c8843128e19745c78b3f0abe17dc489903b11fe250449e89451112233427c858b0642040486a9058971f)) (q (ReplayFast.packedGroup 6 0x2254447888d0dfa224a2f4c5e90bc6186c84347cb90e61f2c40887df107a201c42d4acf92320f9c4914ac18b36420c2c4897c953b2dd43d94a998c1618ba517caaf145e260a54ac647038d1b2e455888711d2246449288fd124e1b2c4984a81968e1b9c0e9864e93c33ab417983ab00622782232c5710aa509962b98b0880a7119430c85e2808f014c0238264936711ac62889b288d317940398469006521762f6860f10ba18cc5a9898289d313a44c18a7ba10e3ab405e8a6f8aea3daa42ec60b10b9290e04a84a6945f17b430787ff0c5e2d4c018860a8be317c47a74a29882e3e840e34a1b8f0a274c25d4a0786ea26e425d49d3817a0a3c4dc49d1928a24d4227893e93730dbc0e88374885b10b450347c7a11a2dd431747b7839231a2338cacf109d16de4848273116d10b648b8c3b182e1eda212c9f9084a3302214c5890b6e415c2cc4423884610b43e38e23084e3872211c671084638842148e188f8f10cc2108e3486971cc41a587c68d8b14f440c432f865e0b2231dc63b12ba0f841f2894e8c770f8c1f28948868f15542ad863f068e18ec3624425884a330a42ec5ed10ba178a4d9c6190c9d26b61f389628fa3363c702824f1bb1143e7a6822c888b16842e8443f940229ba21cc5d304ad055e0ab91968803143c2008445087210fc53d47b396221f443d98af493572c6412f472b8f9e465c2128adb00061cac0be8b6a8f8345bc5e0842517911dc68b589b88e572de42128b7a8c2326ac12389ac8a1f1004287843b08662a72287ca810882388a254c5d30b4d118e03e850e887b1f041e2443594a6374c2158dc88803100421e8435086e2a8a21eca99087a391a05bc79f016d103e2b2856707f50a5614a82cc816f1bec05b439d986618ca1ccc5f50b51055e0ab824b0fa900e601c9174870309146198c3885570aac512434b8696274454a8b5d13a50bd62b184ae844b28ac2108a28826704cc2d785b11bed04ce6ab85ad1ac502de20780b705ea2d84084811706b204cc2f6838103e207a401c8463073200a46648224870302dc17a8b610212045c1ac81330bda0e048ba83c90786118c3088625083a0e747ce8c3f12b634221cec073073a4222231c5e500e6066c6318b5485eb04cc05b840f06b20e042f6846303e207a419e804d05ea0f042e88cc90732179442a8be885eb0d642f68381061a188c2f280730402066c5f982f517f1118e1ac85ed07022d848ba83c90786013431185e500e60804844819b17f20e7417ac4650ce50bae0cd85e4816f02dc20742ab9aae10ac6ad40b780ba0d642e9813307020cf40268109055602dc10c895b187e3f7c33982f505190aae17585d318ca0aaa221c2350fa910067128e21088629f2171c2e322ba286c1288d0c85c735343b88cf0853b16341938a5084d3286c695842b1a4907560ea824b133a0a7452141d599e22c2c14e8d3c826b013c200413386b2344c5b0813306b209a41c0804d021204d40f481f10282205401c81d507820c246558cad131e2e8c17184a90bea434c5c78c63173215a4231855a89531cac56a8a6703150b8e1348359131e0e041e0823f861218945d7864e83ab0d640998135076e3b6c52c4039a19a00e209ac35904d20e048ba853d03a904ce1ac8d1302660e041ac853d102a0f0476d831682670d641c0833d04d20c341ac8381026a04dc09981d4826b04d411f835913660edc0a0881505c623aa09ac269061a0424184900f0c5240ec09a84a913660edc2f38c1293670d6462f41359a9604d2254c2690c5a0c3402689b3145e18a420b903b07023a846628f0309520d6462f81e9174615a426b855a945f09a4186804d136618b429e81f6936716843954347891226ca18bc839062e093c12a8a52862f28c41338d4c85cb0c5c51842e385c60b945f68c2885cb0d2c1a38c3085c741746b342dd85ba0b941718d9e8f8f1f1c5174aad876e32f2134c26913011cae395840094cf38945518b11086e2dd4723457b9b76094418bcd71084a35ea175c35919c5075665e81d5078d0aae29e881515460d647028d0b0a7a205455183591c0a07c478182ab062e0bac2bd42ab902a14f45ac8aa3052e086c15e82ab1faa10041fd849907a611d41168c2a948b2914556842514cd15ee12a8d8e855720545ac8aa31a0a3894331866d1fc21abc723847509d909a62bd83551a2614f4155857b0ba62b0468783db04d1343e0f8853d016e0c5c0608a6f083a341e116894695830d546838cbd1581341e1aa80b707020752155c5d30af60d546328d0703d207c440a853d15460aac685c2671bb10aae6328381076e0aac2f38cad15a2243a684c2390315341e2bd835519c70e046714d05902a14f47128b59154632c44f58e470fa2132c5374ce38a7a32f41e141d5829e07544274c3f980a0f5410c84009837099c130825519c528be5178a29083e28aa3e3c7c7086e10ac6b547c78f8e35e2554c037006a000a3d5cd351836352211cc7ab04712a5621b8425187d291654a8a450bb22aa257ac7d11f81299e71f8e2f0bb2369249bcaf514cd1cc639889371f3e2982681c5fb1e9d2e0e2958df694cf299c701842b1be9296e3b98736913b0f9444e90e69277138c4aa457b86b214f440a805d128e25fc47d896d12c6243c2c684f9081a0c9c6f8874b16ea15ec7004937a2e6107c52d4823a0b2) (ReplayFast.packedGroup 6 0x29407d8a07023609142b4864507ae3a240a1813f067e2d343da8fbd0c5215d4126433f82c215a482690d305c601944cd881f0b82248c2b78918814b24cc0058c2307b6278c1eb863f067e2c0c4438919125e23a445580a500fa08d4583433f801624cc61189e307b60dec307833f06c60db44438919125e23a44558925124e01f411a856d0faa2c346218e7887af0dec869904d05d63a84100838993a60f5a1acc5f506831924319433f98720baa18dc5d300c90bae1bd837513720f5a104c887125e110c47440a5923224c4227892680170294175815f014a0bac005811304120d6418d88351fc5082600580a50dee24ca052c00b0f3e0bac2b080a515de24ca052c0a504120bac00583890ac2337a052c2eb00160e2408980a5108e15841a08021067d0d066698ae8867f0e2453a40a58ac2059405243358c36186406142eb80161e7c17542bb80920aea175c933066a002c39782eb0dee044c1c48341040e24944978927123224ac49185c50a66253219ac00b12661bdc19a82eb125e249c47e88e9123224ac49889250b12113c5474335801624cc37b89b285d7002c08982f9001624cc1c490d30aca1bdc4d9892f124e23f44748919124622ac498858d195d0a8e2f68c8284db08d42e2877d09e1065e2018c530681047e1b2900504e2014e2248fde801702dc474800b05460cd44998387023e057c0cb805305d623f20cbc00b05460cd41c3904101f609b208fc11f07ce242c482890d1212240c48084f90a66065a08fc387043a2c9441b8241102a14f4171811f06490cd637d800b067e2bbc2ae8aa5066a24aa19fc6fb12650cf62c587690b710a8e00582a3067e0cf459f83df016e23f447483e7864e24ac491842d13c20f9c40385890b8a233c2cb442d92462b3c49783270b12233c86c43df8c1e08743398b2d05f10cf615189c5121e002c19f82a3067a23ec0af832712c625ec4bf896d0dfa2df219fc2a300160e1c19f833d00a6243c0b0889911f625b44ba856d1d7216244bf405380a624ac07d9050867f0a8c0058aef0c1e15a458e85d1043a19cc247867e867b087452442a3801617cc1c38c7d00162a9415186fb066b23f447482eb910e249c4978add12490a8e37d892a824b04c42b9855a801702dc005405390e6204200dc8b300fa252a005c01b0412006c029800b01f624cc092826d91d224bc49288fd1246208c4984125967e1f6a029c01b001603ec40a892712463b2c39b87411d7a1aac4438a1d11f9006e08d800b80160cf481c801b0c822c2449940218f5a2c6a00dc00b067a190c320833f2072087c00d802100a609b429e8815029a42ec7f582a30aaa0bac0928ae7110d049635c86c70b420492175c49102a10a8e40a853d1696221c49388ab11fa24c40ac8c74853b23a411a892e84db002c81c833f067a190400d802100a6190c365888713c614f440a814d1fd609b457387b713d1014e307805308261f6a010c01b00160cfc10c833d0c86190481c8cfd16ee00844f486cb1a762c6c0e3826d0b421ae40a340219306147c14685a116e1006e00590391265002e1ac829d153a008400585f70036082649188ab125623a4497892511fa0c9c2c483df09e1006e1ac8a290316174464e86f88017008454e829d06b20d54104801b0016221a00dc359053a2a740108aaf05460fa400d83410c862bfc11d85ed0c1e2e6c588401b8c1e17b419a82eb209a006c2a7854b1ed63ab455543e9848a260a151c60f0bda17ac59790a71ed61b1c31942098aba10b457f85d10bda183c2b887ff0c5e03942774021953a0a741ac85f5004233f42af8b3f0c8a14f440a833504120a8c2248923115623a4497892511fa24c42c684f910910a8e2af814904db3fac2ac4209965e429c12182e280430d64443829d153a09b43ed835906aa002e49188ab11d224bc49288fd123224c41398327046a163427c853300fa212431e90d9089a112c36a865f0de60fa415282a300420d4c1b282090606002a35cc6c70d711f6e3078c390ce62c2c23387da84db17d41ac855d20862c6c5bb8c7d028a354419a8b1913d2221c2ae871f005a0a4c12088ab11d224bc47e891904da24c258cc60f15fe19cc11d83811623055c44347db815a13bc3ed4b0ba10e2c9414649e18a66252a14ec359153a0a744f085f71613062c2e88c9d0f8e1be6474892f124a103437c4af58ba229be30787ff0c5e1ed45a680e51fa629ba4f0c6cb136717b430789830bc627847b584d3184215d401880bd05190a7654e83591366249c474892f124a23f4489829d126126ce2fa83590c1e014c33f8c390ce60f5473189b30fb618cc67e90a7051a2d3429e802d15b704c40a44a9d86b224ca4d5c145135529ee4468533111d26ce4f089b2946b2cac1e248738e6e242475e887290bb25f447c8443112d13a611a815918d9014e3078219187213a40298a7a89d3217427489830fb6421a4d6c3a9146926564ca90588cbb0dec1b484bb017e2d8c32e4873912625bc5e9896690b7006c045483d93aa11b452780bf209e1552214c40d085118ee4ac895f081a24e2194c63b065120464b3905912b9172e0c5863b0b951bf64d689548b9731942e58b410dfa322c0be8ccf02822a74200476f92562b3c560876f12461cfc75289248b6f16dc4bc442d8aba10b458d480792d21f7e299895e8dfb))) (q (q (ReplayFast.packedGroup 6 0x164c0c544678e16402222fc2070ef511361d0901688970e0c41441ad835a3382221c42f031510b62e8803882470c7c865812306a50d662c9835884db162413644238aba33fa207c55d1309100e1ab8cdc87d701543f743e7993620520c1c10103050f7e0f883c687af17cc74843898c3a135426d8a7886f717441b4caaf0ffe183c2f6830d06120c443178c09074a3dac5db85730d4e28ba1b1c0211241064618f858d03210d661f1818a867f0e143fe41af88ce08a2088c111035d0ce62ae8338867b042c58d433982da33fa077c4f91795011e077804714290c6e64a904309560f545c543158aca247a189c385226d0c3e3fd829085f30e2c0d282ad07890bae1c58cfa857708d457942b38c1e30e2145c37907420d8a141c58d094109361c19164846f07a40f880a4843f190c168421b83a6030a0eac60f03a9086629e820982a205340e4813083cb1ed431941d58ce617bc0cb86330f6a442a0cbc6211cc619ca0afc9fb07660dba09acb530a69046e4a4807d1161045e12c8d4c82271ecc31081f68213157c7d440b98c4602e2073c3fb0ba2108c0c540a599920cd202ec9c718f1008626784cd0c9d002e005805d0041011e07789a91455008600580a517ae0294010815f02262b540108933008e045c00580a5135a039c18786c481cf011c00581130212045c6538312808f044c49583eb0016008449985f902120ce410d80a5135a0dec09a804706ea3bb407382cd08be0522073c0d90291011e0898047022e039c4958021126617e457781090672002c6538207014a26b413882b305520db408d885d045e18042e88940823707cc07189e7023504d608b853c81cf00844998aef022e002c0848207008e044c05285e701ce09c43008ad502370cf43b7411780163b3401080a50aba2bbc0058109194e044c19c851f0316175445386f88043002c1bd8021014a157c7d489328043002c089810900420dec61b81970ba22b54126402180160294089810900423b32084c00b06f6042412286a08213044c08483eb12550426089800b1846328c74481430235039e1b4854d0c9d02e631080e71761011e08980a500160dec05c85f31052011c10d8116808f011c61140b9814a002c1bd8829021202e2010c339004102e600580a5022602e44f18ca706f6045c0268933209a0d8c1d38c1d1d7604d440b8374826b0db4104411780160dec64f81d4817302e4084c5ed126502e60058c23022e0424052837b03aa0a2c05c8315026907561b786490bc904d6122831a82270294005837b022604be2af81a68227044c2fa89328227002c052811306f608740978ea11dda26b449990d318fa153429e813506de0e9c32481d503ca33a431941e5989a053a0eac00b074e087419c833f06b231340a441359d3e33ba097c00b014a0dec414800b06f60294089812f043e08642f78c7d043a024c499860f06c602e4339836d021211245df80f9027a04e440a8ae71112222c447888d09f22952097c36f0c9230e2089c00b014a26b41bd87a31d12308c65181430212045c08985950bfa04bc646832f048a0a0c59c88a7046e20541718be70c4618b42b884dc8227002c6118e89022e0424052814319460dec49990d30bea1a4c2af881501262c94596869f01720b8c4fd8623115607544d189308173183c23440a5814a044c499872f15de002c49680b915aa103c40a853d0ba20ca471241138172002c0528933015217b457a40b980160dec0528a75043a24cc49685f50152183c1b18c39074e0db408980a906f629d43d180b905763aec0d240b990aa18cc0f28c7703490296175800b014a24cc1bd82f9140e02e4122813506720aa456a837b00be0c4e2e888150a7a1f4209ac37b00be0914744814315aa046e2e88815172902e6052800b06f624cc02f82eb140e0be405c85f7048a046c018828704023a240a183890f6a0c4c07280dd026a18321c4c81505c502e600587a30c1e0a2c05c8109022e00ca17cc0a500161654005893306f602942fb864500be0bac503824505f2286c40a853d04020e6474484a3027e0b8c5a687b5097615d44438925124e15b45ab42f980161e8c499837b014a17dc322805f05d6281c30782890ce602e4244848f0a7a18cc33f8ebb067203cc5c742eb85f22b5400582eb014a0dec499805f1086058417c8931124624ac4d2818a867b207c117899a85d70294005893305f217dc61182eb04022bd408d42f980160dec05289330bee191402f8c230f46165410c82f90f0a274c4c3853d067a0dbc1d38c4906b20cfe75d8148867b3a7c80780c1064b185c53642f980be17dc307836314de41bc33983a706da16842448417092a205429e86331d7607dc5738888849b062c40a853d14cd08be6088ce082370dec1c48784814b0294117811b049a15a4577424d845e0294005837b140e0a1462a827f048a08dc2e682f902360dec503865d06da09342e542f9864a0474032424d82360fea11bc5fd043a12a2117c00b014a0dec3d18bbf18460be41ed893315de17e44218569067e08bc28e818b15aa1f1c11c824d14ca08dc65a82a90d9213345228aa712e615b44b542378bf218c44d586011126220444a833d112d08be61182f910860dec3d18c45045e32d444d8236845f17e431886370c9229cc117433f85f21742126c9c704710296005837b1266) (ReplayFast.packedGroup 6 0x25fc0c289770bea0cac28681190b52081c1528f3105662ad42cd897c88cf22e444a807d08ea000c58d887701220cec4b8897d1d2627b2198c0fb02f62c6c4b88f2712d106260c480fb163625c44b4856d0a6e161a153c4e31285061619588b90346225403e897f136a0cc426f84670dba1b7c36886a913b60a9c2c282ff030a0a8c0a9897d0d4e166e139890a86630cac4da83310b35119e23388b88b3722e40d1889500fa11d44bf84850b3a1c942e0876506d22b02286c50d0a93002c46f450d92be068c44a88b911ee0c7c4b488070c6d0cc61f18942840711d44af85b904060cc44e686df0b361cfc2864467915223da0d1c4671172002c46f81a311ee22a436f873f0cb9119e1c2856508ce41344bf44678346254400588df0aca25f4054890b11ee0c7c4bf8ccb12ee162c04f8969153625c20d1c567070a3ea44bf409f917209cc46f831f0b1626d43c386ed0efe119c18e4053912a014c1ec83f512be1f7c0d14053912a19fc04f820712e23c540ac84fd0dae213475e827100a615223edc48709d91f467058b8318590fee2d083fa8a1f143c20047c58cca27aa3e0c881020223ba3dbc35711a91eb62a88c208c571334406454389fa150a309c06b1f71165e0be8b3488e3165c44f41ef88e207bc0614583815e1b3c235420f869e083c109889e884b3164430434f841e22da0d3c385034d0cf64cc8f1885f70c7c11a8acb11510b0e16181fa85d3083441042e388560aa2134c269143211042138a14848f262c4c8824713190b0e1ad81f1134d0ae6475835711990aa6554806284a74224318408981120aa4546825314550aa61358b448113373452682591a8d001e2fa80071ed6183c269808912b618bc318910b0ae6300a044c00705660b0c10085a100163dac269807501120a8c154835b0ee23a5c14589a7210d0aa6151800b056609143078f6b0552309451642a994e615d4589833d0a7a0ae2044c20100160aa48448b3b1db208840448c21100a167c2b9853d0d4e04c41ad82fa8587001c00582b3048a3dac269841700ea17d42d4910b15b215442b982e317ce2e8c5f982e91e5a0d6c07086710a7a14545d382c285c7002c12282a30ee23a5c27780df04c20d6c122833f134e43a41468a4105861454171858307ed0b0e0ab888110fa21fc4478889112a0834206823519d5001e03a85f51026184c01783d50b5218ac2698a6b00162d7c2a8854b0ae6434c1618e9117ce001a15cc8151071001e00583db026228b41ad82b91496191c3198e971652244c6738425069e001a315c5f50b521694005862b042e193c114862109aa2dfc311846f05d617d43cd8a2d06b6105c39889128f37269c1c186ca8c27184c236462b9db22d7c309ca4f09aa193a305c05b00da12f477d426184c221a22fdc0a9052106964b8823511e5059e3098aae811308042fd85ed0112059c7568c6b0f5a434c005860f0742178c2b08ed90c1611ac3da82a282cf17ec30780890bf60694100862b0ac21edc869864f0f360a8c0b38ae28f6f18ac04485fb0bda08040cd804d0092215c1469089169118ae2fd80890c561eb62e881a48d8b1ed442a462b8ce6002c362864e811317ec2b387ad0ace17ec0d282010b42434c496860f01121e6c3158855051a32e432741a5834a17ea3d9d1111cc218ba2fdc0a9169506960d28567040217ec3d6ca39044517ee869879b0ffd069610081a50152008c2fd895b0016088a309c5ed0bc22a622fdcea3180a2aba0d2c201051a42245a586130bda18c20b3c0ad210e403c27581a502ce0db43c28f6a834b02b4843837f201e037c07184eb0c4206ac0d28561009a066c339800b1db2182a226c37d0899129e59f88fa811312a423080890bf50e1e00588be85730df44728383070e0d6c5168a4b0716190c32082b9082e2dd420e88a70d3e106c25380af017e23cc00e88ed02e605640468a2719010ae647888f711d610342e38383070e0d6c516838b0c8237d42e985d105721ecc68a87ad1aae0b1c473839c8f6723c447b840d07060e1c516835b057219042d442b985720f6c6d88d5704a229723d6c24b14b91e8e2e285890b75056e37f815a8f3f01ac86f44c38d1a1c1c29584c314260cda1cec4e507391e167498ae28efb094c52942c7848a1394163477b93a605c43c24771815a3eda37ed1970dfa10ac3e7476f9aae130c6af41e596ea107484681e48ed30e2c0d3470b89c6340237ecac518ba2b145708b6e8df32f7c16846f787060edc36546d58bfa085c2d446cb9942312a2a1c56d0a851b163d78c208d4717d47ea469f9f42105c2a9465f91a224044a888af12a60c845b3465d928625a44af868912a118de10687228bf717ec33f84610bd10e7e45888b310fa0e7c451461b914e169230cc1ff15bd069e2b381a68c1b18a42e645e7922a235a2e5c897020225822dcc95f020222522cbc8b1020221f2130c26118362844506426184b609241308a228b2b056446b45938be6164c34a820705a20b2403b827103121a8c7ca45938dae1b7c37486a91f2a062413880771e5d10a63e08770842b08542e18428835b08540d6432989da0fec29e83288adf3f741b7409580920252194c329102a388429ac93b128d13662b18a4305e911662b884588977135c26c864e895311843e244a38062267a250c855175912462e88ad288d3)) (q (ReplayFast.packedGroup 6 0x3e246ab85151aba145c0278a730ee213b42778ae31812133c6af8d590a46080c7c286d31602068c51242039ac204cc021417782ee080c6ab8e691b21080e0bb8d9102ee35741fa84431449068e2178185996e27aa0bbc4750a2a35545128505028232940c180cf0076018c331870104660fb46ab83cb1cc1047651280d302ee2ffc7ea8d530fea34dc52c82610b4204720bbc04b007e0b14252906104c102060668b27010104de09d8c0c81bb11f433a40af93ee319a041c46907dd00fe06e8b01026e355c51280af007e356c25b8083018a27ac094d1690cd102be05380af025202b406e8185194a2fc46a18a25160200fc6ad847508f211f40bb8d58830b00fc2c28d5a81bb04a409b81851aaa037452c80dd0106062c0c4c5a104c106165128d570106031401d80630cc219a43328735007e356c06d8ca501ba350c25b805b010603145c28d590476319c03481b3186a00246a9864d1ac504de7d08129815e04a420e8d56825302ac05680af007e356c6af857d194a2f7c5808a2501c2350c0948d59026e11d423e81779aaa0f543f587f904c104de0948d59015602b4057803f1ab615f46528bdf160228940708d43097204dc14b829f0536339469b875d201e358c2eb82db0f523d7c3994137815602b4057803f1ab615f46528bdf1602289425c8083018a2c9c3574129807e356c2be8ca501c2350c05580ad015e2f7c5808a250972020c1e8847902522b1c337866b1df21bfc605856d08a104a601f8d5b08f2020c06280ad052e0a7c14d8ce51a6e403c2eb84530dfe1cb207bc4171ab1020e04180af01ee399c6aa40f7807e356c064c4371449020e155803f818a039406f80e31a862c046528a2500ce00d402a80f71ac600fc12e806319ca04dc0c487eb062e18840418d5719ce0324094866d1a6e1f6c16a8d59097a19e2041c0f7211a358a01fc0f71ac6038c65280df160203946a180c50cc619b40c2813702ee2e345128035211a355c6738431009e358431084ed08ea00fc0418ce5052e0a6c2d0819b1a6d062621d842f1aaa3d346ab418581ee358c51280e51a861fac310894682ef199c3598996826f06e40db8d5f0c9a354a093c137181903de51280df160200d40628127030a339c03181851aae13140bb8d5f01ca350c16d8a2500aa037c580806701c63294062866101ee1c540d98c66830b05dc7d08d5e82ef038c65281b901be2c0451284c701ca350c09380550fce19940bb818396ea339a0bbc9eb144903de331866d0cc2049c6aa80e51a860b6c512805501be2c0401a806701c632940628183186a1c546a981b5181a03dc0c2847b1ab21544603817702f201fc1b68d36830b020c040829b02f2425c69b4183898235642a88e92824f03946a182db144a015406f8b01006a019c0718ca5018a39a46ab84c5024e35742178cbb0cc21c540da8c0d01c602ac1a641279cd2355c26280e51a860b6c512805501be2c0403380e3194a03140c186790cda0984064c051006a1fac2d08127186e0a5c04180c908ea2e3428a83fa8307038c65281b3036a319c7768c0c824f0ffc35b84750f262e3208cd0cf1e29029625480a880a7029430e4043925e010c48583a100a625fc4d385f9061a07a40f881190c6621bc5d8897e8233014c4bf89a703da0e0c0f481fb027e04641868043121621bc09380211d2d049e2fc8c49082209fc166411980a625fc2fc830d0016237c021890b07060e6c5e18c9d1802097c36589c10b71027e0b480c302e209fc1b9404392fe010c029809f112a17f41c1800b11be04644af85ff18fa25c40ac81270de21d645e98968824f0c3480981851e2d046647b80430016237c1ab889502022fac4b440438a92014c0f68043071e269c4bf404380a6027c2fe8bcf12be0bac4b881a712a225fc4a183e114ae14e44be80430566049c39b409f92fe15240c4897100a6027c397895f09f625dc47b84030dbe1cfc48e8942813f225404f895f031225c40ac811900a6002c46f81831e2e0e3c60f897e8313014c08c85f30706062463e895e831315244bb8053023225fc22589510a0a23dc1938b210426080a08cc97f0a9225dc4be809f12be04643bf88f7064e25dc029894307ca174401c8bc306aa1804196845f150904662a486db080623da04fc97f12ee027c2a4805309ee25c42fc830d11ee0c9c5e7889502b2046478b8365030b0e3c138879a823323dc37686db0805027e02983830bfd014e45c81a3112a14344bf811912a22704485800b11be014c4bb809f12fa2b540d6409f8a1a25fc08c89511382242c0d1889511ee002c029897711be027c4b88159136a250c19385f70c1e25a42f285370ada13f41388a971d860d244264053823225444bf805300ee17dc286856307ea12c427582f5099221bc0d08871175a2b340a181410c5a0f1a029c00b11be14344bf811912a2270448581a3117223dc0c28977019625a410383571152014c36e8b1712f9061600588df0a1a25fc08c89511382242c2fb88b90346225447b809f12e205640c2897d0c1e25a42f28f2704e21d5c3688658830b09cc18e90230cb1027e2b1809f167e25f208cc549117223dc45481a3112a22e403e818512ee250c153850d0dba1b5c36f87271d7a1aa43b1848110f611241ec81890afe0cc423388b90346225415386dd0e4e21ec1ec86d100fa) (ReplayFast.packedGroup 6 0x289413f8d5b096e01fc6aa83cd00b6025c09b856b0022329406b803b171a01142248cb11fe2198438386990f4e08ec633806901da06cc0bd87a102ba3ddc3288e5109fa0c842c88eb6826f0044652827f1ab603362be8d5e812f01fc6aa841f0101004604b8b01002213242468e968023356c0408011019a04da06ac4752131033625b8011019a01fc6aa8a2519621984346866501a6015401f83371abe08ec16b8c6705a601a40dd8efa819b00ec5c680eb026d025e03f8097082e339a04bc03b00fe2e3404b8c6702fe28946aa804501ee11d40de409780ce004401d8b8d0276303407584551abe070c04b8bfb05a6105c6ab876f0a5607147754097802204ec60684551abe00ec5c680eb00fe35546ad8081083e12dc047c3370a561a5c3888fac80ff004401d8b8d00fe2c0420b8d57037e356c00780cd030205fc6528c67144a0aac154866102763034261834c80ff012c01f8493011a42bc1ea83fd161e1e62008c0111abe01fc5808d5d089200fc5128177054e03440678d5b1a863294264848d05ea355c217808f033e06747de84f2811f148c01d8b8d11ce3554283820313ad004601d8b8d00fe2c046ae801108ea12342498d5b1aaa289465886630e022fdc040401189a600ec5c6801118ce03b403f8b011aba00fc13e8d5501aa02440478179003a28947b2860908d61a0c04b853f1f2d035601d8b8d04fa355402284d30022319c076806900fe2c046ae803f052e035400e804908d6293c5128ce50a7e175c02a843b13ee329416b82d3050234dc0fc827b0d86199432a8cb1079a356c17a8d5681ab09f46aa84d300762e340088c6701da01fc5808d5d007e02340bc8f650d061a6406a8ca5033e064c237853f02ba025c3428a2481ab00ec5c68d5d0022319c0768f650d0e16046ad80d503ae0a6a13ec07f160200fc8578ad918763fec0c9c38b03d5004603f8b0100ea00fc1788d5f09a615440e980c3002205e42cf8173003200bc045875f15222f443944011853e356c6ae807f16020bc46af84d30aa244346aa843300762e34283804503a600fc03a80c3032630340758f650d061a2c35f87070e0a303c6ab8e6b19f211d41f6801104fa1cec0c68581194909f62eb82d306ba0a2413e8d3683270bc46af807f1602064c60342f1853e356c22482a7944a034c0bb429f80fe2c04224803f0992123414f8d5f054e153c1788179011a0cec5128177003a0344067846d1a8632942f98fd510110bc6153803b208601fc5808d5d171a0bc44738d550a0e2232178c03f00fe2c0414f8d5f089206346528a25019e05da153c03f00fe2c0414f8d5f1aba2f640c6857919490a7e24680750aa2074c3d682f1005e0074373808f066a280a03fc3311abe01fc11d8c6680ff01fc1538ca481ab1ac406a407f9aba01d401d8b8d144a031c20b8d57085e27ac18b8c6702fe182403f800f053e355218bc449062e0d3622a8d5e8663112418bca25018e05da17ac03f091a134427742e3819e28920e2c0c7144905de6ae8d5902ee15dc6ad40af80762e340e481cf015e32920bbcd5d144a00fc26484ef099200ec5c68037007e11d42468489090e122c5808d550876018c07b866102f206040bf86f50d1a329463385250002202460682d317fe3fac6a9835d038a0e5a093ccb700c5043621880dd9cd2355a040c4171aad003e6ad80cd00762e3401e82f51aba02046aa84330a0e1f0c06e866f001e0432040c2f51aba356c01d8b8d007a049c6ac8479096a05dc0404127882e0bd46ae8d5b019a00ec5c6803d00ee355c21384b7010211d423c8d5900ea0f542c08ca5024e1eb46288c670a7e289403f82e2824f356c0938d5c85eb356c01d8b8d007a28943d88d5505ea27ac07b866108ea11e434c8d5900ea105c6ab83171abe08ec6288c670a7e26fc03f8ca4862f15f4261813719490bd66ad8a250f62355445382aa837f121c13f407f80762e340bf80ed0cc2198c34c866d00fe05720dec03b171a319c0bf8a251aaa1ec46ad84c91d2d01fe01d8b8d02fe00fc0df81bd1abe354c2698bf50f7e01fa176c03f1f122b8c5e642a780762e340bd8d5d054e2892162c7931601035601f8c09099200ec5c6869d1eee03546a18bf305da0d7a06ac1b301a90a9e01d8b8d0b02356c06785790c12357c6aa8f9b1cc6355c29f842f13ed0a7e29f8e628537077401d8a3281ab03540f1407f9a6e01fc6a1423383761a3434c87151dd241e4169839106ba0eac6a941899ac60b6c6a140f793d6031c7e44009807e002416c8d6317a2354a064cae308ea020a01dc0c9007620546ae40c9807614f2027c5d30ba218b40c4403b81ee355c06483d3009e356c01d8d5d0aee3e646af40c9809e356c01d8d5d01ee355c25580c882ef110451241278aee357a07bc03b1aba013c6ad8427127a148c2938d5f181a075c7d340c98b0215dc6528d5f09ae39e201dc03b08ea049a01dc04f1ab614546aa80c90a0a289401d8cb10cc61c0411983ed1aae0f3c07b41278a2a35540278d5b0a0a05dc6ab8417144a356421b803b196211dc1e7812682ef14546aa804f1ab6141401f841f079a04542598a25160200ec658847d024f4544331404f807e05dc0278d551f122b8c6ab8d5f0536339c49e852b024d0a6e6af8d571aba1084291893c84ff00fc5d042038e9a14ea027c177007e)))) (q (q (q (ReplayFast.packedGroup 6 0x29a2022cc9d19e900fe186838322ca269c19f81f103d22ec4327892116e6133474b84891ffa39ea01dcd891c9216d471a40379b1616c471b400f94621df45514009801210740078d55144a00240088d590996135c6ad8d5f086e32c449e86610ada056a007c8a700130024652800f1aae289401b842f0276357201bc03b171a00dc022804b02f200fc0088d591aae0f4402d8009194a01b40c28c0b01362c043888edd031a19a46338a4701da034432981031a86082c7858ce500920b2a022c2ab1ab6014c0088d59007e355c60587110cd20112025c03f1aae00446ac803b171a012c6ad8a25055600dc0698126809700fc0048ca5001e00446ac8d5700762e34512813b1aba068c2178b011816239c3868d550e9e141c29d403f801232940078d570076012c02a8d5d0a46357c0318d5b1cf6410c53d8009194a0724008803b171a00fc0988eed0032319c7fe817f011a2c02031cd5700aa35740078009194a012c512842f00762e3401b81c90a4200446ac83d100b601b403f80d31aaa018c29986610cc61c1c3368edd189e04c477680e918ce19440838abf0b220c8c58086570f2e1e9436b86e502463e4447740558012329409d800e80970024652800f02760f9c6ae400f981a355c0088d5900762e3451280370096003c02a8c0a801f012c040803b171a289401b800f181a03ac0088d591aae0f4425e805b0012329403682ab086235840518d6300ea357c0e183371f161a3c34b81f50e2e1c4422984150bae31ec3028eeb01a2031c6a18b01055a27ea03ac03b171a03ac0048ca500223564036803f15c639c424e849909363e1403a8b01018e3bac5dd81c118ce354c0c78bff1011012e0408a25001e30340088d591aae12f40048ca50a56357c02582ab081a10c47388e7b1ac214fc051807513e2358c5de871c809700ec5c68037002235646ab84bd0096356c069812900c5012e6ab8009194a00446ac8e7b009614fc24e89f116021f1438c408180762e345128037001e303407580111ab2355c1e884bd001232946aa8ce7011e357c03f8d5b1cf614fc4f887190e06020a03fc0111ab232c406986690e6a2e12025c03f15c5003e01d8b8d181a03ac0088d591aae12f401f8475001e356c0258d5519ce023c5718d5e80ab1c343888e8b0cd22c14095404b981a003c6ad84751aae012c5808a25018e00ec5c680eb0022356425e806d007e13b457182ed1abe06140e184311dd601d46b0404b981a003c6ad847500123294473819f033a13b47c28d6121a62b52007c475002235640048ca5007e11e423b8b011aaa012c3d290af01b205e40cf8c67001e014e0698a24801f06ec01d8b8d01d6355c0048ca500223564007868f0d221a6c305815d05a615046af81cd17be136c6b182db05c2350c1568d36801f137c01d8b8d01d600446ac8d57097a016c0048ca500da0cdc6af81cd144a0aac01b8063023a08cc33040098012003c2be8d5a808b00ec5c68a471449003e029803b171a003c6aa80450022356400484bf037201b41718a2500aa3bec332818300c5014e512800f0306003c169803b1aaa00240ee803f00a6355c2658e610056030c040814680a700ec5c680450132018c33082d30022356425f803f080e3fc42618c0d00fe350c040808b099e1894029818a811704cc6b08075128d02060088d59039e3064057407f807e0b6416a82db1aa634dc6b180731ef101d631686210311003e0078a25021a013c6b0400f801e319c0388075039e28940088d59001212fc01d8b8d007e015401b80cf00c6198438386ff013a0b4c06184cf0996358c6ab83d11816313c2b6860508ad01d6004803b171a30345128037019e018c33084c301b9003e00480111ab200ec5c6854113ee2892004cd5f1f42002415580091abe3e846738d5f099a00fc27784f508ea00240088d591f42355c1e884bd00762e3424c849d16021e4c33586ff08a6004451284311ac218b43108f8504c231ec02885a10562066a004cd5f00762e3401f8075144a00dc06780630cc619b400484cd09de11d424e82c4801300ec5c68d5f144a00dc06780630cd21cd433086990d1a199403a80111ab23e846ab84bd00b601b46ad800f1602012c03f8c0d01d606d477987150012074c0ec8c671aa60e447bb407f9abe01d40078b010096356c7d08d5700762e345128037019e018c33086690e6a19940eb800903663bb4633400980de00446ac84bd00b601b401f871505a600240618d4309b6358c3098d3701aa139a007c03b171a0604007407585c600446ac8fa11aae0f446aa80750cc600ec5c6804500c6289203ac70100762e3402280111ab200fc03a80c91ab501d638084770105004620b807516020044652803b171a0604007807f1aaa011413f8475144a339c07b4075810200446528097091a356c23a807f1aaa022c63380690366035c0b480cd026e01d401f82d3018607646a982e705be0b646b18d430bc20ab442d828e82d300ec0088ca50116319c0d98069019a04dc04b848d1ab6125423a807f1aaa01d401f878303520dfc06b82d3018607646a982e705be358c2f0867c81af107c25b805b01ae3df2045c097092e12540cc8137007e01d406681d3018615442cf873b0032022c1d38168819b025c2468d5b002203346524137812e12346ad8011194a134c06640978102) (ReplayFast.packedGroup 6 0x4043fb401f81aa002c516853d102a03640388073003e219c568880a81b303540058a2d0a7a004c0f481f101b2072401085710c9e2ec4287894683932e8c4358199128d036600580d500260d5451681ed0a7a0f041c1814f057e205406c414f86aa2cec35a820881b3169c56a820f1a5d03560098355001628b407881e903e2157469d814f01aa0cd45d8864718660bbc18c85550aa60afc7f280d91d2207320a7c55d00160d54516869f002603c40f481f11a76193c2b880c3029e21ac4a3823903923f545dc8f51039a168c12b41cd86aa088c12b41c9801628b41aa82bf1d22072456a820f0446287c696842b1a4d072606385a707b63cc417e414f99262e8c4c440f183d207c42ae8d3b0ba2174c2fa8bb11faa18cc3278ae316d214640a080f08027002c516801306aa09e4056c53d029d004e1aa800b145a27fc1e390b1078619041c181c90ce2002c51685711a7615cc5d1843f039e02b45ad83550ba6157434f8947001628b44ff81cd0472051c0098eed0ab21bf406c8ad50119073e0058355145a15c469d85731746251c21f89ff048607340a38131167610e20e6c55d0a2a275420b85d3047107262ae864f0aaa154c34f86c91dda053c0a38515209e272425880ab18b23efc0038d08829f19c42aa8eed029d07164338c728387133410d409f9416027a0e0c0a90bf60a4c05689fc837f17144db41bda09a0acc5e28367000d06ee43e81bb0dae1ba41908365195209c444b8983113106ee4548880830f234443f807d113d04b647088d110fe235c4608b15113d047e49a893f0a862512030c0611be1033e3d780ce80db14a4591406b8ada394c27e840d0a6e2442033c067103501a608f875480cf01a4036806700d621640968845200a1d543ad86db0d56061c407800b07421fc440090210f9222a43ee81ed134e21e20c3c06d00d201ac42c812d108a40143ad86f30f22002c3f8412d80d62164034806d00ce1bec0968bcf0f92061c3a884fd10a1061e035885900da07740c38e5310a1061e37d87f10eaa1d6c36d86f30f22203c1d08801115221e44d387dc80d701a4033800b0fe206f440787910dde1bc436887270d5206ec3e49021030e04b442280fb163601ac2ae8e910fb901ae1ec806d00ce01ac32c886513ba0fd441d41bb870a002c0dd41bd80160de442881bd17ae1f220dec7f100d2019c0968c7d108a04043529020837704b489b4005800a07ba0dcc55f171106de2ca88c0836b28b41ad80430d82234408188ec836742b41cc41af812e010a002c1e70009068e71d8d7b04b22a220cfc24509ca0b220cec24505ee2aca0cdc5a100a2088c11385ce833308b445384008327282c5f0418f85ca089421d842f1ad5063617b84e5078106264e888ff127e056463f4015802a184412e82511701061671c8a6083070c7c4e7417f904a0e320bec5890806084c2e290d082f70e0c68140f7851602a2067c0cf18ad00d601a80f680b301643cf417787b60b1a0b6c4d3035d05a60718ae282bf17b460a415d8abe11620adc143135504ee1dc815e826f0e1421e408181020e52099c235008504ae2d08abb0f9904a65e1839b099e3a5c5b2810680f70f6c12289de808b17140224079889e05645d98cd71e3206dc36e86d70dbe1e0475e86e90d5239542a39013030e18e4280850304ea09dc03d80790bb6131c77141278bf2170462d8c3c8247100c454897b049a22f208fc6db115104761ab82e882370d5c47d410d87c6172410991990805041e1c1830d0fa60e6a081c35701e708d400440ed873e227a02dc05b1111006e00d888e81bb002c1ad40d993de2c6a06bc69511c903562b884d5038d034e1c4864e81a3002c47140cf8022336a066c945081a25aa051c0a311c1032608d807d1965031e5a785a6815f32142cb8cc6814b2eb41e340a386ae23e204ec40d0af62a2204dc7af0d7502663e088be812f23fc4a288ad119a02562c685dc80b72234447888b00b6111a047c88911fe2334788893e8107016c0234057803200bc59d8056810317b41298c38809704cc53840118bee157c8a18b3f012e012c040855f0bee450c052822321a6004404185a121d2014411080290d720fd435a8b3b0f7214f456d408381063ffa008c55f009617dc8a190e9145a0f6c1ad804311d208d4008408b8402022a041c095095d012e59f855f0bee020c874891b2286012c0b6808f012f08a42a9408f80860d6c51685f711d208d4004835b04862cbc0658abd15e1012e2af85f70106450c025855f0bee43a42ab804306b628b434985a907e23e6404780970012091417b8376812f092c57e408f9866188c3eb80088097020c2af85f721d2450c2ab804306b628b448d80cb011e1b1c3f08f99073a191c025408f8abe17dc8a1808321d2246c516835b0086023c34f89f913ca264c52e817d00b5023e02189e50106246c4fc855f0bee450c34f8a5d00b605ec4d88ba90a7a03ca046c87f112e224c63888808107020c2af85f7228602042e88ab5145a0d6c56a820f1a3d020e2af85f7011a1744041408d86d61912041c5f70102020c230808b050e117403983470bee15cc62486470c5d022e14789fb104d020e2fb855f0c8a0dac7fe408186fa042203fc7550dda047a03ac601045d018e2e28f0480b7223c206888880ab1ed45a68bf280a7002c516404b978e)) (q (ReplayFast.packedGroup 6 0x200c08b82b900e215b42e88e4b1a5e27d474984a300263e64315822c823717042ea88db22ea083c41640b5870e0d5401c820f00e2005c27e856d016a010a08bc11b022e005c038838700260e841c788e5064214f40928aed1101046e08b8071002e13f429e801300e20d5c1c783a11182049408d413b836e1512092c355150d046e2a281b710fd045e038856d002d01c6005807081eb326489c40ed8c2e0c1c31840818c1e0202073c4e102e1035e06b825104d6363a06bc1171bb1034e1c18f171f2a0564138807103721b2a036c2f700d90246120806d005a06c2036c04509ca090c61983c5018239e432740639266226447d831f008608d408d8063071e0e841a88183121e1b9441886d90246157403640638706010c47d896d023601144ba84fd164625ec0318091040e26040c888848123004c5488899121e01b6036820700c6084c4bd406d9e2a1b5c75e897517a625b2022c031008a024403683d71522157400588e30026258c44c896d014304045f5905911ca20cc3a0406d8142157429e80d30ae2193c26a855b1dda030412180210142157431f8031008a024403680d90372002c06b814901ea2af419440d7877e035a069c0a10c7e01140dc8031012201b406c81c501a60f1436581451ed2091406bc53522b1028602281b9006203640e2824d0142034c1e2813f028a410c19440d3860a0c2c30e80c30ae6193a050c571197e193a048c1c5067e1584132830503d62ee42b880d280db00c40228531037203644e2855d18fa410c0f5813f06360f141578ab2808b00c400580130086011404886010c9e028447188fb12da22f44bd82fb00da09b2050c5ef0ce6152c32240918086002c47188fb12da22f445486dd0ef216f44a340458062002c009804311c622f447d896d130208d445482fb0b1a1b7436b8779119614a42dd85c7128d00c600580d9038a004c01889a7078a0bfc272831106120424099864f1ed61804050861f1762188c2b08091008a1574298813d03b6054c0b5829101ae081c2d3820e81af002c02180ed0cbe035c45f818715ee098a06bc0d70dba1b445b681bb1105011601889a702120f1418881c50266193c31186251762187c18480d909ca002c092804504463b647d285a481af221404c80d6808b169c7b580450ab6105c07340458016083c02180131dda05ac148811917fa08d402285b6826715c42b98ba2824b042418884e5001615742558bd521a6028482684230446193c18d81d30ae228ec09d40c99dda0492018c0d9038a0efc0f881e91762193c2b880c3019200c431f855f02d218ca018c3710c9e15c4322904d200e15648c880310265032600580d903e207a40e28bb10c9e15c4061813f028a410c0f683bf047615348698fa9209a401c11180910086083c0a7819d002a026411a847119e22bcc0648a7a829f05bc016813384820a4c17e40d9838a0f0c1e080e1004e03640998309032a157c003814f0c9e156c30a80008267004c0c68009026623ea06cc013031a002409980d8832b0c24050864f029f15c45f84119808623d445f88e5042604640df40d9804e004c1e083c30016010c47a88bf11e21714109814f18fa183468f82bd0445009e009818d0012002c01380b3808606942b680a6804f004c0c680090786009c00580b3008608d445f88a1041a053c06c82231a3a39e432384bb15f9053e45f88ef024207b404c412197b60cca06cc00b07860f040c680271142004c0ee80b30012069427e8d0311da0364440807d21d6054c0ac86a711c903665e78ccd03ce17bc50082ef14d902ce0c68043014f23c408188d4804f07ec0098043004e17f42e980090b4a029c25d804b0c8e01ca053ce791cce01ce70485b11be5009e0098c650b9a009c70484bb1cf1018e2e98c8c804f31942e68e090c8e012a009c00b003e004c0058a2d06aa263c05380630c86324c30a863f0c9e134c2f1856b0086005c0fd90b100e213f40138f4f00e6005c10780b2804f028c013844f00d60ae2053c053057e1e745d88a6d004218ca031c04306aa002c516898f00a6004c272806303d20ef45d88a6d0c8a41347d4864f097618a4051802709a62bac227807080c7002c516835513fe00a400980a72162010c00b81fb00e213f42b6806300e7002c03980d58a6e0ae2031c017041e088c05980d5117e23d4190806281ab0d5411a865b19e6075c28d40b381660d5c51e80b4814f002c1aa8a2d0086005c0fd8013014e01c410784fd0a62002c2b680b511ea228427887670e86062a05ac357113e236c27885c51e0a1d9c1a28a20816723d447788a10132265427840a78a62002c5168355002e07ec00980738016010c15c85c7081a01c427e856d00d63b4c22487450e922f1436687790146163446e85bb0bb2093c11a824905422282038c8f306ae235a029c31107bd00ae19083570e4623ba014c8e506ae2302013c8d106ae23b200fc11b11c5005e3db88f08027007c0098355002e014c0f881e9004e0de42e98c9317622762013c01f0ba6014c00981e9002e07c40f6801f01aa0d5400581fb1762193c29e85d10ae2053c2fa8c93174616a4319864315c6121c0ca8b910ab1005e0058027005602c405a8131083228b40538017016600a411e80b50056009c06a801306aa002c0f6898f024213d44a384ad07fa0d2c21487bd0fc6) (ReplayFast.packedGroup 6 0x10c02480830c6629cc3c281730c9e03e40ab80ad0272062429b8b328093002c17f807900922ab406c4049a14e0ecc04f8156808f002c02685f5179e005400e83f507f2024c2228029004e04ec12188a7008e012417f862d1f9a1a8c5d280608093098431983ad0f0a193a023c043009a002c30086230c9206bc0418047019a10344b280d512090056013801d088a229c1fa85f5179e0fe404983f3009a157463e840f21d20054003c5f5137a0ebc00340159a761574021871f038e2b5c01680e90c8e15c4099864b01220a4c0a780c3010603c40628043002a011c1fb80cd0302091c554804915e609743d5404980860b745a1823103be181a013c04d0bea2f3c00e83f50a2e43a41f9883d0f96145c41e830f027611140858243040900762fa8bcf009a002c00e8d3b0aba12ac58d90e913aa1ebc5c5815d004e050c0a080490962120c367864900a5012631684eb0149009e2fa8bcf009a00742ae90e91636002c4ea87af159a2e2a00ec5f5179e002c026813b1082007430a8ab50c02192432383990b4a004c4c7908d16763b64310817508e63aa44f181af0bea1694310801302261cc40a2813d03b602e200ec04d0bea04ec4208ab5027606cc02685f510822f3c0058361003a0e641038ed90836009c31980490c9e0e9462489290c9e0e3c0058116809317d404d84d90f09009e1cc800b1db2106c59d8049074a193c3c68c87004d01262fa85a502760e643dd800b1db2106c59d8361009a04c45d18c87004e193c26e83af1a0624a2013c13b0bea0e6400685a50f760bfc00e800b1db2106c5e78b3b02ea01340d988410136192c26c80130092147c28e80610c860514013404981f601240fb81430e610126005893f025a01e44a2893500ce23fa00ec00b003200742fa8bcf027606cc0268841073243dc20d8207034224a4024838f1a96025c3198785022f010c014808f015a103408b890712e6069445a82731a7102b644787ed0159045e206856d1516372c1288d7c812f0edc09740498bea2f3c02690f70342002c00c83990092007420d8175027606cc009864f0f0a26bc28e86330c860bfc013814500c3010c03c86fd0faa1f3c2da8096809b002c1598061009a0a2c08b83991e62421c40287fa822f013414585f500c22f3c5e282b307ea001c756802d1a96425c09a8117166d04d61db83b30f16145c0a3404d80c2002c5e287af056601341fa813503aa059a09ac2b3178a001c83182f30aba2fbc0de8fb2809b01840058bc50f5e0acc1cc86c51e620134402834308d5018629e8bc50c1e0acc030828b026a0e6410090871d5a1fec2098006826b332429e8bc500c20a2c0408815056609142fa8445027e0a8c1888135164a116c2478bad1f9a004c531413f890e1dc4520828c80c3002c307835b056609145168009178a105c021881500c104ee05e80c107460c92097c3b3028d01e643e887f1106225c08e888080cf019c03c412b80ce0faa092c0671dc5046e0338678813f193c5b98644802f22cc2fe800b11aa010c00b811b1cee027c63e895911e2040411a8183071e24940fd89a700f6051409f8815172d027e021800b013e0d6c05383db033d046e459812502362592092c00b11aa0c8400b892509ee06e44ac893d102a23644a5411b916614fc0218925013f259400588d502f200a404f838f074223c4482815919121bac78b409f801623544298c1f12d600fc4b385c518e223c201fc383061a002c01f82c301ea2ec41b1809e81ab002c00b88d510a60d740ac80d3007e22ca069c20d167902b60bc8965074a0e8417b88f102e613a4482402b9a96051a014c02b001600a447140718daa19fc58f4029801600a201cc71b14b620fa014c0290ba200e417b8012807301c4015802906aa232401c82230572083c02188a5118500a6015802900162322014c071015a010c11a802b016e1fcc15c85f500520d5400982f701aa034c2ae878b002e1a7c20688c504ce28aa06ac3a10bea0c4c8ba830d037209340f886f70256128436a8b1e81a7004c17b8071008608d42fa80b700520c4c1aa80d3167e015c55e821881a702dc0158a3d00260e8457b822b0a7a34f2056c355007202dc038802b0572004c1d183a1048602040218af704562bea038c38700570d5c51b832b01aa046c47782b9005622841c183550a72010c2e3801307420e3c4728071079207740f688810f82164c47c889d11ea17f409780d311da1bb41f0903c805728dc1958029146e0d5c08d832b00260e84472820d147e02b4440802b002d02b61aa81ed0ac202b208dc3570aba0d5408d8a771101046e37d82b906ae0d5408d88f50b9223ec00983a1085a239445081ad11f2129c1bd411b8df60ae41ab855d0236147c47883d907ea23b4271824d1142010c43d85c70e26393a08dc3570aba23ec00983a50742434c87a81178c962fba05ac3a1002501c6186801e805301c406a801709fa02d42b6807106ae21fc00983a1071e04ec01440b581aa045c1ab835503da02d4469811502a102d615c80170a6e01c41aa812511a2069c08d80b511c5049629b856d07c231bc206804281ab005c038811701aa04942b68aa104ce09546eb84e51b19049608b88030572049406a835513ea3a4c0098bad0c56135c11681f7155a168421a825b04d1049615c8537070e23d410982b90b92))) (q (q (ReplayFast.packedGroup 6 0x2c1ad810302962cbc121402f8016005a006c043102a0032012c043102a0044006c161004a223c0068964804b0c7c0128891111215b43a5802f0b1a11245e28896804f2054013895d12f600ec014896709f223d418f8043007e210c4bc858d0c7a1b84617803c807f23d418f89670016083c391889301ee24aa01dc04311ea08d4014896709f2002c050890911262fac07f803b129e25ec01e820f0446221436b86df12562f2c39f81ed070a01b42c8858f0d12142464b812b141900f6449892b03da269c3248b92807725ec2b38fa9070a24aa013c027006f05f402140278086162440a800b11de23c401482130b8a1c2447680210d020462010c8ef01320482009c3a100260de402240138742219c1bc81f103da32640098ab50d4e1fec0b880c3005a12ec010828f007a03640a285d31a0d004e0148027006e00ec1b48c6500260e8417b8043001603cc08c4013802600fc1e0401380160e0c1d88223041e004c68f403b804e174201bc0270ba20eec1da8027006e193c02281451cf606640c5403787760ed40f481f103260cd2013c03709da17bc02185350ba60e542d28619114e08dc013803a8083174c566403f877e036201ecbb1124100de002804c806b043c00b4027806e16bc2d68d78802f00542fe80ed173e08f40028a2d06b6010c004801d020623a200ac005002e08740218a2d07b6005200ec235117d005e0138017000a002c51680dd003a146440a817714c5009e00b801d0a32205400280dd001628b43b48087004e02f41218a62804f037440c401d802e032c29e4017800a03742fe8cd1073200a40048043046a013c47588ed09c60612002c383000a00c4002800b0742009a002d0cd0bfa00145e7803f074217f40028bcf219a0c3401f8341219a001418690070bfa2f3c021803f074a05cc1c7807b02f604ec0058297006a2dd400e8207042e3b9c4e38129178a21540cb84491d2e45d41aa808f005e1cac00b851300d606940c7402f912201ac447401d8f9a239c0384005800a04ec803830d070643342fe8569170e007424c8c49093e1b5407a8294803b0c3486685fd0c66192401f40058276433418685fd173a19ec00286330546185419f8bad003a285a002c13b061a43340178021000900be866813b074a2dd433d8b9d02f2002c186829700f600f400e8081178a183c42a84a10a7a065c2c18e9701be20540178029150204c409b80fb008215ec49f893911fe2824466404194fa26744e18041140900f603d8b7500160c342fe89df020e0acc2d08929102a14f40218a9313a202743f64027a19a0e8c803830d09ee0bac0dc802709be00d400e8081178a2154250853d0b82153c74b80df102a00f415a805b008500f61d190cd0372009c803830d09ee0bac01a801d10aa3a5c8ba83550942037c3e68081033614f41388b7500f60e3c021803d117e233411a818e807b0cf4472890517ba240a01ac30d00ba277a013c30d0bfa0d0200ecb1f1dce2c9200dc72f000100360808a82800f00a4021800d0016001c00ac8e9046a0d6c004400f80523b1a006c0010016003c00385f50c3624f440a853d034600340148043119a22b447585b10b5616b41068014801b003c014801b001617d40038001009a2a8c5ca8e0501ae022c59d8ed900a20c2400683b9077e2ad41fe8b59021211d40d38175006a0adc573400f8bea186c00d8007000214f41168815001e002c014801d1c0a2e547e68ed900a212641fe401d8b8e010a007c53d102a035c007401b8bea169200ac31f110a1b7436b87790dc616fa003c5f515921f92000c001009a17d400580070ac60fd402f89af118e1364067838c800f17d400081e5009a002c39080070aba15640e38eed0c9633441ad8a2d0086029c0048015081a08d44754015984e310447440078016013400080070e4217d40f2835b145a0054021800b0c02191c619801b014e002420680b31be500562fa81e506b628b402180150b420f6c59d88c7014e00244f180b3036a29cc3c281310fa216d46f940158086005468b8ded1bfe297c2da825d001213946d9401580861fb44e8840d1a2a2974125825d001213946d84007800217d45d585a70f66001c00a401b927a25142c6811e802b010c0058a2d06b60f6c02580090c8e02cc03940078bea2eac3d985a7018e1694566804d0002010c0058d3b18fa001c01981ff145a0d6c4f48a950095001e19c817e800301342fa800b179e00741fa83f30002169c0458ab5002a157463e840f000e2cec0b740158bea00042d3813b215a2f3c00e83f5009a002c0458ab5114e0fe40498b3b02ea00a400a862f0c02191c0d78199126e145409e8026802b2f3c014804302ea04ec41588a714e61e1409880150a2e145400d804b176a213a00dc043179e002c1aa83ad1f9a193c30089a1011206bc206801a802b1e1400a802702923a5c1da8020804f229c48b85050a2205141d68fcd15a603140ad8ab904be26843f4803d03c61ac43568687020a1f640758be517c62b0c02c4015829a051c2888e9717fe0082000c0150276009c00e85f5179e013400086a721d22ad47768511051e052401681e902e1000600e8027002a04ec12183f5009a245c22288a70bea2f3c1fc809307e60c3c3e582050066011c32185110092185431186210c9228d47b381f1000203e2024c0290276) (ReplayFast.packedGroup 6 0x1401885d10001001600c8015000a26ec122802101ba0a7400440018032000400385f90c5e002c00b885f003a003428887c71a1100060068001000e057c0058027083a342400980111562323c32586470f1215ba009c02307ba0034000802f000e057c054802b0c5e43a43008012805719042fb8c8f188a1dea013c00702be02a405f86150c6a18bc31f80270f6a1a9c55a8171005a1e22013c00b02da1192011c007033200ba00ec50f005d001e0038245003a1904350401d993a001e00e837d0bf2001c0068f4f14e50076011800b001a000400e4023800e0ea4312864f016202ac05e81c306ee1a9c02a40138086011c00588c9115608544924007800e030430b83a70c9e15d40088770800f002c4258c49005e004c01180070bf2005c42f802715a618c406f860119aa011413882070086003c02385c3045d009e5d78fed002a193a011c7ff155e039460440138742004c11f9138803b088c03240078152212c0178c4909be010c0078007008e22ac4438463123100660058019002e00c200cc00b008e00641078005004d0066023804300321b743b68ad520b5006602380430b12002c00c801d117e230401485c5064e166478287670dc61dcc46a83530a521e8a00cc0470052100c78a88e4802b008c00285f906fa00e4006801507521cbc2ff803505920b3c1978c6100320374015403586fa17e463e800b0e5e0df401f4015802a00d201fc0e706e900e6005803f00460df401c82ad06da06ac2b2800c807f00bc0028285002e00e451682ad06da008c01f80dd011a1744057403f8b92011a01cc03906fa17fc006403980720df42fc8c7d001900e6142800f0016005c023858b005e09c41be80050bf200f448c90c507c600e43bf80770eca00fa01cc58b089e43141f184048047072c024804f000a00e4011800c809f00140e590770093013c00285eb00a2072c00285f906fa20740278b2f03e6310c06d8049059a2adc10382710016003c2fc8017008e049c03a863280a3072c00280e303e6013e397800c800b003418680050bf2283c027805107060c3400285f9074217fc2e8810715a621b406f87cc80a30e0c00285f106f5013e1c185ff134e07c418680050bf2124201fc0bb05a1006e0b2803c801f013c498800f007e2602007c00b11c2006c4b080a3001d013e023800b11c2010c0be88f8803724c4006804f12a6002c47089810036011c47c810d005d013e1c285671f522602026cb1b0079012e2a9803c8093072c3df86f8808f24ac4bd804711ea012445b800b11b60d3c1118967063e00a44e586d70bda183c02183e9046a0bec67b85e3082e33ac29485b31195011e024800b12f2259c02589090b6e011c4498029009a010a023c049008d01362c688db064222dc431834f13960ba404a80d30dba1b5c18083030c0605540ac86d10f022f2c08d82a50bbe13fc38b807d08a1012e02488b70016012c4a78013009a23d40219139112620bc272807d069e088c15d4049861a013c89c80490025013e1868c1d12f2401c00588db12120c844b3802f001a1574021803d0b1a2942026c92b008f25e40238909009a18fc006800b11b60e1445b81ed022a2a1c0d4835502a6034a026cbcf0019012e4bd804993820032023c8b712560a5c07b897a808b18fc10f403d924e011401e896f006e23ca022c975000a00c201fc005000100f600588d680770d24297403981c207ca017c947007200bc4564039852e062c018c001001900be00580170315009e10988c8804b004c89c400d902a002c00688d311c60094013801711b5009e005804311aa22fc01c88cc804b002c46a84f90086009446880270e7a236a013c00b000e170438588cc804b002c44f8043003a235401287650ed613c446d804d000e23842e08cd911990096005889f117e010c3768755004a23842c688c9004e23041938849063a195c22481530ece3ff427881b711b6069c43f40278016235400885e70d4d00962fb800b11aa183c20985e313e6235a010c00b016a28b2007c8f912d6172c5ee400d804e00344b1800f0c1e013439c8024801f010c47782350016005c4b088b1000e163445485c10dba18ec676400d804e010c40a800d11f625b418f84f900420d7401789810b1a1ddc3cb87950c7a1dfc372873f0dc2003c28588a9071e20c445e8e8106de2f5c3b4827112ea43144aa402f92da23ec0218381020603741d086a706f21134022815312ea22f40348f26804323ec18f80430016007c4b6890f01422fac44c80fb004217bc1c0810301ba07b418989751492081c78a86d70db63af4371807f1ca6003c0a98449071e3f7c17c85e880430c7c4c0858d01de29fc49986d707b2048c78a863f12ad00360138043102a002c0068025002e001c2e08021005200bc48288b312d60bec08e80d3012a0c041818603177500be18f84f9005e228c4868283115100be27c8235005e22b445d840d0b1a19dc3ba85ba805f13e411a8029063e083457c87230dba1b5c35e86e3179609bc007858d05fe0e3c44b833f12610086478802111c9009602680150101008601488f9002e163445080ef0dae2be2006c027001600bc02680a9001a2284478820d00520082006c027005e01340548029004e00bc005802500ae003401385f500162af4017853d009a033c064803b07420de4018403b8086)) (q (ReplayFast.packedGroup 4 0xb0419f82990c4e0082003c565022a0e140f681a902a63c9c3ab87270012008429a88c7188e0f6401289548007001c00184fd0ada005419080010a6a008c01f887517a6056457687550eb61d643a988fb0db61d1c3798761153e0e4c1c8803b2026161c29681fd01fa07840098029004e0492001c007000a000400b800307064594023895506b200141c19165008e07ac00780150642002c0008011003e0cb2008c213008d000e000800312aa00fc03e803c8007005c3c780110006000400584ed0a6a008c5a88143003e00e2008c03d00022554003801501f601341ec8535090a1c9436d8010804b11fc0074015802a0114021800b0002238c45e820d004a23ec45486dd0da22db40168898804b000417f8025126500560228007005e0052022c001121d00b6016802f0151010e0008954807f000444c403d800222f201cc53509da2cc2016c0370bde00b201bc007008e000401b88fa806b14d456a80b70baa13b410782231a5900b6016800c805f00bc1d08004806301bc042402f86fe0014387802506de00341578bce805b2f3c002402b802e012a014c409005d009e205802e804714dc01740218a7e1b9a00ec163007900662b8803c802f157401e40158002018a009c029042100460148af880130744212400780020342002c9330003) (q (ReplayFast.packedGroup 2 0x7b408a831515ca06a4003804d003a006c0889061067e0e8c12180090016168c5bb85ef00660704102400b800a000c18a8007022a01342b2838503da06a400e8bcf0222418419f83a30012000401a40098aca32440188799003200aa003c0030aca0454002838503da06a418a8bcf002a0d7400080071922) (ReplayFast.packedGroup 0 0xdc006800100820034000896d000a000c1c28565179e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31104 : (runProg 6 (evenMask 217) (s31104,get4 s31104 0) p31104).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h48 h64 h68 h76 h84 h100 h112 h123 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u127 (R u123 (R u121 Z3045 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3055 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3056 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3057 121) 123) 127)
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
  have u56 := (R u64 (R u62 (R u48 Z3278 48) 62) 64)
  have u32 := (R u64 (R u62 (R u48 Z3280 48) 62) 64)
  have good : Claims4 f s31104 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4363 u60 60) u91 91) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R Z6787 u68 68),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1762 u100 100),Z7205,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2825,Z7759,Z2825,Z2825⟩⟩,⟨⟨Z269,(R (R (R Z4964 u60 60) u91 91) u124 124),Z269,Z269⟩,⟨Z1053,(R Z6861 u68 68),Z1053,Z1053⟩,⟨(R (R Z1948 u46 46) u54 54),Z7357,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3390⟩,⟨⟨Z459,(R (R Z5540 u60 60) u124 124),Z459,Z459⟩,⟨(R u20 Z1183 20),Z6961,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u57 Z2100 57),Z7509,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3633⟩,⟨⟨Z663,(R (R (R Z5869 u56 56) u60 60) u124 124),Z663,Z663⟩,⟨(R u126 Z1539 126),Z7082,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u48 Z2472 48),Z7619,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4496 u100 100) u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z911 u84 84),(R Z6806 u68 68),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1820,Z7243,Z1820,Z1820⟩,⟨Z2910,Z7808,Z2910,Z2910⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5220 u60 60) u91 91) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z6878 u68 68),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1966,Z7409,Z1966,Z1966⟩,Z3449⟩,⟨⟨Z491,(R Z5613 u32 32),Z491,Z491⟩,⟨(R u57 Z1242 57),Z6986,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2191,Z7530,Z2191,Z2191⟩,Z3671⟩,⟨⟨Z695,(R Z6729 u68 68),Z695,Z695⟩,⟨(R u127 Z1583 127),Z7116,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2602,Z7665,Z2602,Z2602⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4579 u56 56),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z967 u84 84) u91 91) u115 115),(R Z6824 u68 68),(R (R (R Z967 u84 84) u91 91) u115 115),(R (R (R Z967 u84 84) u91 91) u115 115)⟩,⟨Z1836,Z7274,Z1836,Z1836⟩,⟨(R u126 Z3208 126),Z7834,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5338 u60 60) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1118,Z6895,Z1118,Z1118⟩,⟨(R u7 Z1993 7),Z7445,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3519⟩,⟨⟨(R u76 Z585 76),(R (R (R Z5696 u60 60) u100 100) u124 124),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1339 u89 89) u122 122),Z7014,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨Z2310,Z7577,Z2310,Z2310⟩,Z3715⟩,⟨⟨(R u7 Z722 7),(R Z6747 u68 68),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1654 u128 128),Z7147,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2666,Z7708,Z2666,Z2666⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4683 u56 56),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z984 20),(R Z6843 u68 68),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1905,Z7307,Z1905,Z1905⟩,Z3351⟩,⟨⟨(R u71 Z368 71),(R (R Z5413 u60 60) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1145 7),Z6927,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u48 Z2035 48),Z7489,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3570⟩,⟨⟨Z628,(R (R Z5784 u60 60) u124 124),Z628,Z628⟩,⟨(R (R Z1469 u30 30) u61 61),Z7048,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),Z7595,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3759⟩,⟨⟨(R u48 Z773 48),(R Z6764 u68 68),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1723,Z7174,Z1723,Z1723⟩,⟨Z2761,Z7741,Z2761,Z2761⟩,(R Z4254 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4411 u56 56),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z865 20),(R Z6791 u68 68),(R u20 Z865 20),(R u20 Z865 20)⟩,⟨Z1767,Z7213,Z1767,Z1767⟩,⟨(R (R Z2849 u56 56) u63 63),Z7766,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨Z293,(R (R (R Z5000 u60 60) u100 100) u124 124),Z293,Z293⟩,⟨Z1064,(R Z6865 u68 68),Z1064,Z1064⟩,⟨Z1952,Z7372,Z1952,Z1952⟩,Z3417⟩,⟨⟨(R u76 Z469 76),(R (R Z5575 u60 60) u124 124),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1217,Z6966,Z1217,Z1217⟩,⟨(R (R Z2157 u46 46) u58 58),Z7516,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3644⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z6716 u68 68),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1545 126),Z7095,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2509 57),Z7625,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4506 u60 60) u100 100) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z915,(R Z6810 u68 68),Z915,Z915⟩,⟨Z1824,Z7253,Z1824,Z1824⟩,⟨Z2917,Z7815,Z2917,Z2917⟩⟩,⟨⟨(R u71 Z319 71),(R Z5243 u32 32),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1103,(R Z6883 u68 68),Z1103,Z1103⟩,⟨Z1972,Z7416,Z1972,Z1972⟩,Z3456⟩,⟨⟨(R Z514 u12 12),(R Z5639 u32 32),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u57 Z1250 57),Z6992,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2204,Z7553,Z2204,Z2204⟩,Z3677⟩,⟨⟨Z701,(R Z6733 u68 68),Z701,Z701⟩,⟨(R u127 Z1595 127),Z7122,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R Z2611 u113 113) u122 122),Z7675,(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4590 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z972 20),(R Z6830 u68 68),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1871,Z7278,Z1871,Z1871⟩,⟨(R u127 (R u123 Z3255 123) 127),Z7848,(R u127 (R u123 Z3255 123) 127),(R u127 (R u123 Z3255 123) 127)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5350 u32 32) u60 60) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1124,Z6899,Z1124,Z1124⟩,⟨(R u71 Z2007 71),Z7454,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3525⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R (R Z5715 u60 60) u124 124),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1347,Z7019,Z1347,Z1347⟩,⟨(R (R Z2320 u46 46) u61 61),Z7582,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3721⟩,⟨⟨(R u71 Z736 71),(R Z6751 u68 68),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1658 u128 128),Z7153,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u20 Z2682 20),Z7714,(R u20 Z2682 20),(R u20 Z2682 20)⟩,(R (R Z4115 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4694 u115 115),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z988 20),(R Z6847 u68 68),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1914,Z7324,Z1914,Z1914⟩,Z3359⟩,⟨⟨Z387,(R (R (R (R Z5441 u32 32) u60 60) u91 91) u124 124),Z387,Z387⟩,⟨(R u71 Z1158 71),Z6935,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2059,Z7493,Z2059,Z2059⟩,Z3589⟩,⟨⟨Z637,(R (R (R (R Z5809 u60 60) u107 107) u115 115) u124 124),Z637,Z637⟩,⟨Z1476,Z7057,Z1476,Z1476⟩,⟨(R Z2396 u112 112),Z7604,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3776⟩,⟨⟨(R u76 Z790 76),(R Z6772 u68 68),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1730,Z7179,Z1730,Z1730⟩,⟨(R (R Z2770 u113 113) u125 125),Z7746,(R (R Z2770 u113 113) u125 125),(R (R Z2770 u113 113) u125 125)⟩,Z4299⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4416 u60 60) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z878 20),(R Z6795 u68 68),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1788,Z7220,Z1788,Z1788⟩,⟨Z2854,Z7777,Z2854,Z2854⟩⟩,⟨⟨Z297,(R (R Z5034 u60 60) u124 124),Z297,Z297⟩,⟨Z1073,(R Z6869 u68 68),Z1073,Z1073⟩,⟨Z1956,Z7380,Z1956,Z1956⟩,Z3425⟩,⟨⟨(R u76 Z477 76),(R (R Z5588 u32 32) u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1228,Z6974,Z1228,Z1228⟩,⟨Z2173,Z7522,Z2173,Z2173⟩,Z3651⟩,⟨⟨Z682,(R Z6720 u68 68),Z682,Z682⟩,⟨Z1564,Z7100,Z1564,Z1564⟩,⟨(R u57 Z2522 57),Z7629,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4534 u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z921 20),(R Z6814 u68 68),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1828,Z7261,Z1828,Z1828⟩,⟨(R Z2926 u128 128),Z7822,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5275 u60 60) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1107,Z6887,Z1107,Z1107⟩,⟨Z1976,Z7427,Z1976,Z1976⟩,Z3471⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R (R Z5648 u32 32) u60 60) u124 124),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6996,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2242,Z7563,Z2242,Z2242⟩,Z3691⟩,⟨⟨Z705,(R Z6738 u68 68),Z705,Z705⟩,⟨Z1635,Z7129,Z1635,Z1635⟩,⟨Z2623,Z7690,Z2623,Z2623⟩,Z3931⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4615 u60 60) u107 107) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z976 20),(R Z6834 u68 68),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1893,Z7288,Z1893,Z1893⟩,Z3317⟩,⟨⟨(R u7 Z340 7),(R (R Z5371 u60 60) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1128,Z6911,Z1128,Z1128⟩,⟨(R u71 Z2016 71),Z7469,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3531⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R (R (R Z5745 u60 60) u115 115) u124 124),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R Z1363 u59 59),Z7027,(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨Z2336,Z7587,Z2336,Z2336⟩,Z3733⟩,⟨⟨(R u71 Z745 71),(R Z6756 u68 68),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),Z7161,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R (R Z2716 u84 84) u100 100) u115 115) u124 124),Z7719,(R (R (R (R Z2716 u84 84) u100 100) u115 115) u124 124),(R (R (R (R Z2716 u84 84) u100 100) u115 115) u124 124)⟩,Z4211⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4711 u56 56),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,(R Z6852 u68 68),Z1023,Z1023⟩,⟨Z1922,Z7333,Z1922,Z1922⟩,Z3376⟩,⟨⟨(R u1 Z402 1),(R (R (R (R Z5479 u60 60) u91 91) u107 107) u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1167 71),Z6942,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2079 u100 100),Z7497,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3595⟩,⟨⟨Z647,(R (R (R Z5830 u60 60) u115 115) u124 124),Z647,Z647⟩,⟨(R (R Z1496 u89 89) u125 125),Z7064,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R u127 Z2441 127),Z7608,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3783⟩,⟨⟨(R u76 Z801 76),(R Z6779 u68 68),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1744,Z7193,Z1744,Z1744⟩,⟨(R u126 Z2806 126),Z7750,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R (R Z4307 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4462 u32 32) u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z899,(R Z6801 u68 68),Z899,Z899⟩,⟨(R (R Z1814 u100 100) u115 115),Z7231,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u127 Z2865 127),Z7799,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5054 u56 56) u60 60) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1077,(R Z6874 u68 68),Z1077,Z1077⟩,⟨Z1961,Z7399,Z1961,Z1961⟩,Z3441⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5606 u32 32) u60 60) u124 124),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1232,Z6982,Z1232,Z1232⟩,⟨(R (R Z2183 u105 105) u122 122),Z7526,(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,Z3665⟩,⟨⟨Z686,(R Z6725 u68 68),Z686,Z686⟩,⟨(R (R Z1578 u32 32) u63 63),Z7105,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7648,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4546 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z932,(R Z6818 u68 68),Z932,Z932⟩,⟨Z1832,Z7268,Z1832,Z1832⟩,⟨(R u57 Z2945 57),Z7827,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5305 u60 60) u115 115) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1113,Z6891,Z1113,Z1113⟩,⟨(R u7 Z1986 7),Z7437,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3503⟩,⟨⟨(R u76 Z578 76),(R (R (R Z5670 u60 60) u100 100) u124 124),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1328,Z7007,Z1328,Z1328⟩,⟨(R u48 Z2253 48),Z7571,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3708⟩,⟨⟨(R u7 Z714 7),(R Z6743 u68 68),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1643,Z7133,Z1643,Z1643⟩,⟨(R Z2635 u59 59),Z7695,(R Z2635 u59 59),(R Z2635 u59 59)⟩,(R (R Z3967 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4643 u60 60) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z980 20),(R Z6839 u68 68),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1899,Z7299,Z1899,Z1899⟩,Z3324⟩,⟨⟨(R u7 Z344 7),Z5404,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1137 7),Z6920,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2022 71),Z7479,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3564⟩,⟨⟨Z609,(R (R (R Z5759 u60 60) u107 107) u124 124),Z609,Z609⟩,⟨(R u76 Z1432 76),Z7032,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R (R Z2346 u105 105) u125 125),Z7591,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3739⟩,⟨⟨(R u71 Z751 71),(R Z6760 u68 68),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,Z7166,Z1712,Z1712⟩,⟨Z2735,Z7728,Z2735,Z2735⟩,Z4239⟩⟩,⟨⟨⟨Z262,(R (R (R Z4723 u56 56) u60 60) u124 124),Z262,Z262⟩,⟨Z1044,(R Z6857 u68 68),Z1044,Z1044⟩,⟨Z1928,Z7346,Z1928,Z1928⟩,Z3384⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R (R Z5504 u60 60) u91 91) u124 124),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R u71 Z1174 71),Z6953,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),Z7503,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3610⟩,⟨⟨Z652,(R (R Z5858 u60 60) u124 124),Z652,Z652⟩,⟨(R u126 Z1530 126),Z7074,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u48 Z2461 48),Z7613,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3789⟩,⟨⟨(R u1 Z817 1),(R Z6783 u68 68),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,Z7200,Z1758,Z1758⟩,⟨(R u126 Z2813 126),Z7754,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4334 u91 91) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4364 u60 60) u91 91) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z6788 u68 68),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1763,Z7206,Z1763,Z1763⟩,⟨Z2837,Z7761,Z2837,Z2837⟩⟩,⟨⟨Z270,(R (R Z4977 u60 60) u124 124),Z270,Z270⟩,⟨Z1054,(R Z6862 u68 68),Z1054,Z1054⟩,⟨(R (R Z1949 u46 46) u54 54),Z7358,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3412⟩,⟨⟨(R Z461 u12 12),(R (R Z5549 u60 60) u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u20 Z1194 20),Z6963,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u57 Z2102 57),Z7512,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3635⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z6713 u68 68),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1541 126),Z7084,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u64 (R u48 Z2473 48) 64),Z7621,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4499 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z912 u84 84),(R Z6807 u68 68),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1821,Z7244,Z1821,Z1821⟩,⟨Z2911,Z7810,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z5233 u60 60) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z6879 u68 68),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1968,Z7412,Z1968,Z1968⟩,Z3451⟩,⟨⟨Z493,(R (R (R Z5615 u32 32) u60 60) u124 124),Z493,Z493⟩,⟨(R u57 Z1244 57),Z6987,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2194,Z7547,Z2194,Z2194⟩,Z3672⟩,⟨⟨Z696,(R Z6730 u68 68),Z696,Z696⟩,⟨(R u127 Z1588 127),Z7118,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2605,Z7668,Z2605,Z2605⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4582 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z968 u84 84) u91 91) u115 115),(R Z6825 u68 68),(R (R (R Z968 u84 84) u91 91) u115 115),(R (R (R Z968 u84 84) u91 91) u115 115)⟩,⟨Z1837,Z7275,Z1837,Z1837⟩,⟨(R u126 Z3209 126),Z7838,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z5341 u32 32),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1119,Z6896,Z1119,Z1119⟩,⟨(R u7 Z1995 7),Z7446,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3521⟩,⟨⟨(R u76 Z588 76),(R (R (R (R Z5700 u60 60) u100 100) u115 115) u124 124),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1340 u122 122),Z7016,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7578,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3716⟩,⟨⟨(R u7 Z723 7),(R Z6748 u68 68),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1655 u128 128),Z7148,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2669,Z7710,Z2669,Z2669⟩,(R Z4102 u115 115)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4685 u60 60) u124 124),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u20 Z985 20),(R Z6844 u68 68),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1908,Z7308,Z1908,Z1908⟩,Z3352⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5415 u56 56) u60 60) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1146 7),Z6928,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u48 Z2041 48),Z7490,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3572⟩,⟨⟨Z629,(R (R (R Z5786 u56 56) u60 60) u124 124),Z629,Z629⟩,⟨(R (R Z1470 u30 30) u61 61),Z7051,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2391 126),Z7596,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3762⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z6767 u68 68),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1724,Z7175,Z1724,Z1724⟩,⟨(R (R Z2766 u113 113) u125 125),Z7742,(R (R Z2766 u113 113) u125 125),(R (R Z2766 u113 113) u125 125)⟩,(R Z4256 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4412 u56 56),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z866 20),(R Z6792 u68 68),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1770,Z7216,Z1770,Z1770⟩,⟨(R (R Z2850 u56 56) u63 63),Z7767,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨Z294,(R (R Z5010 u60 60) u124 124),Z294,Z294⟩,⟨Z1067,(R Z6866 u68 68),Z1067,Z1067⟩,⟨Z1953,Z7375,Z1953,Z1953⟩,Z3420⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5579 u60 60) u115 115) u124 124),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1222,Z6967,Z1222,Z1222⟩,⟨(R (R Z2159 u46 46) u58 58),Z7517,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3645⟩,⟨⟨Z679,(R Z6717 u68 68),Z679,Z679⟩,⟨(R u126 Z1546 126),Z7096,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2512 57),Z7626,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4508 u60 60) u100 100) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z916 u84 84),(R Z6811 u68 68),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1825,Z7255,Z1825,Z1825⟩,⟨Z2920,Z7817,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5245 u32 32) u60 60) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1104,Z6884,Z1104,Z1104⟩,⟨Z1973,Z7418,Z1973,Z1973⟩,Z3458⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5641 u32 32) u60 60) u124 124),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1288,Z6993,Z1288,Z1288⟩,⟨Z2207,Z7557,Z2207,Z2207⟩,Z3679⟩,⟨⟨Z702,(R Z6734 u68 68),Z702,Z702⟩,⟨(R Z1600 u91 91),Z7123,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2616,Z7676,Z2616,Z2616⟩,Z3899⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4602 u107 107) u115 115),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z973 20),(R Z6831 u68 68),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1874,Z7280,Z1874,Z1874⟩,⟨(R u127 (R u123 Z3256 123) 127),Z7849,(R u127 (R u123 Z3256 123) 127),(R u127 (R u123 Z3256 123) 127)⟩⟩,⟨⟨(R u7 Z337 7),(R Z5359 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1125,Z6900,Z1125,Z1125⟩,⟨(R u71 Z2010 71),Z7461,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3527⟩,⟨⟨(R u76 Z595 76),(R (R (R Z5723 u60 60) u107 107) u124 124),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1349,Z7020,Z1349,Z1349⟩,⟨Z2323,Z7583,Z2323,Z2323⟩,Z3722⟩,⟨⟨(R u71 Z739 71),(R Z6752 u68 68),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1659,Z7154,Z1659,Z1659⟩,⟨(R (R (R Z2713 u100 100) u115 115) u124 124),Z7715,(R (R (R Z2713 u100 100) u115 115) u124 124),(R (R (R Z2713 u100 100) u115 115) u124 124)⟩,(R (R Z4116 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4702 u60 60) u115 115) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z989 20),(R Z6848 u68 68),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1919,Z7325,Z1919,Z1919⟩,Z3372⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z5452 u60 60) u91 91) u100 100) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1161 71),Z6938,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2072,Z7494,Z2072,Z2072⟩,Z3591⟩,⟨⟨Z641,(R (R (R Z5812 u60 60) u107 107) u124 124),Z641,Z641⟩,⟨Z1481,Z7060,Z1481,Z1481⟩,⟨Z2401,Z7605,Z2401,Z2401⟩,Z3778⟩,⟨⟨(R u76 Z795 76),(R Z6773 u68 68),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1732,Z7180,Z1732,Z1732⟩,⟨(R (R Z2771 u113 113) u125 125),Z7747,(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩,(R Z4303 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4426 u32 32),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z879 20),(R Z6796 u68 68),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1790,Z7222,Z1790,Z1790⟩,⟨Z2855,Z7787,Z2855,Z2855⟩⟩,⟨⟨Z298,(R (R Z5045 u60 60) u124 124),Z298,Z298⟩,⟨Z1074,(R Z6870 u68 68),Z1074,Z1074⟩,⟨Z1957,Z7392,Z1957,Z1957⟩,Z3427⟩,⟨⟨(R u76 Z478 76),(R (R (R (R Z5596 u32 32) u60 60) u100 100) u124 124),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1229 u84 84),Z6975,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2175,Z7523,Z2175,Z2175⟩,Z3653⟩,⟨⟨Z683,(R Z6721 u68 68),Z683,Z683⟩,⟨Z1565,Z7101,Z1565,Z1565⟩,⟨Z2560,Z7630,Z2560,Z2560⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4539,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z922 20),(R Z6815 u68 68),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1829,Z7265,Z1829,Z1829⟩,⟨(R Z2928 u128 128),Z7823,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5283 u60 60) u107 107) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1108,Z6888,Z1108,Z1108⟩,⟨Z1977,Z7428,Z1977,Z1977⟩,Z3472⟩,⟨⟨(R u76 Z573 76),(R (R (R (R Z5650 u32 32) u56 56) u60 60) u124 124),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6997,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u48 Z2243 48),Z7564,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3694⟩,⟨⟨(R u7 Z707 7),(R Z6740 u68 68),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1637,Z7130,Z1637,Z1637⟩,⟨Z2625,Z7691,Z2625,Z2625⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4616 u60 60) u107 107) u124 124),Z88,Z88⟩,⟨(R u20 Z977 20),(R Z6835 u68 68),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1894,Z7293,Z1894,Z1894⟩,Z3319⟩,⟨⟨(R u7 Z341 7),(R (R Z5380 u60 60) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1129,Z6912,Z1129,Z1129⟩,⟨(R u71 Z2018 71),Z7470,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3533⟩,⟨⟨Z599,(R (R Z5748 u60 60) u124 124),Z599,Z599⟩,⟨(R Z1365 u59 59),Z7028,(R Z1365 u59 59),(R Z1365 u59 59)⟩,⟨(R (R Z2342 u105 105) u125 125),Z7588,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,Z3735⟩,⟨⟨(R u71 Z746 71),(R Z6757 u68 68),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),Z7162,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R (R Z2717 u84 84) u100 100) u115 115) u124 124),Z7723,(R (R (R (R Z2717 u84 84) u100 100) u115 115) u124 124),(R (R (R (R Z2717 u84 84) u100 100) u115 115) u124 124)⟩,Z4231⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4716 u60 60) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,(R Z6854 u68 68),Z1032,Z1032⟩,⟨Z1923,Z7338,Z1923,Z1923⟩,Z3378⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5486 u60 60) u91 91) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),Z6946,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2080 u112 112),Z7498,(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3596⟩,⟨⟨Z649,(R (R Z5833 u60 60) u124 124),Z649,Z649⟩,⟨(R Z1497 u125 125),Z7068,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u127 Z2443 127),Z7610,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3784⟩,⟨⟨(R Z808 u112 112),(R Z6780 u68 68),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1746,Z7194,Z1746,Z1746⟩,⟨(R u126 Z2807 126),Z7751,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R Z4308 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4463 u32 32) u60 60) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,(R Z6802 u68 68),Z907,Z907⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),Z7232,(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,⟨(R u127 Z2866 127),Z7800,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z306 7),(R Z5195 u32 32),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1079,(R Z6875 u68 68),Z1079,Z1079⟩,⟨Z1962,Z7400,Z1962,Z1962⟩,Z3443⟩,⟨⟨(R u76 Z482 76),(R (R Z5608 u32 32) u107 107),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1233 u84 84),Z6983,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R Z2185 u105 105) u122 122),Z7527,(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,Z3666⟩,⟨⟨Z690,(R Z6726 u68 68),Z690,Z690⟩,⟨(R Z1579 u63 63),Z7106,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7650,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4547 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,(R Z6819 u68 68),Z943,Z943⟩,⟨Z1833,Z7270,Z1833,Z1833⟩,⟨(R u57 Z2947 57),Z7828,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5308 u60 60) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1114,Z6892,Z1114,Z1114⟩,⟨(R u7 Z1987 7),Z7439,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3505⟩,⟨⟨(R u76 Z579 76),(R (R Z5676 u100 100) u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1336 u89 89) u122 122),Z7009,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨(R (R Z2266 u12 12) u60 60),Z7572,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3710⟩,⟨⟨(R u7 Z716 7),(R Z6744 u68 68),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1644,Z7135,Z1644,Z1644⟩,⟨(R Z2637 u59 59),Z7705,(R Z2637 u59 59),(R Z2637 u59 59)⟩,(R Z4062 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4644 u60 60) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z981 20),(R Z6840 u68 68),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1900,Z7300,Z1900,Z1900⟩,Z3326⟩,⟨⟨(R u71 Z362 71),(R (R Z5406 u60 60) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),Z6924,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),Z7481,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3566⟩,⟨⟨Z620,(R (R Z5766 u60 60) u124 124),Z620,Z620⟩,⟨(R (R (R Z1442 u84 84) u91 91) u124 124),Z7034,(R (R (R Z1442 u84 84) u91 91) u124 124),(R (R (R Z1442 u84 84) u91 91) u124 124)⟩,⟨(R (R Z2347 u105 105) u125 125),Z7592,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3741⟩,⟨⟨Z754,(R Z6761 u68 68),Z754,Z754⟩,⟨Z1713,Z7168,Z1713,Z1713⟩,⟨(R (R Z2740 u54 54) u61 61),Z7734,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4243 u56 56)⟩⟩,⟨⟨⟨Z265,(R (R (R Z4724 u56 56) u60 60) u124 124),Z265,Z265⟩,⟨Z1046,(R Z6858 u68 68),Z1046,Z1046⟩,⟨Z1931,Z7353,Z1931,Z1931⟩,Z3385⟩,⟨⟨Z440,(R (R (R (R Z5506 u56 56) u60 60) u91 91) u124 124),Z440,Z440⟩,⟨(R u71 Z1175 71),Z6957,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2089 57),Z7506,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3611⟩,⟨⟨Z653,(R (R (R Z5860 u56 56) u60 60) u124 124),Z653,Z653⟩,⟨(R u126 Z1533 126),Z7075,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u64 (R u48 Z2462 48) 64),Z7614,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩,Z3801⟩,⟨⟨(R u1 Z823 1),(R Z6784 u68 68),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1759 u100 100),Z7202,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u126 Z2815 126),Z7755,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4350 u91 91) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4386 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z859 u89 89) u113 113),(R Z6789 u68 68),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R Z1764 u100 100),Z7207,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2838,Z7764,Z2838,Z2838⟩⟩,⟨⟨Z287,(R Z4981 u32 32),Z287,Z287⟩,⟨Z1058,(R Z6863 u68 68),Z1058,Z1058⟩,⟨(R (R Z1950 u46 46) u54 54),Z7360,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3413⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5557 u60 60) u107 107) u124 124),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1210,Z6964,Z1210,Z1210⟩,⟨Z2136,Z7514,Z2136,Z2136⟩,Z3641⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z6714 u68 68),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1542 126),Z7088,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u64 (R u48 Z2474 48) 64),Z7622,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4500 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z913 u84 84),(R Z6808 u68 68),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1822,Z7246,Z1822,Z1822⟩,⟨Z2914,Z7813,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z317 7),(R Z5237 u32 32),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6880 u68 68),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1969,Z7413,Z1969,Z1969⟩,Z3454⟩,⟨⟨Z509,(R (R (R (R Z5623 u32 32) u60 60) u107 107) u124 124),Z509,Z509⟩,⟨(R u57 Z1245 57),Z6989,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2196,Z7548,Z2196,Z2196⟩,Z3674⟩,⟨⟨Z699,(R Z6731 u68 68),Z699,Z699⟩,⟨(R u127 Z1589 127),Z7120,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2607 u113 113) u122 122),Z7671,(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4583 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z969 u91 91) u115 115),(R Z6827 u68 68),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1838,Z7276,Z1838,Z1838⟩,⟨(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128),Z7842,(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z334,(R Z5342 u32 32),Z334,Z334⟩,⟨Z1121,Z6897,Z1121,Z1121⟩,⟨(R u7 Z1996 7),Z7448,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3522⟩,⟨⟨(R u76 Z591 76),(R (R (R Z5703 u60 60) u100 100) u124 124),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1344,Z7017,Z1344,Z1344⟩,⟨(R (R Z2318 u46 46) u61 61),Z7580,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3718⟩,⟨⟨(R u7 Z725 7),(R Z6749 u68 68),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1656 u128 128),Z7150,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u20 Z2670 20),Z7711,(R u20 Z2670 20),(R u20 Z2670 20)⟩,(R Z4111 u56 56)⟩⟩,⟨⟨⟨Z194,(R (R Z4687 u60 60) u124 124),Z194,Z194⟩,⟨(R u20 Z986 20),(R Z6845 u68 68),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1909,Z7309,Z1909,Z1909⟩,Z3353⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5429 u60 60) u91 91) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1148 7),Z6932,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u48 Z2048 48),Z7491,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3574⟩,⟨⟨Z632,(R (R (R Z5794 u60 60) u107 107) u124 124),Z632,Z632⟩,⟨(R (R Z1472 u30 30) u61 61),Z7054,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2393 126),Z7598,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3763⟩,⟨⟨(R u76 Z785 76),(R Z6769 u68 68),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1726,Z7176,Z1726,Z1726⟩,⟨(R (R Z2767 u113 113) u125 125),Z7743,(R (R Z2767 u113 113) u125 125),(R (R Z2767 u113 113) u125 125)⟩,Z4271⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4414 u60 60) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z875 20),(R Z6793 u68 68),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1773,Z7217,Z1773,Z1773⟩,⟨(R Z2851 u63 63),Z7768,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z295,(R (R Z5019 u60 60) u124 124),Z295,Z295⟩,⟨Z1070,(R Z6867 u68 68),Z1070,Z1070⟩,⟨Z1954,Z7378,Z1954,Z1954⟩,Z3422⟩,⟨⟨Z472,(R (R Z5582 u60 60) u124 124),Z472,Z472⟩,⟨Z1223,Z6968,Z1223,Z1223⟩,⟨(R (R Z2161 u46 46) u58 58),Z7518,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3647⟩,⟨⟨Z680,(R Z6718 u68 68),Z680,Z680⟩,⟨Z1547,Z7097,Z1547,Z1547⟩,⟨(R u57 Z2518 57),Z7627,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4518 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z918 20),(R Z6812 u68 68),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z1826,Z7256,Z1826,Z1826⟩,⟨Z2923,Z7819,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5256 u60 60) u100 100) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1105,Z6885,Z1105,Z1105⟩,⟨Z1974,Z7419,Z1974,Z1974⟩,Z3469⟩,⟨⟨(R Z518 u12 12),(R (R Z5643 u32 32) u115 115),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6994,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2210 u59 59),Z7559,(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3689⟩,⟨⟨Z703,(R Z6735 u68 68),Z703,Z703⟩,⟨Z1633,Z7126,Z1633,Z1633⟩,⟨Z2619,Z7683,Z2619,Z2619⟩,(R Z3915 u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4610 u56 56) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z974 20),(R Z6832 u68 68),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1877,Z7283,Z1877,Z1877⟩,⟨(R u127 Z3257 127),Z7851,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5361 u60 60) u100 100) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1126,Z6907,Z1126,Z1126⟩,⟨(R u71 Z2012 71),Z7463,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3528⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R (R Z5730 u60 60) u124 124),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1355,Z7025,Z1355,Z1355⟩,⟨Z2325,Z7584,Z2325,Z2325⟩,Z3725⟩,⟨⟨(R u71 Z740 71),(R Z6753 u68 68),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1663 1),Z7155,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2714 u84 84) u115 115) u124 124),Z7716,(R (R (R Z2714 u84 84) u115 115) u124 124),(R (R (R Z2714 u84 84) u115 115) u124 124)⟩,Z4191⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4703 u60 60) u115 115) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z990 20),(R Z6849 u68 68),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1920,Z7326,Z1920,Z1920⟩,Z3373⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5462 u60 60) u91 91) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1163 71),Z6939,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2077 u100 100) u112 112),Z7495,(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,Z3593⟩,⟨⟨Z644,(R (R (R (R Z5814 u56 56) u60 60) u107 107) u124 124),Z644,Z644⟩,⟨Z1487,Z7061,Z1487,Z1487⟩,⟨(R u48 Z2402 48),Z7606,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3780⟩,⟨⟨(R u76 Z796 76),(R Z6774 u68 68),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1734,Z7181,Z1734,Z1734⟩,⟨(R u126 Z2800 126),Z7748,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R (R Z4305 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4434 u32 32) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,(R Z6799 u68 68),Z882,Z882⟩,⟨Z1791,Z7223,Z1791,Z1791⟩,⟨(R u127 Z2859 127),Z7792,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z5049 u60 60) u115 115) u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1075,(R Z6872 u68 68),Z1075,Z1075⟩,⟨Z1959,Z7393,Z1959,Z1959⟩,Z3428⟩,⟨⟨(R u76 Z479 76),(R Z5598 u32 32),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1230 u84 84),Z6976,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2177,Z7524,Z2177,Z2177⟩,Z3661⟩,⟨⟨Z684,(R Z6723 u68 68),Z684,Z684⟩,⟨(R Z1574 u32 32),Z7102,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2576,Z7637,Z2576,Z2576⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4542 u56 56),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z926 20),(R Z6816 u68 68),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1830,Z7266,Z1830,Z1830⟩,⟨(R Z2929 u128 128),Z7825,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5290 u60 60) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1109,Z6889,Z1109,Z1109⟩,⟨(R u7 Z1981 7),Z7434,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3500⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5661 u60 60) u100 100) u124 124),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1325,Z6999,Z1325,Z1325⟩,⟨Z2244,Z7567,Z2244,Z2244⟩,Z3696⟩,⟨⟨(R u7 Z710 7),(R Z6741 u68 68),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1638,Z7131,Z1638,Z1638⟩,⟨Z2632,Z7692,Z2632,Z2632⟩,(R Z3955 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4639 u56 56),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z978 20),(R Z6837 u68 68),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1895,Z7294,Z1895,Z1895⟩,Z3321⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5388 u60 60) u107 107) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),Z6918,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),Z7471,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3534⟩,⟨⟨Z602,(R (R (R Z5750 u56 56) u60 60) u124 124),Z602,Z602⟩,⟨Z1394,Z7029,Z1394,Z1394⟩,⟨(R (R Z2344 u105 105) u125 125),Z7589,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,Z3737⟩,⟨⟨(R u71 Z748 71),(R Z6758 u68 68),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),Z7163,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u124 124),Z7725,(R (R (R Z2718 u84 84) u100 100) u124 124),(R (R (R Z2718 u84 84) u100 100) u124 124)⟩,(R Z4236 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4721 u56 56) u60 60) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1038,(R Z6855 u68 68),Z1038,Z1038⟩,⟨Z1924,Z7339,Z1924,Z1924⟩,Z3380⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5497 u60 60) u91 91) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),Z6947,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2081 u100 100) u112 112),Z7499,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,Z3606⟩,⟨⟨Z650,(R (R (R Z5835 u56 56) u60 60) u124 124),Z650,Z650⟩,⟨(R (R Z1498 u89 89) u125 125),Z7069,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R (R Z2449 u107 107) u112 112),Z7611,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3786⟩,⟨⟨Z811,(R Z6781 u68 68),Z811,Z811⟩,⟨Z1755,Z7195,Z1755,Z1755⟩,⟨(R u126 Z2809 126),Z7752,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4330 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4464 u32 32) u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,(R Z6803 u68 68),Z908,Z908⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),Z7240,(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,⟨(R Z2874 u115 115),Z7801,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u7 Z309 7),Z5204,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1082,(R Z6876 u68 68),Z1082,Z1082⟩,⟨Z1963,Z7404,Z1963,Z1963⟩,Z3445⟩,⟨⟨Z485,(R Z5611 u32 32),Z485,Z485⟩,⟨(R Z1234 u84 84),Z6984,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R Z2186 u105 105) u122 122),Z7528,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,Z3668⟩,⟨⟨Z692,(R Z6727 u68 68),Z692,Z692⟩,⟨Z1581,Z7107,Z1581,Z1581⟩,⟨(R (R Z2586 u54 54) u58 58),Z7654,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4548 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z6822 u68 68),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1834,Z7272,Z1834,Z1834⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),Z7830,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5310 u56 56) u60 60) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1115,Z6893,Z1115,Z1115⟩,⟨(R u7 Z1990 7),Z7442,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3512⟩,⟨⟨(R u76 Z582 76),(R (R (R (R Z5678 u60 60) u100 100) u107 107) u124 124),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1337 u89 89) u122 122),Z7011,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨(R (R (R (R Z2289 u100 100) u107 107) u112 112) u124 124),Z7574,(R (R (R (R Z2289 u100 100) u107 107) u112 112) u124 124),(R (R (R (R Z2289 u100 100) u107 107) u112 112) u124 124)⟩,Z3712⟩,⟨⟨(R u7 Z719 7),(R Z6745 u68 68),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1646,Z7136,Z1646,Z1646⟩,⟨(R Z2638 u59 59),Z7706,(R Z2638 u59 59),(R Z2638 u59 59)⟩,(R Z4064 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4676 u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z982 20),(R Z6841 u68 68),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1902,Z7302,Z1902,Z1902⟩,Z3328⟩,⟨⟨(R u71 Z363 71),(R Z5408 u115 115),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),Z6925,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2024,Z7483,Z2024,Z2024⟩,Z3568⟩,⟨⟨Z621,(R (R Z5777 u60 60) u124 124),Z621,Z621⟩,⟨Z1447,Z7040,Z1447,Z1447⟩,⟨(R u126 Z2380 126),Z7593,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3754⟩,⟨⟨Z758,(R Z6762 u68 68),Z758,Z758⟩,⟨Z1714,Z7172,Z1714,Z1714⟩,⟨(R (R Z2741 u54 54) u61 61),Z7737,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4247 u60 60) u124 124)⟩⟩,⟨⟨⟨Z267,(R (R Z4935 u60 60) u124 124),Z267,Z267⟩,⟨Z1049,(R Z6859 u68 68),Z1049,Z1049⟩,⟨Z1937,Z7355,Z1937,Z1937⟩,Z3386⟩,⟨⟨Z446,(R (R (R Z5519 u32 32) u60 60) u124 124),Z446,Z446⟩,⟨Z1177,Z6959,Z1177,Z1177⟩,⟨(R u57 Z2095 57),Z7507,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3613⟩,⟨⟨Z654,(R (R (R Z5864 u60 60) u115 115) u124 124),Z654,Z654⟩,⟨(R u126 Z1535 126),Z7077,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u48 Z2463 48),Z7615,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3803⟩,⟨⟨(R u1 Z830 1),(R Z6785 u68 68),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1760 u100 100),Z7203,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 Z2816 126),Z7757,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4359 u56 56) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4408,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,(R Z6790 u68 68),Z864,Z864⟩,⟨Z1765,Z7210,Z1765,Z1765⟩,⟨(R Z2848 u56 56),Z7765,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z289,(R (R (R Z4989 u32 32) u60 60) u124 124),Z289,Z289⟩,⟨Z1060,(R Z6864 u68 68),Z1060,Z1060⟩,⟨Z1951,Z7370,Z1951,Z1951⟩,Z3415⟩,⟨⟨(R Z464 u12 12),(R (R Z5564 u60 60) u124 124),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1212,Z6965,Z1212,Z1212⟩,⟨Z2151,Z7515,Z2151,Z2151⟩,Z3642⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z6715 u68 68),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),Z7090,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u48 (R Z2476 u46 46) 48),Z7623,(R u48 (R Z2476 u46 46) 48),(R u48 (R Z2476 u46 46) 48)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4503 u56 56) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z914 u84 84),(R Z6809 u68 68),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1823,Z7250,Z1823,Z1823⟩,⟨Z2916,Z7814,Z2916,Z2916⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5238 u32 32) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z6881 u68 68),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1971,Z7415,Z1971,Z1971⟩,Z3455⟩,⟨⟨Z512,(R (R (R Z5630 u32 32) u60 60) u124 124),Z512,Z512⟩,⟨(R u57 Z1248 57),Z6990,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,Z7550,Z2198,Z2198⟩,Z3675⟩,⟨⟨Z700,(R Z6732 u68 68),Z700,Z700⟩,⟨(R u127 Z1594 127),Z7121,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2608 u113 113) u122 122),Z7673,(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4584 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z971 20),(R Z6829 u68 68),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1839,Z7277,Z1839,Z1839⟩,⟨(R u127 (R u123 Z3254 123) 127),Z7844,(R u127 (R u123 Z3254 123) 127),(R u127 (R u123 Z3254 123) 127)⟩⟩,⟨⟨(R u7 Z335 7),(R Z5346 u32 32),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1123,Z6898,Z1123,Z1123⟩,⟨(R u7 Z1997 7),Z7451,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3524⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R (R (R Z5705 u56 56) u60 60) u100 100) u124 124),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1346,Z7018,Z1346,Z1346⟩,⟨(R (R Z2319 u46 46) u61 61),Z7581,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3719⟩,⟨⟨(R u71 Z733 71),(R Z6750 u68 68),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1657 u128 128),Z7152,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u20 Z2676 20),Z7713,(R u20 Z2676 20),(R u20 Z2676 20)⟩,(R (R Z4114 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4688 u60 60) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z987 20),(R Z6846 u68 68),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1911,Z7322,Z1911,Z1911⟩,Z3355⟩,⟨⟨(R Z386 u68 68),(R (R Z5433 u32 32) u91 91),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u7 Z1149 7),Z6933,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2053 u56 56),Z7492,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3579⟩,⟨⟨Z635,(R (R (R Z5805 u60 60) u107 107) u124 124),Z635,Z635⟩,⟨Z1475,Z7055,Z1475,Z1475⟩,⟨(R u126 Z2394 126),Z7601,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3775⟩,⟨⟨Z787,(R Z6771 u68 68),Z787,Z787⟩,⟨Z1729,Z7178,Z1729,Z1729⟩,⟨(R Z2769 u125 125),Z7744,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z4291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4415 u60 60) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z877 20),(R Z6794 u68 68),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1787,Z7219,Z1787,Z1787⟩,⟨(R u127 Z2853 127),Z7772,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z296,(R (R (R Z5027 u60 60) u107 107) u124 124),Z296,Z296⟩,⟨Z1072,(R Z6868 u68 68),Z1072,Z1072⟩,⟨Z1955,Z7379,Z1955,Z1955⟩,Z3424⟩,⟨⟨Z476,(R (R (R Z5584 u56 56) u60 60) u124 124),Z476,Z476⟩,⟨Z1224,Z6969,Z1224,Z1224⟩,⟨(R (R Z2162 u46 46) u58 58),Z7520,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3649⟩,⟨⟨Z681,(R Z6719 u68 68),Z681,Z681⟩,⟨Z1553,Z7099,Z1553,Z1553⟩,⟨(R u57 Z2521 57),Z7628,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4531,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z919 20),(R Z6813 u68 68),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1827,Z7258,Z1827,Z1827⟩,⟨(R Z2925 u128 128),Z7821,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5266 u60 60) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1106,Z6886,Z1106,Z1106⟩,⟨Z1975,Z7421,Z1975,Z1975⟩,Z3470⟩,⟨⟨Z519,(R (R (R (R Z5645 u32 32) u60 60) u115 115) u124 124),Z519,Z519⟩,⟨(R (R Z1311 u30 30) u58 58),Z6995,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2212 u59 59),Z7562,(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3690⟩,⟨⟨Z704,(R Z6737 u68 68),Z704,Z704⟩,⟨Z1634,Z7127,Z1634,Z1634⟩,⟨Z2620,Z7689,Z2620,Z2620⟩,(R Z3923 u32 32)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4614 u60 60) u107 107) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z975 20),(R Z6833 u68 68),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1879,Z7285,Z1879,Z1879⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z339 7),Z5369,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1127,Z6909,Z1127,Z1127⟩,⟨(R u71 Z2013 71),Z7466,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3530⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R (R Z5741 u60 60) u124 124),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1358,Z7026,Z1358,Z1358⟩,⟨Z2330,Z7586,Z2330,Z2330⟩,Z3729⟩,⟨⟨(R u71 Z742 71),(R Z6754 u68 68),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),Z7156,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u115 115),Z7718,(R (R (R Z2715 u84 84) u100 100) u115 115),(R (R (R Z2715 u84 84) u100 100) u115 115)⟩,(R Z4208 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4704 u60 60) u115 115) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z992 20),(R Z6850 u68 68),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1921,Z7332,Z1921,Z1921⟩,Z3375⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5471 u60 60) u91 91) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1165 71),Z6941,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2078 u100 100) u112 112),Z7496,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3594⟩,⟨⟨Z646,(R (R Z5826 u60 60) u124 124),Z646,Z646⟩,⟨(R (R Z1495 u89 89) u125 125),Z7063,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨(R Z2427 u63 63),Z7607,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3782⟩,⟨⟨Z798,(R Z6775 u68 68),Z798,Z798⟩,⟨Z1735,Z7183,Z1735,Z1735⟩,⟨(R u126 Z2803 126),Z7749,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R (R Z4306 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4450 u32 32) u115 115),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,(R Z6800 u68 68),Z897,Z897⟩,⟨(R (R Z1813 u100 100) u107 107),Z7225,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u127 Z2860 127),Z7798,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z5052 u60 60) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,(R Z6873 u68 68),Z1076,Z1076⟩,⟨Z1960,Z7398,Z1960,Z1960⟩,Z3430⟩,⟨⟨(R u76 Z480 76),(R Z5604 u32 32),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1231 u84 84),Z6977,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2180,Z7525,Z2180,Z2180⟩,Z3663⟩,⟨⟨Z685,(R Z6724 u68 68),Z685,Z685⟩,⟨(R (R Z1577 u32 32) u63 63),Z7103,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7646,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4543 u56 56),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z928,(R Z6817 u68 68),Z928,Z928⟩,⟨Z1831,Z7267,Z1831,Z1831⟩,⟨(R Z2930 u128 128),Z7826,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5301 u60 60) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1110,Z6890,Z1110,Z1110⟩,⟨(R u7 Z1984 7),Z7436,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3501⟩,⟨⟨(R u76 Z576 76),(R Z5668 u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1326,Z7003,Z1326,Z1326⟩,⟨(R u48 Z2247 48),Z7568,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3707⟩,⟨⟨(R u7 Z713 7),(R Z6742 u68 68),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,Z7132,Z1640,Z1640⟩,⟨(R Z2634 u59 59),Z7693,(R Z2634 u59 59),(R Z2634 u59 59)⟩,(R Z3963 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4642 u60 60) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z979 20),(R Z6838 u68 68),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1897,Z7298,Z1897,Z1897⟩,Z3323⟩,⟨⟨(R u7 Z343 7),(R (R Z5395 u60 60) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1135 7),Z6919,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2021 71),Z7472,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3563⟩,⟨⟨Z605,(R Z5757 u107 107),Z605,Z605⟩,⟨(R u20 Z1396 20),Z7031,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R Z2345 u125 125),Z7590,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3738⟩,⟨⟨(R u71 Z749 71),(R Z6759 u68 68),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1698 65),Z7165,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2719,Z7727,Z2719,Z2719⟩,Z4238⟩⟩,⟨⟨⟨Z247,(R (R (R Z4722 u56 56) u60 60) u124 124),Z247,Z247⟩,⟨Z1041,(R Z6856 u68 68),Z1041,Z1041⟩,⟨Z1925,Z7345,Z1925,Z1925⟩,Z3382⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z5501 u60 60) u91 91) u115 115) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),Z6948,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2082 u100 100) u112 112),Z7500,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,Z3609⟩,⟨⟨Z651,(R (R (R Z5855 u60 60) u115 115) u124 124),Z651,Z651⟩,⟨(R (R Z1499 u89 89) u125 125),Z7071,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u48 Z2459 48),Z7612,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3787⟩,⟨⟨(R u1 Z814 1),(R Z6782 u68 68),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,Z7197,Z1756,Z1756⟩,⟨(R u126 Z2812 126),Z7753,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4332 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4478 u100 100) u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z910,(R Z6804 u68 68),Z910,Z910⟩,⟨Z1819,Z7241,Z1819,Z1819⟩,⟨Z2908,Z7806,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z5206 u60 60) u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1088,(R Z6877 u68 68),Z1088,Z1088⟩,⟨Z1965,Z7406,Z1965,Z1965⟩,Z3446⟩,⟨⟨Z486,(R (R Z5612 u32 32) u115 115),Z486,Z486⟩,⟨(R u57 Z1239 57),Z6985,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2187 u105 105) u122 122),Z7529,(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,Z3670⟩,⟨⟨Z693,(R Z6728 u68 68),Z693,Z693⟩,⟨Z1582,Z7108,Z1582,Z1582⟩,⟨Z2598,Z7659,Z2598,Z2598⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4554 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z966 u84 84) u115 115),(R Z6823 u68 68),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z1835,Z7273,Z1835,Z1835⟩,⟨(R u126 Z3207 126),Z7832,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5325 u60 60) u91 91) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1116,Z6894,Z1116,Z1116⟩,⟨(R u7 Z1992 7),Z7444,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3517⟩,⟨⟨(R u76 Z584 76),(R (R (R Z5685 u60 60) u100 100) u124 124),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1338 u89 89) u122 122),Z7012,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨Z2295,Z7576,Z2295,Z2295⟩,Z3713⟩,⟨⟨(R u7 Z720 7),(R Z6746 u68 68),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1649,Z7145,Z1649,Z1649⟩,⟨(R Z2639 u59 59),Z7707,(R Z2639 u59 59),(R Z2639 u59 59)⟩,Z4082⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4679,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z983 20),(R Z6842 u68 68),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1903,Z7303,Z1903,Z1903⟩,Z3339⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5410 u60 60) u115 115) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1143 7),Z6926,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,Z7484,Z2030,Z2030⟩,Z3569⟩,⟨⟨Z625,(R (R (R Z5781 u60 60) u115 115) u124 124),Z625,Z625⟩,⟨Z1461,Z7046,Z1461,Z1461⟩,⟨(R u126 Z2382 126),Z7594,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3756⟩,⟨⟨(R u48 Z762 48),(R Z6763 u68 68),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1720,Z7173,Z1720,Z1720⟩,⟨(R (R Z2744 u54 54) u61 61),Z7739,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4248 u60 60) u124 124)⟩⟩,⟨⟨⟨Z268,(R (R Z4950 u60 60) u124 124),Z268,Z268⟩,⟨Z1051,(R Z6860 u68 68),Z1051,Z1051⟩,⟨(R (R Z1945 u46 46) u54 54),Z7356,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3388⟩,⟨⟨Z450,(R (R (R Z5530 u60 60) u100 100) u124 124),Z450,Z450⟩,⟨Z1182,Z6960,Z1182,Z1182⟩,⟨(R u57 Z2097 57),Z7508,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3620⟩,⟨⟨Z657,(R (R (R (R Z5866 u56 56) u60 60) u115 115) u124 124),Z657,Z657⟩,⟨(R u126 Z1536 126),Z7078,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u64 (R u48 Z2464 48) 64),Z7616,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩,Z3805⟩,⟨⟨(R u65 Z840 65),(R Z6786 u68 68),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1761 u100 100),Z7204,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 Z2818 126),Z7758,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R (R Z4362 u60 60) u91 91) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31104 ok31104)
