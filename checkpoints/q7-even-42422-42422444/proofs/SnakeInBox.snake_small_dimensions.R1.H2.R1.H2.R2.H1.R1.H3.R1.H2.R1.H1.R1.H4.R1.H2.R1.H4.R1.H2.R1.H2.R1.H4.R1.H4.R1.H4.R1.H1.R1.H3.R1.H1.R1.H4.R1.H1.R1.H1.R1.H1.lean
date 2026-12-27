import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s30791 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774704900767711243) (lf 57349) (lf 57349)) (node (lf 1318945) (lf 1080980466318344216) (lf 1318945) (lf 1318945)) (node (lf 8412670172896167502018) (lf 1035930175722225722) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1974385) (lf 7305676339897124077576) (lf 1974385) (lf 1974385))) (node (node (lf 9740061028098951421958) (lf 9328656436) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 57727649128485) (lf 8855401011470265925660) (lf 57727649128485) (lf 57727649128485)) (node (lf 1062970472097415308) (lf 1117021358502264896) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 3195149) (lf 7231952416195958210572) (lf 3195149) (lf 3195149))) (node (node (lf 9731940489) (lf 112163608944716) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446953) (lf 954857684640104492) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526426865689) (lf 8486529212276024311894) (lf 66526426865689) (lf 66526426865689)) (node (lf 3506485) (lf 7453376399873705295892) (lf 3506485) (lf 3506485))) (node (node (lf 48930482233365) (lf 1117024658043895920) (lf 48930482233365) (lf 48930482233365)) (node (lf 16644513974) (lf 125357748158516) (lf 16644513974) (lf 16644513974)) (node (lf 13134550210374361710628) (lf 134703328591940) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3514795) (lf 747687705076613156) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335429) (lf 1035913685531148316) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 109961632088092) (lf 15235063971) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 9150548933142830039098) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2007219) (lf 891787499989942280) (lf 2007219) (lf 2007219))) (node (node (lf 1155085) (lf 136348770959412) (lf 1155085) (lf 1155085)) (node (lf 129205167022243) (lf 100059182432296) (lf 129205167022243) (lf 129205167022243)) (node (lf 5839167571) (lf 981902379933450326) (lf 5839167571) (lf 5839167571)) (node (lf 3211543) (lf 675621314945531924) (lf 3211543) (lf 3211543))) (node (node (lf 12013723795) (lf 136352864600075) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 981879282807078956) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224275530) (lf 9150666049822886068324) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195205) (lf 6789149499130388987926) (lf 3195205) (lf 3195205))) (node (node (lf 85232590831888008332066826) (lf 4295295000) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 102816351084699) (lf 1117012562409111604) (lf 102816351084699) (lf 102816351084699)) (node (lf 15503777959) (lf 5903624711100845686792) (lf 15503777959) (lf 15503777959)) (node (lf 3539307) (lf 792724800190939174) (lf 3539307) (lf 3539307)))) (node (node (node (lf 2483101701) (lf 116553870016523) (lf 2483101701) (lf 2483101701)) (node (lf 94569074278532) (lf 819740898383806492) (lf 94569074278532) (lf 94569074278532)) (node (lf 99739700883462732043010058) (lf 981896874993221696) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121032761) (lf 7969660049559096819724) (lf 8121032761) (lf 8121032761))) (node (node (lf 7527046286980976582794) (lf 1080966174479351866) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1351106279510409228) (lf 13422297128) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 46734814781461) (lf 1080990367828803686) (lf 46734814781461) (lf 46734814781461)) (node (lf 3490077) (lf 7453205263087864905748) (lf 3490077) (lf 3490077))) (node (node (lf 116558702747794) (lf 1117009263874179083) (lf 116558702747794) (lf 116558702747794)) (node (lf 101717107957911) (lf 8486466138791496826924) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832803997) (lf 1103472078591655956) (lf 14832803997) (lf 14832803997)) (node (lf 3457357) (lf 909809593470238742) (lf 3457357) (lf 3457357))) (node (node (lf 10477894764999764770828) (lf 125351036878872) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5033730115) (lf 981884780365217846) (lf 5033730115) (lf 5033730115)) (node (lf 199018786078794) (lf 7453160220494521352200) (lf 199018786078794) (lf 199018786078794)) (node (lf 3219847) (lf 7453313361573549899818) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 94567328645164) (lf 13221666949) (lf 13221666949)) (node (lf 126455045701766) (lf 1080949679992602652) (lf 126455045701766) (lf 126455045701766)) (node (lf 42336231399437) (lf 1053959967663112256) (lf 42336231399437) (lf 42336231399437)) (node (lf 3162371) (lf 6272613637970259607564) (lf 3162371) (lf 3162371))) (node (node (lf 1695883) (lf 119856096297024) (lf 1695883) (lf 1695883)) (node (lf 8707709976289488486564) (lf 136352864600104) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232775721031) (lf 9150621000632472748108) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195179) (lf 7453250299084138692628) (lf 3195179) (lf 3195179))) (node (node (lf 963857191810515078) (lf 1053967666459263076) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 66524816023607) (lf 1080966172666970164) (lf 66524816023607) (lf 66524816023607)) (node (lf 7181492323) (lf 1103490771363348516) (lf 7181492323) (lf 7181492323)) (node (lf 3211609) (lf 882790196339834906) (lf 3211609) (lf 3211609))) (node (node (lf 8117414157133615939724) (lf 136347495432216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11953940565911115702276) (lf 9150539923744552026166) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 16175177933) (lf 720650714149552136) (lf 16175177933) (lf 16175177933)) (node (lf 13422911512) (lf 909828286778523704) (lf 13422911512) (lf 13422911512))))) (node (node (node (node (lf 548869) (lf 819740897712504843) (lf 548869) (lf 548869)) (node (lf 10625612834976808796176) (lf 1053959967663112216) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8412670172895966150788) (lf 918844287629230138) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7583965233) (lf 7305703361494888349704) (lf 7583965233) (lf 7583965233))) (node (node (lf 109960357789828) (lf 116557292929076) (lf 109960357789828) (lf 109960357789828)) (node (lf 31339370061833) (lf 9150611967044938924060) (lf 31339370061833) (lf 31339370061833)) (node (lf 6376005711) (lf 981896882375311436) (lf 6376005711) (lf 6376005711)) (node (lf 3326221) (lf 828739304229896204) (lf 3326221) (lf 3326221))) (node (node (lf 11879456905) (lf 117661166649351) (lf 11879456905) (lf 11879456905)) (node (lf 11879678096) (lf 1116987273641361452) (lf 11879678096) (lf 11879678096)) (node (lf 14564384981) (lf 8855473100950141190230) (lf 14564384981) (lf 14564384981)) (node (lf 3522871) (lf 909808493958610964) (lf 3522871) (lf 3522871))) (node (node (lf 31338296188937) (lf 774704900767711256) (lf 31338296188937) (lf 31338296188937)) (node (lf 1531963) (lf 1026932871938015284) (lf 1531963) (lf 1531963)) (node (lf 130307497435301) (lf 5534653800828964536328) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457381) (lf 6789194542823244169252) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335431) (lf 94560953106443) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 774704902110019612) (lf 12013887651) (lf 12013887651)) (node (lf 119310502125765) (lf 9150666026733141884986) (lf 119310502125765) (lf 119310502125765)) (node (lf 134155586912434) (lf 5534689831825006821388) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 81000834017446539126980612) (lf 1080963975187660854) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633913990596238000266) (lf 119852807651368) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6107586579) (lf 1080981571735781462) (lf 6107586579) (lf 6107586579)) (node (lf 3326231) (lf 6272586620770541846548) (lf 3326231) (lf 3326231))) (node (node (lf 7748434236364146507923) (lf 1035940071326973963) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387139475112869924) (lf 1080958476085624876) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 120960977617098) (lf 1103483072902791176) (lf 120960977617098) (lf 120960977617098)) (node (lf 3162439) (lf 7453250300183650320406) (lf 3162439) (lf 3162439))) (node (node (lf 120409073885339) (lf 136347495235608) (lf 120409073885339) (lf 120409073885339)) (node (lf 12684992669) (lf 1117018059967332404) (lf 12684992669) (lf 12684992669)) (node (lf 57731273498665) (lf 7305577260705321746440) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391859) (lf 7453313359374526644262) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630618117) (lf 126452897726504) (lf 4630618117) (lf 4630618117)) (node (lf 1026915284114751620) (lf 9150404801462079504412) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410416455883) (lf 1080976068271767616) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905573990584) (lf 5903633720499123699724) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 385041) (lf 13422878784) (lf 385041) (lf 385041)) (node (lf 103915460059301) (lf 125351036977192) (lf 103915460059301) (lf 103915460059301)) (node (lf 1531270608053633044) (lf 1117024662405972080) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244321) (lf 6125057704176870785044) (lf 3244321) (lf 3244321))) (node (node (lf 1237015) (lf 1080981567373705302) (lf 1237015) (lf 1237015)) (node (lf 12282388647) (lf 9150566939844758159404) (lf 12282388647) (lf 12282388647)) (node (lf 1576312102422429726) (lf 1103483073842315286) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3211601) (lf 6051252716781923729434) (lf 3211601) (lf 3211601))) (node (node (lf 1279039888305586188) (lf 100059853537304) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161584323) (lf 1080963973643763766) (lf 14161584323) (lf 14161584323)) (node (lf 1630361895557480490) (lf 5903651732698609958920) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 136348770959367) (lf 7231952435987167510576) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 188423) (lf 1026915279751708683) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 963880281889751068) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495237412451287052) (lf 1035947767908483136) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3252619) (lf 7453205258689818394636) (lf 3252619) (lf 3252619))) (node (node (lf 927828394321723526) (lf 126450682822667) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 8707709976289488437388) (lf 1080981565829988392) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311441748119) (lf 9150548947436481200212) (lf 119311441748119) (lf 119311441748119)) (node (lf 3440941) (lf 7231952420594004721684) (lf 3440941) (lf 3440941))) (node (node (lf 18143619768341) (lf 1117018061242564708) (lf 18143619768341) (lf 18143619768341)) (node (lf 35737953542185) (lf 116553870213172) (lf 35737953542185) (lf 35737953542185)) (node (lf 15369789603) (lf 134701181108260) (lf 15369789603) (lf 15369789603)) (node (lf 3359067) (lf 747685506053357600) (lf 3359067) (lf 3359067))) (node (node (lf 2214846491) (lf 119860189937688) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311491) (lf 8855464076158700388406) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906480301) (lf 6789140484234552836104) (lf 15906480301) (lf 15906480301)) (node (lf 116557561364504) (lf 891820485338775620) (lf 116557561364504) (lf 116557561364504))))) (node (node (node (node (lf 548875) (lf 109961632866332) (lf 548875) (lf 548875)) (node (lf 88521290514576) (lf 1035953265466703896) (lf 88521290514576) (lf 88521290514576)) (node (lf 12027736546106338197510) (lf 1026930678686318650) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 974931) (lf 792708308187611144) (lf 974931) (lf 974931))) (node (node (lf 106507) (lf 125351036878859) (lf 106507) (lf 106507)) (node (lf 89464347826477860678582308) (lf 9150666010240467468316) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 13893198023) (lf 1117004871196672076) (lf 13893198023) (lf 13893198023)) (node (lf 3260687) (lf 5903633724897170210836) (lf 3260687) (lf 3260687))) (node (node (lf 1543675923) (lf 125357748158475) (lf 1543675923) (lf 1543675923)) (node (lf 16107577488) (lf 9150404810258172526636) (lf 16107577488) (lf 16107577488)) (node (lf 136903762043081) (lf 9150612001129799385178) (lf 136903762043081) (lf 136903762043081)) (node (lf 3473723) (lf 81370840547348) (lf 3473723) (lf 3473723))) (node (node (lf 84628054252200188107210772) (lf 918820090991050776) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 172627285327898) (lf 1035944469373550644) (lf 172627285327898) (lf 172627285327898)) (node (lf 9003074083391570215076) (lf 6272523563778688778248) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178857) (lf 828752496758816804) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1597579) (lf 102263909990440) (lf 1597579) (lf 1597579)) (node (lf 55528894275619) (lf 9150359765465805717532) (lf 55528894275619) (lf 55528894275619)) (node (lf 118760746303684) (lf 119860189937728) (lf 118760746303684) (lf 118760746303684)) (node (lf 8121147495) (lf 6124985642184786214924) (lf 8121147495) (lf 8121147495))) (node (node (lf 112710479126669) (lf 102258876825611) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055131661) (lf 136347495333928) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 1053962172994764890) (lf 14295916691) (lf 14295916691)) (node (lf 3162395) (lf 693635711844433940) (lf 3162395) (lf 3162395))) (node (node (lf 46732801155093) (lf 1117004867103031372) (lf 46732801155093) (lf 46732801155093)) (node (lf 1387139475112755220) (lf 1080973873275338796) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1810651) (lf 1103472078054785036) (lf 1810651) (lf 1810651)) (node (lf 3293511) (lf 7453313350578433622038) (lf 3293511) (lf 3293511))) (node (node (lf 8043492070650799079562) (lf 1035922479140667416) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1532063) (lf 1080992560946430004) (lf 1532063) (lf 1532063)) (node (lf 66528037642341) (lf 666607517949919240) (lf 66528037642341) (lf 66528037642341)) (node (lf 3539315) (lf 828753597881057318) (lf 3539315) (lf 3539315)))) (node (node (node (lf 9463472261) (lf 131948911853579) (lf 9463472261) (lf 9463472261)) (node (lf 56628540153895) (lf 9150422815860589019164) (lf 56628540153895) (lf 56628540153895)) (node (lf 8043708269824413548682) (lf 1026937269984591936) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007229) (lf 675616916899020812) (lf 2007229) (lf 2007229))) (node (node (lf 647199) (lf 112159514787904) (lf 647199) (lf 647199)) (node (lf 130303739125901) (lf 136347495432232) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307415701) (lf 8486466156383682871372) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162407) (lf 6494001592850987663380) (lf 3162407) (lf 3162407))) (node (node (lf 84023517438318590189256710) (lf 1035947767908483083) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 828762948696850582) (lf 9150638997438796218412) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1802456) (lf 1103472079396962336) (lf 1802456) (lf 1802456)) (node (lf 3342673) (lf 6789122479731647971354) (lf 3342673) (lf 3342673))) (node (node (lf 121506840682651) (lf 13422297112) (lf 121506840682651) (lf 121506840682651)) (node (lf 15235342531) (lf 1026930678417883190) (lf 15235342531) (lf 15235342531)) (node (lf 15772246187) (lf 7453178234893030866952) (lf 15772246187) (lf 15772246187)) (node (lf 9328459800) (lf 96764003336240) (lf 9328459800) (lf 9328459800)))) (node (node (node (lf 1237127) (lf 1080958477629521964) (lf 1237127) (lf 1237127)) (node (lf 31339370061863) (lf 1117002669220626460) (lf 31339370061863) (lf 31339370061863)) (node (lf 130305886871693) (lf 1035953265466703936) (lf 130305886871693) (lf 130305886871693)) (node (lf 3547567) (lf 7453223273088327909388) (lf 3547567) (lf 3547567))) (node (node (lf 3288473613) (lf 128652189450304) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 1035953265466703912) (lf 1450033) (lf 1450033)) (node (lf 118761685926038) (lf 9150611997831264501844) (lf 118761685926038) (lf 118761685926038)) (node (lf 3178801) (lf 7969822183543728963604) (lf 3178801) (lf 3178801))) (node (node (lf 18143619768329) (lf 1117019159478976523) (lf 18143619768329) (lf 18143619768329)) (node (lf 66524279119913) (lf 126450682822708) (lf 66524279119913) (lf 66524279119913)) (node (lf 15772442819) (lf 1103489673193881656) (lf 15772442819) (lf 15772442819)) (node (lf 3490139) (lf 7969822190140798730272) (lf 3490139) (lf 3490139))) (node (node (lf 6375596059) (lf 131954818023448) (lf 6375596059) (lf 6375596059)) (node (lf 112713432342661) (lf 9150639002936354357302) (lf 112713432342661) (lf 112713432342661)) (node (lf 16175161551) (lf 6494001586253917896712) (lf 16175161551) (lf 16175161551)) (node (lf 126453166161944) (lf 108858631127110) (lf 126453166161944) (lf 126453166161944))))) (node (node (node (node (lf 77978150488493595035746308) (lf 954848892238331932) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 1117019159478976536) (lf 2886000675) (lf 2886000675)) (node (lf 118211393167559) (lf 1117002671233892410) (lf 118211393167559) (lf 118211393167559)) (node (lf 679987) (lf 828737105206640648) (lf 679987) (lf 679987))) (node (node (lf 1155211) (lf 128649974415371) (lf 1155211) (lf 1155211)) (node (lf 90067113590792198824411146) (lf 918828887084204072) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396716465226540220432) (lf 1035944475950366804) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3195157) (lf 7231799298206673846292) (lf 3195157) (lf 3195157))) (node (node (lf 10403094675) (lf 128656283090955) (lf 10403094675) (lf 10403094675)) (node (lf 3557187619) (lf 109962706026540) (lf 3557187619) (lf 3557187619)) (node (lf 16711885001) (lf 9150666044325327929434) (lf 16711885001) (lf 16711885001)) (node (lf 3408193) (lf 7969714098252183502870) (lf 3408193) (lf 3408193))) (node (node (lf 32437673631771) (lf 1080949679992307736) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107355) (lf 1053959967663112244) (lf 12685107355) (lf 12685107355)) (node (lf 13208400238713586335814) (lf 7305541231908302716936) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3391851) (lf 6494019617145101828134) (lf 3391851) (lf 3391851)))) (node (node (node (lf 7158066364012550996100) (lf 13422878760) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 1026906483658752028) (lf 55528894341157) (lf 55528894341157)) (node (lf 118760746287240) (lf 131954818023488) (lf 118760746287240) (lf 118760746287240)) (node (lf 7986798647) (lf 7231790286609372577804) (lf 7986798647) (lf 7986798647))) (node (node (lf 112711552966797) (lf 981886979388424203) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351106279510458404) (lf 102258876825640) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698569923) (lf 1053967670552903780) (lf 14698569923) (lf 14698569923)) (node (lf 3326235) (lf 6272613642368306118676) (lf 3326235) (lf 3326235))) (node (node (lf 117108525670547) (lf 1035944471856726100) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512781245968695318) (lf 9150503889449974857772) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1810645) (lf 1103489670241091596) (lf 1810645) (lf 1810645)) (node (lf 3244363) (lf 828744801788035094) (lf 3244363) (lf 3244363))) (node (node (lf 18143888236565) (lf 102258474123288) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362477601) (lf 109963377115190) (lf 4362477601) (lf 4362477601)) (node (lf 13282160193960349040680) (lf 6272568599774962565128) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3449251) (lf 7305703380186586021930) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000375941) (lf 136348770959400) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952419553286) (lf 963856087936139292) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8634058124478159274122) (lf 1117009263874179136) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 134156258083004) (lf 7305604284502109274124) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 1187975) (lf 117656804573248) (lf 1187975) (lf 1187975)) (node (lf 130304007577741) (lf 125357748158504) (lf 130304007577741) (lf 130304007577741)) (node (lf 9002984002601856041108) (lf 8855464088253328293964) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3309863) (lf 747678908983590932) (lf 3309863) (lf 3309863))) (node (node (lf 118208171532435) (lf 1117012563684425818) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772813337) (lf 1080963973643681844) (lf 31339772813337) (lf 31339772813337)) (node (lf 14765719712) (lf 1103473179177041956) (lf 14765719712) (lf 14765719712)) (node (lf 3473749) (lf 6789149501329412243482) (lf 3473749) (lf 3473749))) (node (node (lf 121506840682637) (lf 125351036977176) (lf 121506840682637) (lf 121506840682637)) (node (lf 1613893) (lf 8633995060882726027318) (lf 1613893) (lf 1613893)) (node (lf 15906726117) (lf 6789122469836043321352) (lf 15906726117) (lf 15906726117)) (node (lf 102258473893899) (lf 7453376419664914595896) (lf 102258473893899) (lf 102258473893899)))) (node (node (node (lf 79790579942186610048679940) (lf 1116987273641295883) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57728185999399) (lf 8486457122796149047324) (lf 57728185999399) (lf 57728185999399)) (node (lf 990904631520952460) (lf 1053968763756265536) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3260681) (lf 7453250294686092181516) (lf 3260681) (lf 3260681))) (node (node (lf 5435957257) (lf 136348502523968) (lf 5435957257) (lf 5435957257)) (node (lf 62126769446959) (lf 1117019159478976552) (lf 62126769446959) (lf 62126769446959)) (node (lf 1777753) (lf 9150666041026793046100) (lf 1777753) (lf 1777753)) (node (lf 3375413) (lf 7453367392674450538516) (lf 3375413) (lf 3375413))) (node (node (lf 48929945346057) (lf 1080992562758418538) (lf 48929945346057) (lf 48929945346057)) (node (lf 66524816023577) (lf 112163608428596) (lf 66524816023577) (lf 66524816023577)) (node (lf 57731139264581) (lf 1103500668310323256) (lf 57731139264581) (lf 57731139264581)) (node (lf 3244383) (lf 87967910314016) (lf 3244383) (lf 3244383))) (node (node (lf 1319071) (lf 1117004865827602456) (lf 1319071) (lf 1319071)) (node (lf 125908377247941) (lf 954865381221597242) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772475599) (lf 747672311242735624) (lf 15772475599) (lf 15772475599)) (lf 136347495104523))))) (node (node (node (node (node (lf 90117) (lf 85770967089180) (lf 90117) (lf 90117)) (node (lf 35736342732825) (lf 1117009263874179096) (lf 35736342732825) (lf 35736342732825)) (node (lf 7822338331541218279556) (lf 1053944574500143162) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7584161873) (lf 7453250292487068925960) (lf 7584161873) (lf 7584161873))) (node (node (lf 79174032212100) (lf 13422878772) (lf 79174032212100) (lf 79174032212100)) (node (lf 31338833158153) (lf 9150548916650155622428) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695823) (lf 1117024657037197376) (lf 1695823) (lf 1695823)) (node (lf 3244301) (lf 7305739392490930634764) (lf 3244301) (lf 3244301))) (node (node (lf 10805715085) (lf 116561655423060) (lf 10805715085) (lf 10805715085)) (node (lf 91882494582086001678942224) (lf 1035922479140732972) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1549287205854937112) (lf 8855464093750886432854) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 3522869) (lf 891794095449096212) (lf 3522869) (lf 3522869))) (node (node (lf 31337759285257) (lf 1117024657037197323) (lf 31337759285257) (lf 31337759285257)) (node (lf 16644513974) (lf 128656283090996) (lf 16644513974) (lf 16644513974)) (node (lf 1603336999258325028) (lf 134703731245130) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375461) (lf 6789167521225479897124) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597573) (lf 1080949679992307723) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 1080949679992406044) (lf 11476983971) (lf 11476983971)) (node (lf 8486466154191170060422) (lf 9150611983537613340730) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859795) (lf 909801896888844296) (lf 1859795) (lf 1859795))) (node (node (lf 42334217805837) (lf 100064618348598) (lf 42334217805837) (lf 42334217805837)) (node (lf 837764100167843978) (lf 102258474123304) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6107603027) (lf 1026938376207237206) (lf 6107603027) (lf 6107603027)) (node (lf 3227927) (lf 5903651739295679725588) (lf 3227927) (lf 3227927))) (node (node (lf 14161207443) (lf 136352864755832) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 1026915279751872556) (lf 12550824099) (lf 12550824099)) (node (lf 1558297154224275482) (lf 9150639029324633423974) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227973) (lf 7969741119849947774998) (lf 3227973) (lf 3227973))) (node (node (lf 85232590957989897410068490) (lf 13422100504) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 846779546229620890) (lf 1035953265466703924) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 127008761233574) (lf 6124985639985762959368) (lf 127008761233574) (lf 127008761233574)) (node (lf 3285391) (lf 792724800862027814) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 116557561364520) (lf 4630585349) (lf 4630585349)) (node (lf 125355869642914) (lf 7527091322972686172188) (lf 125355869642914) (lf 125355869642914)) (node (lf 99740291179273090748661770) (lf 1026932871938015296) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13872496543862660726840) (lf 666609716973174796) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 7527046286980775231620) (lf 1116994971229945914) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390292645) (lf 116553870213160) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972254741) (lf 1117019164847833190) (lf 48933972254741) (lf 48933972254741)) (node (lf 3522845) (lf 720657309608706068) (lf 3522845) (lf 3522845))) (node (node (lf 116558232961156) (lf 1117009265149542484) (lf 116558232961156) (lf 116558232961156)) (node (lf 12416639143) (lf 8855401020266358947884) (lf 12416639143) (lf 12416639143)) (node (lf 14832738461) (lf 1103483073708097556) (lf 14832738461) (lf 14832738461)) (node (lf 3490125) (lf 909809595080851478) (lf 3490125) (lf 3490125))) (node (node (lf 1279039888305635348) (lf 126450682724376) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5033746499) (lf 1026920777310011446) (lf 5033746499) (lf 5033746499)) (node (lf 199018786078762) (lf 675614716265152520) (lf 199018786078762) (lf 199018786078762)) (node (lf 3416479) (lf 828755796904312874) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221798021) (lf 109962705862667) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981061849222) (lf 1116978477548437532) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388872717) (lf 1080981565829988416) (lf 44535388872717) (lf 44535388872717)) (node (lf 3187075) (lf 6493974566855176880140) (lf 3187075) (lf 3187075))) (node (node (lf 1302663) (lf 125351036977163) (lf 1302663) (lf 1302663)) (node (lf 8707655931444491223180) (lf 1117004865827602472) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232775720983) (lf 9150639015030982262860) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244331) (lf 6789194534027151147028) (lf 3244331) (lf 3244331))) (node (node (lf 963870385950048390) (lf 1080989262411497483) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 31339772715033) (lf 1116994970222805044) (lf 31339772715033) (lf 31339772715033)) (node (lf 15504023779) (lf 1103492970386636836) (lf 15504023779) (lf 15504023779)) (node (lf 3227993) (lf 6125057710773940551712) (lf 3227993) (lf 3227993))) (node (node (lf 8117414155484147122316) (lf 112163608428568) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 117111478853827) (lf 8855419040162426601526) (lf 117111478853827) (lf 117111478853827)) (node (lf 16175177901) (lf 6125057697579801018376) (lf 16175177901) (lf 16175177901)) (node (lf 112159514787864) (lf 101162049732664) (lf 112159514787864) (lf 112159514787864))))) (node (node (node (node (lf 548871) (lf 837755296490422283) (lf 548871) (lf 548871)) (node (lf 10625612834976808763408) (lf 1080981565829988376) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 8412670172896167501956) (lf 954873084648259642) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16175177905) (lf 7453277314084833198088) (lf 16175177905) (lf 16175177905))) (node (node (lf 109960827576454) (lf 116553870114827) (lf 109960827576454) (lf 109960827576454)) (node (lf 57728186064937) (lf 8634112140179386712092) (lf 57728186064937) (lf 57728186064937)) (node (lf 5302214727) (lf 1035940077903855692) (lf 5302214727) (lf 5302214727)) (node (lf 3162383) (lf 891789699013197836) (lf 3162383) (lf 3162383))) (node (node (lf 11879587985) (lf 117661167083606) (lf 11879587985) (lf 11879587985)) (node (lf 16107577516) (lf 819749694476828716) (lf 16107577516) (lf 16107577516)) (node (lf 119311441764553) (lf 9150621006130030886998) (lf 119311441764553) (lf 119311441764553)) (node (lf 3359035) (lf 909808495569223700) (lf 3359035) (lf 3359035))) (node (node (lf 48930482233353) (lf 85765396856856) (lf 48930482233353) (lf 48930482233353)) (node (lf 32439015923739) (lf 1053954470104891444) (lf 32439015923739) (lf 32439015923739)) (node (lf 1099008066820260036) (lf 5682227753418909384712) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3506533) (lf 7453277329477995986980) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597575) (lf 94567328481320) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 7527046286976412385308) (lf 15235113123) (lf 15235113123)) (node (lf 110514274869385) (lf 112163608428608) (lf 110514274869385) (lf 110514274869385)) (node (lf 2040053) (lf 5682263784414951669772) (lf 2040053) (lf 2040053))) (node (node (lf 81000834017453136398098442) (lf 1116992772206690358) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1053944578863022218) (lf 125351036878888) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14430150867) (lf 1117010368754810966) (lf 14430150867) (lf 14430150867)) (node (lf 3408153) (lf 6789095454835348815892) (lf 3408153) (lf 3408153))) (node (node (lf 1220629) (lf 1053954470104891403) (lf 1220629) (lf 1220629)) (node (lf 1387139475112869908) (lf 1116987273641459756) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 120960977617050) (lf 1103490769484300296) (lf 120960977617050) (lf 120960977617050)) (node (lf 3211591) (lf 6789194535126662774806) (lf 3211591) (lf 3211591))) (node (node (lf 120409073901723) (lf 94561490010136) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916332482716) (lf 1053968763756265524) (lf 103916332482716) (lf 103916332482716)) (node (lf 66528037642343) (lf 7453151213295266594824) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424627) (lf 828753596270444582) (lf 3424627) (lf 3424627)))) (node (node (node (lf 2483200005) (lf 126450682626059) (lf 2483200005) (lf 2483200005)) (node (lf 125355869642884) (lf 837755296893321244) (lf 125355869642884) (lf 125355869642884)) (node (lf 120410282221763) (lf 1117004865827602496) (lf 120410282221763) (lf 120410282221763)) (node (lf 136905573990584) (lf 7231799293808627335180) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 647185) (lf 13422297099) (lf 647185) (lf 647185)) (node (lf 95119232770189) (lf 126450682822696) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531272257522401300) (lf 8412670172889455689804) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3277089) (lf 6272631656766815633428) (lf 3277089) (lf 3277089))) (node (node (lf 30238650343447) (lf 1080981565829988363) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388631) (lf 8486529189186280128556) (lf 12282388631) (lf 12282388631)) (node (lf 1576312102153994270) (lf 1103472078994309146) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3244369) (lf 6125039693076896153626) (lf 3244369) (lf 3244369))) (node (node (lf 88521223397525) (lf 1116992771199516696) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 1116992771199598646) (lf 15235326147) (lf 15235326147)) (node (lf 15906726091) (lf 6125012661583527231496) (lf 15906726091) (lf 15906726091)) (node (lf 85770966892568) (lf 7453313364872084783152) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 319495) (lf 1026915282369413164) (lf 319495) (lf 319495)) (node (lf 31338833174565) (lf 1026930676673052700) (lf 31338833174565) (lf 31338833174565)) (node (lf 130305886871749) (lf 1053962166686400576) (lf 130305886871749) (lf 130305886871749)) (node (lf 3260675) (lf 720652913172807692) (lf 3260675) (lf 3260675))) (node (node (lf 1187857) (lf 126453166161984) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 1117010363385823272) (lf 3288719403) (lf 3288719403)) (node (lf 119311441649815) (lf 8855419056655101018196) (lf 119311441649815) (lf 119311441649815)) (node (lf 3457325) (lf 7305739396888977145876) (lf 3457325) (lf 3457325))) (node (node (lf 13745439023113) (lf 1053968763756265483) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953542169) (lf 117653516058676) (lf 35737953542169) (lf 35737953542169)) (node (lf 15772475619) (lf 1103483074916057126) (lf 15772475619) (lf 15772475619)) (node (lf 3391835) (lf 7453250305681208459296) (lf 3391835) (lf 3391835))) (node (node (lf 2214846487) (lf 125357748158488) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182403) (lf 9150611981338590085174) (lf 125908377182403) (lf 125908377182403)) (node (lf 8855504637150434525356) (lf 7305649318299359805448) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 119856096296984) (lf 909834883848290372) (lf 119856096296984) (lf 119856096296984))))) (node (node (node (node (lf 286739) (lf 109961632899100) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 1080989262411497496) (lf 1335331) (lf 1335331)) (node (lf 12027736550504854511622) (lf 1035937877941076026) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 974899) (lf 7305739390291907379208) (lf 974899) (lf 974899))) (node (node (lf 221195) (lf 125353654517812) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 94561490010152) (lf 1400875) (lf 1400875)) (node (lf 1695947) (lf 963886881912307796) (lf 1695947) (lf 1695947)) (node (lf 3293455) (lf 6124994653782087483412) (lf 3293455) (lf 3293455))) (node (node (lf 1812111379) (lf 125357748478052) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 900822191598682156) (lf 1466419) (lf 1466419)) (node (lf 14564368585) (lf 9150621008329054142554) (lf 14564368585) (lf 14564368585)) (node (lf 3506491) (lf 6051252714582900473878) (lf 3506491) (lf 3506491))) (node (node (lf 84628054252196339615170568) (lf 954848888546885656) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1414162721943142426) (lf 1080980466318344244) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1099008066820014244) (lf 6493884492663606050824) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3309929) (lf 828752498369429540) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1335443) (lf 9060220968) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 85766202359836) (lf 29140078370853) (lf 29140078370853)) (node (lf 110514207752328) (lf 125357748158528) (lf 110514207752328) (lf 110514207752328)) (node (lf 8121147479) (lf 6272559594774731063308) (lf 8121147479) (lf 8121147479))) (node (node (lf 112711552868493) (lf 102263910039610) (lf 112711552868493) (lf 112711552868493)) (node (lf 24741897609229) (lf 100059853537320) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698602707) (lf 1080983770759037018) (lf 14698602707) (lf 14698602707)) (node (lf 3195163) (lf 7969687075554907602964) (lf 3195163) (lf 3195163))) (node (node (lf 46732801187861) (lf 963886874261880843) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 1117002670294368300) (lf 1499191) (lf 1499191)) (node (lf 14832853205) (lf 1103473177566429196) (lf 14832853205) (lf 14832853205)) (node (lf 3342663) (lf 828744800177422358) (lf 3342663) (lf 3342663))) (node (node (lf 8043618172539944263818) (lf 1080958476085461016) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1499295) (lf 1117021358502264884) (lf 1499295) (lf 1499295)) (node (lf 62129454227497) (lf 666607518621007880) (lf 62129454227497) (lf 62129454227497)) (node (lf 3252619) (lf 891803992664358950) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000343173) (lf 131950724382760) (lf 10000343173) (lf 10000343173)) (node (lf 56628540203047) (lf 109961632284700) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634004080183119200394) (lf 1035944469373550656) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941725) (lf 6125012663782550487052) (lf 1941725) (lf 1941725))) (node (node (lf 647215) (lf 116557292929088) (lf 647215) (lf 647215)) (node (lf 103915728511141) (lf 112163608428584) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510330671253) (lf 9150548943038434689100) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211559) (lf 6789149498030877360148) (lf 3211559) (lf 3211559))) (node (node (lf 84023517546408279848181766) (lf 1080983764853276683) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1515577) (lf 9150666019036560490540) (lf 1515577) (lf 1515577)) (node (lf 14765719712) (lf 1103483074513403936) (lf 14765719712) (lf 14765719712)) (node (lf 3375445) (lf 7305631313796454940698) (lf 3375445) (lf 3375445))) (node (node (lf 86322065875085) (lf 112155286831128) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 1080973873946427446) (lf 14161633475) (lf 14161633475)) (node (lf 129207851638955) (lf 6051252706886319079432) (lf 129207851638955) (lf 129207851638955)) (node (lf 94560952975371) (lf 7453367412465659838520) (lf 94560952975371) (lf 94560952975371)))) (node (node (node (lf 1368199) (lf 1080958476085461003) (lf 1368199) (lf 1368199)) (node (lf 26940786663433) (lf 8633995046589074866204) (lf 26940786663433) (lf 26940786663433)) (node (lf 121509793800333) (lf 1053967664244621376) (lf 121509793800333) (lf 121509793800333)) (node (lf 3178761) (lf 738667311682322444) (lf 3178761) (lf 3178761))) (node (node (lf 5435957261) (lf 131950455947328) (lf 5435957261) (lf 5435957261)) (node (lf 26941189365801) (lf 1080989262411497512) (lf 26941189365801) (lf 26941189365801)) (node (lf 972895731106496662) (lf 9150621005030519259220) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3244337) (lf 828743701605318676) (lf 3244337) (lf 3244337))) (node (node (lf 31338296188951) (lf 1117019160754192486) (lf 31338296188951) (lf 31338296188951)) (node (lf 66524279119897) (lf 128649974513716) (lf 66524279119897) (lf 66524279119897)) (node (lf 15772442787) (lf 1103490772705525816) (lf 15772442787) (lf 15772442787)) (node (lf 3539291) (lf 828750299346173984) (lf 3539291) (lf 3539291))) (node (node (lf 6375596055) (lf 136352864600088) (lf 6375596055) (lf 6375596055)) (node (lf 125908377215173) (lf 9150666024534118629430) (lf 125908377215173) (lf 125908377215173)) (node (lf 1974503) (lf 6789149491433807593480) (lf 1974503) (lf 1974503)) (node (lf 128652189450264) (lf 111057654497354) (lf 128652189450264) (lf 128652189450264))))) (node (node (node (node (lf 1106053) (lf 981870486713761803) (lf 1106053) (lf 1106053)) (node (lf 11208532131) (lf 1117021358502264856) (lf 11208532131) (lf 11208532131)) (node (lf 127007486189767) (lf 9150503897146556252218) (lf 127007486189767) (lf 127007486189767)) (node (lf 1666396739890462770) (lf 7453367386077380771848) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1269899) (lf 131948911951883) (lf 1269899) (lf 1269899)) (node (lf 90068884478223274941366282) (lf 1026915279751708712) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396716465226540220432) (lf 1053958874459881556) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3227925) (lf 7305586274501646270484) (lf 3227925) (lf 3227925))) (node (node (lf 12013707411) (lf 131954818211952) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 918828887084367916) (lf 3959873587) (lf 3959873587)) (node (lf 1117012018962530504) (lf 8855473108646722584676) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3522881) (lf 720658410730946582) (lf 3522881) (lf 3522881))) (node (node (lf 50031738724379) (lf 1116978477548142616) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550824107) (lf 1080981565829988404) (lf 12550824107) (lf 12550824107)) (node (lf 15504007367) (lf 7453115184498247565320) (lf 15504007367) (lf 15504007367)) (node (lf 3441003) (lf 6789167522324991524902) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1089541) (lf 13422911528) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 1035913683047710748) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 136352864600128) (lf 1663051) (lf 1663051)) (node (lf 7986667575) (lf 7305577262904345001996) (lf 7986667575) (lf 7986667575))) (node (node (lf 6346382602072256233604) (lf 1026922978950807610) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068262641749675245580) (lf 109963645501480) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698569875) (lf 1080989268317175908) (lf 14698569875) (lf 14698569875)) (node (lf 3375389) (lf 6493974571253223391252) (lf 3375389) (lf 3375389))) (node (node (lf 117108525670533) (lf 1053958868151468043) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104703966975552176150) (lf 8634031084182186917932) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810637) (lf 134699570298892) (lf 1810637) (lf 1810637)) (node (lf 3342667) (lf 7453367393773962166294) (lf 3342667) (lf 3342667))) (node (node (lf 18143888236557) (lf 4295393304) (lf 18143888236557) (lf 18143888236557)) (node (lf 1441187618644951072) (lf 918834384642506806) (lf 1441187618644951072) (lf 1441187618644951072)) (node (lf 13282196222757368004648) (lf 6493929528659879837704) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3473785) (lf 792726999214194730) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11074117765) (lf 94561490010123) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 1026906483658850332) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 981902372551442496) (lf 1679437) (lf 1679437)) (node (lf 991345) (lf 7453178237092054122508) (lf 991345) (lf 991345))) (node (node (lf 1302673) (lf 117653516058635) (lf 1302673) (lf 1302673)) (node (lf 103915460010125) (lf 126457259802664) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002017000365523092) (lf 9150611993433217990732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326247) (lf 6494019607249497178132) (lf 3326247) (lf 3326247))) (node (node (lf 118209782145171) (lf 1035953265466703883) (lf 118209782145171) (lf 118209782145171)) (node (lf 66524279136309) (lf 1116992771199516724) (lf 66524279136309) (lf 66524279136309)) (node (lf 1859683) (lf 1103475378200330276) (lf 1859683) (lf 1859683)) (node (lf 3490133) (lf 7453250302382673575962) (lf 3490133) (lf 3490133))) (node (node (lf 6936696433977169445004) (lf 126450682822680) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 55531042086981) (lf 9150503894947532996662) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906726093) (lf 7305631303900850290696) (lf 15906726093) (lf 15906726093)) (node (lf 4295163915) (lf 891813888269008952) (lf 4295163915) (lf 4295163915)))) (node (node (node (lf 9739988966106397196292) (lf 1116987274916986924) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 57727112241161) (lf 8634031075386093895708) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062962225558880396) (lf 1080990361923141696) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3293449) (lf 765688909446594572) (lf 3293449) (lf 3293449))) (node (node (lf 3288604689) (lf 136347495432203) (lf 3288604689) (lf 3288604689)) (node (lf 35737416605737) (lf 1117021358502264872) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426882133) (lf 8486484176279750525014) (lf 66526426882133) (lf 66526426882133)) (node (lf 3391797) (lf 882786896194338836) (lf 3391797) (lf 3391797))) (node (node (lf 48932092846103) (lf 1117021359509012586) (lf 48932092846103) (lf 48932092846103)) (node (lf 66524279021593) (lf 116561655005236) (lf 66524279021593) (lf 66524279021593)) (node (lf 57731139018789) (lf 134702523203640) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277151) (lf 6494001601647080685604) (lf 3277151) (lf 3277151))) (node (node (lf 10671579287) (lf 963886874261880856) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289221) (lf 963872580610555962) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925327) (lf 747672311913824264) (lf 1925327) (lf 1925327)) (lf 136348770959384))))) (node (node (node (node (node (lf 155653) (lf 85765396856843) (lf 155653) (lf 155653)) (node (lf 87045020344130017658339344) (lf 981902372551442456) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8412634141899923931268) (lf 1080966172667019322) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584161841) (lf 765686709752250376) (lf 7584161841) (lf 7584161841))) (node (node (lf 900799099506311300) (lf 13422198795) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57728185999397) (lf 9150566931048665137180) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436465227) (lf 954875284611039308) (lf 5436465227) (lf 5436465227)) (node (lf 3260685) (lf 7453313345080875483148) (lf 3260685) (lf 3260685))) (node (node (lf 11879456909) (lf 116561655005195) (lf 11879456909) (lf 11879456909)) (node (lf 91882494649641645491159056) (lf 1053936877918650412) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1549304248486510616) (lf 9150611998930776129622) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 3359031) (lf 891794096388620308) (lf 3359031) (lf 3359031))) (node (node (lf 48929945329673) (lf 1117024658312331376) (lf 48929945329673) (lf 48929945329673)) (node (lf 16644513974) (lf 131954818023476) (lf 16644513974) (lf 16644513974)) (node (lf 1603338648727093284) (lf 16442523742) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3391845) (lf 7453250307880231714852) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1138823) (lf 1116978477548142603) (lf 1138823) (lf 1138823)) (node (lf 12013854883) (lf 1116978477548240924) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489772093574) (lf 9150620990736868098106) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859763) (lf 909801897828368392) (lf 1859763) (lf 1859763))) (node (node (lf 80999653353768227677749252) (lf 981884780365135883) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1053936882281627786) (lf 4295393320) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6107619411) (lf 1035945575461994582) (lf 6107619411) (lf 6107619411)) (node (lf 3277079) (lf 6051225691885624573972) (lf 3277079) (lf 3277079))) (node (node (lf 12013756563) (lf 1026932871938015243) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 1035922479140831276) (lf 12550824083) (lf 12550824083)) (node (lf 1558295504352788506) (lf 9150666050922397696102) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260741) (lf 747680008495218710) (lf 3260741) (lf 3260741))) (node (node (lf 102814874558611) (lf 125351036780568) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107373) (lf 1053967664244621364) (lf 12685107373) (lf 12685107373)) (node (lf 62129454243941) (lf 6493920521460625080328) (lf 62129454243941) (lf 62129454243941)) (node (lf 3482023) (lf 7231952430489609371686) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 125351036780555) (lf 1409392645) (lf 1409392645)) (node (lf 1026915284114751620) (lf 7822239228152575868956) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385855918090) (lf 1035940071326974016) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16712106200) (lf 666609717644263436) (lf 16712106200) (lf 16712106200))) (node (node (lf 139275) (lf 1116994970222805003) (lf 139275) (lf 139275)) (node (lf 103915728511147) (lf 117653516058664) (lf 103915728511147) (lf 103915728511147)) (node (lf 1531272257522516036) (lf 1080992566852059242) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3178785) (lf 7969714097152671875092) (lf 3178785) (lf 3178785))) (node (node (lf 954848892909928580) (lf 1035945568885194763) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416639127) (lf 9150548925446248644652) (lf 12416639127) (lf 12416639127)) (node (lf 1576312102422495310) (lf 1103489670777962516) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3539277) (lf 82470352060438) (lf 3539277) (lf 3539277))) (node (node (lf 1279039888305635340) (lf 131948911951896) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13356277955) (lf 1035927976698970166) (lf 13356277955) (lf 13356277955)) (node (lf 199018785882154) (lf 7969669054559328321544) (lf 199018785882154) (lf 199018785882154)) (node (lf 3383707) (lf 882798992432857130) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7231862348606289805445) (lf 918828887084204043) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 126456052375686) (lf 918844285615964188) (lf 126456052375686) (lf 126456052375686)) (node (lf 1495239061920104516) (lf 1117010363385823296) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3195139) (lf 6789122472035066576908) (lf 3195139) (lf 3195139))) (node (node (lf 1695879) (lf 125353654517824) (lf 1695879) (lf 1695879)) (node (lf 8707709976289488486540) (lf 1080980466318344232) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232641372183) (lf 9150666036628746534988) (lf 52232641372183) (lf 52232641372183)) (node (lf 3309867) (lf 7305703368091958116372) (lf 3309867) (lf 3309867))) (node (node (lf 963870386419851398) (lf 1117018060974129252) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 66524279136297) (lf 13422297140) (lf 66524279136297) (lf 66524279136297)) (node (lf 15772459235) (lf 134701180911652) (lf 15772459235) (lf 15772459235)) (node (lf 3277145) (lf 6494001599448057430048) (lf 3277145) (lf 3277145))) (node (node (lf 8117414157133615890572) (lf 116561655005208) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125907571876035) (lf 9150566945342316298294) (lf 125907571876035) (lf 125907571876035)) (node (lf 15906676941) (lf 6272631650169745866760) (lf 15906676941) (lf 15906676941)) (node (lf 116557292929048) (lf 972878681561825336) (lf 116557292929048) (lf 116557292929048))))) (node (node (node (node (lf 155659) (lf 85766202163211) (lf 155659) (lf 155659)) (node (lf 10805829789) (lf 1117010363385823256) (lf 10805829789) (lf 10805829789)) (node (lf 1630279) (lf 963880283903017018) (lf 1630279) (lf 1630279)) (node (lf 16175169712) (lf 7969786148149640167432) (lf 16175169712) (lf 16175169712))) (node (node (lf 109960827576452) (lf 116557561364532) (lf 109960827576452) (lf 109960827576452)) (node (lf 57727649128457) (lf 9150620974244193681436) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989323) (lf 1053954476413370444) (lf 6375989323) (lf 6375989323)) (node (lf 3211535) (lf 909804097522712588) (lf 3211535) (lf 3211535))) (node (node (lf 792721505079361672) (lf 119860190306394) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 131953275011216) (lf 7896026213243641315372) (lf 131953275011216) (lf 131953275011216)) (node (lf 14564384969) (lf 9150639020528540401750) (lf 14564384969) (lf 14564384969)) (node (lf 3391803) (lf 81370169344020) (lf 3391803) (lf 3391803))) (node (node (lf 48932092911641) (lf 85766202163224) (lf 48932092911641) (lf 48932092911641)) (node (lf 172627285393450) (lf 1117004865827602484) (lf 172627285393450) (lf 172627285393450)) (node (lf 1099008066820260004) (lf 5903588682303826657288) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3539301) (lf 792723701350400036) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1204363) (lf 3489988619) (lf 1204363) (lf 1204363)) (node (lf 8338730055520019054755) (lf 7822194192156302082076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119310502125705) (lf 116561655005248) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007269) (lf 5903624713299868942348) (lf 2007269) (lf 2007269))) (node (node (lf 95117487743109) (lf 1116992772475125814) (lf 95117487743109) (lf 95117487743109)) (node (lf 1417261) (lf 126450682724392) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 1026940575230492762) (lf 14698586323) (lf 14698586323)) (node (lf 3490073) (lf 7305604288900155785236) (lf 3490073) (lf 3490073))) (node (node (lf 29139004497941) (lf 1080976068271767563) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363446580124630417428) (lf 918844286689706028) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 120960977551514) (lf 1103463281961631756) (lf 120960977551514) (lf 120960977551514)) (node (lf 3227975) (lf 7969786155846221561878) (lf 3227975) (lf 3227975))) (node (node (lf 120409073868947) (lf 94562295316504) (lf 120409073868947) (lf 120409073868947)) (node (lf 12550856863) (lf 1080990361923141684) (lf 12550856863) (lf 12550856863)) (node (lf 62129454243881) (lf 666607517010395144) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473779) (lf 7969822193439333613606) (lf 3473779) (lf 3473779)))) (node (node (node (lf 4630683653) (lf 126453166161960) (lf 4630683653) (lf 4630683653)) (node (lf 56627600613411) (lf 7822257242551085383708) (lf 56627600613411) (lf 56627600613411)) (node (lf 129207314784459) (lf 963886874261880896) (lf 129207314784459) (lf 129207314784459)) (node (lf 2007277) (lf 7453160222693544607756) (lf 2007277) (lf 2007277))) (node (node (lf 253963) (lf 13422911552) (lf 253963) (lf 253963)) (node (lf 130303739125925) (lf 128649974513704) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311307530437) (lf 8634031101774372962380) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326241) (lf 6493992585651732906004) (lf 3326241) (lf 3326241))) (node (node (lf 47832447000599) (lf 1117010364392734806) (lf 47832447000599) (lf 47832447000599)) (node (lf 100617327796375) (lf 9150611975841031946284) (lf 100617327796375) (lf 100617327796375)) (node (lf 12913148743045081579550) (lf 1103483074110750746) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3260753) (lf 6272613645666841002010) (lf 3260753) (lf 3260753))) (node (node (lf 88521223397517) (lf 102258876825624) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 954873084379824182) (lf 13624729795) (lf 13624729795)) (node (lf 15772442827) (lf 6272586614173472079880) (lf 15772442827) (lf 15772442827)) (node (lf 85763786211339) (lf 828759095439196208) (lf 85763786211339) (lf 85763786211339)))) (node (node (node (lf 581639) (lf 1035922479140667403) (lf 581639) (lf 581639)) (node (lf 22542605918217) (lf 1035937875927810076) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 1080983764853276736) (lf 112713566560397) (lf 112713566560397)) (node (lf 3318163) (lf 6272631652368769122316) (lf 3318163) (lf 3318163))) (node (node (lf 1140957193) (lf 128651921014848) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 1080983764853276712) (lf 3288719399) (lf 3288719399)) (node (lf 118211661586583) (lf 9150566961834990714964) (lf 118211661586583) (lf 118211661586583)) (node (lf 3506477) (lf 7453313349478921994260) (lf 3506477) (lf 3506477))) (node (node (lf 31337759301653) (lf 1080990361923141643) (lf 31337759301653) (lf 31337759301653)) (node (lf 66524816023605) (lf 119852807749684) (lf 66524816023605) (lf 66524816023605)) (node (lf 15504007363) (lf 1103483075184492586) (lf 15504007363) (lf 15504007363)) (node (lf 3440987) (lf 792721502327144480) (lf 3440987) (lf 3440987))) (node (node (lf 6375612447) (lf 126457259802648) (lf 6375612447) (lf 6375612447)) (node (lf 117111747322053) (lf 8855473083357955145782) (lf 117111747322053) (lf 117111747322053)) (node (lf 16175161575) (lf 738665112659066888) (lf 16175161575) (lf 16175161575)) (node (lf 125351036649483) (lf 107759119614020) (lf 125351036649483) (lf 125351036649483))))) (node (node (node (node (lf 548883) (lf 954848891969896476) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 1117018059967332376) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 1053952276450590778) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811091) (lf 828737103596027912) (lf 811091) (lf 811091))) (node (node (lf 352267) (lf 126450682724363) (lf 352267) (lf 352267)) (node (lf 58827831877675) (lf 94562295316520) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695943) (lf 981901280421822548) (lf 1695943) (lf 1695943)) (node (lf 3326223) (lf 6493929535256949604372) (lf 3326223) (lf 3326223))) (node (node (lf 1812127763) (lf 126457260105830) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 8486340038001930223660) (lf 3691421747) (lf 3691421747)) (node (lf 16711885013) (lf 8855491117547673960538) (lf 16711885013) (lf 16711885013)) (node (lf 3522875) (lf 6789122477532624715798) (lf 3522875) (lf 3522875))) (node (node (lf 84628054252200188107194376) (lf 1026906483658555416) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107379) (lf 1117009263874179124) (lf 12685107379) (lf 12685107379)) (node (lf 1892455) (lf 6789032397843495747592) (lf 1892455) (lf 1892455)) (node (lf 3342697) (lf 891802893152731172) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1597587) (lf 4295294987) (lf 1597587) (lf 1597587)) (node (lf 55528357437477) (lf 109961632186396) (lf 55528357437477) (lf 55528357437477)) (node (lf 972888033719779464) (lf 126457259802688) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8121147447) (lf 6493920523659648335884) (lf 8121147447) (lf 8121147447))) (node (node (lf 95118293049477) (lf 109963646165050) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055082509) (lf 1080963973643681832) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134467) (lf 1117012567778066522) (lf 14430134467) (lf 14430134467)) (node (lf 3244315) (lf 6051252713483388846100) (lf 3244315) (lf 3244315))) (node (node (lf 83417800140907063963435012) (lf 981901273039798283) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772698647) (lf 8486421102795223040044) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832853197) (lf 1103475376589717516) (lf 14832853197) (lf 14832853197)) (node (lf 3162443) (lf 7969822184643240591382) (lf 3162443) (lf 3162443))) (node (node (lf 8043618172539877081226) (lf 1116987273641295896) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12483739806) (lf 1117024657037197364) (lf 12483739806) (lf 12483739806)) (node (lf 66527500738601) (lf 5903633718300100444168) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375481) (lf 91266445197350) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11074084997) (lf 136348502523944) (lf 11074084997) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 918820090991345692) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634058124478226456714) (lf 1053958868151468096) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1941693) (lf 6272586616372495335436) (lf 1941693) (lf 1941693))) (node (node (lf 81605370723245044590002182) (lf 116553870213131) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 116561655005224) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406084) (lf 9150566957436944203852) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3227943) (lf 7305658332095684329492) (lf 3227943) (lf 3227943))) (node (node (lf 84023517546408279781031942) (lf 1117012563415990362) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35737953558581) (lf 100059853537332) (lf 35737953558581) (lf 35737953558581)) (node (lf 1802400) (lf 1103489671583268896) (lf 1802400) (lf 1802400)) (node (lf 3391829) (lf 7453205266386399789082) (lf 3391829) (lf 3391829))) (node (node (lf 88521223348365) (lf 116553870213144) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235375299) (lf 1117002670965456950) (lf 15235375299) (lf 15235375299)) (node (lf 1062978719843958954) (lf 6125039683181291503624) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 9060122648) (lf 882806687403638840) (lf 9060122648) (lf 9060122648)))) (node (node (node (lf 1630343) (lf 1080958477897957420) (lf 1630343) (lf 1630343)) (node (lf 57727649128487) (lf 9150503880653881835548) (lf 57727649128487) (lf 57727649128487)) (node (lf 130305886822541) (lf 1080989262411497536) (lf 130305886822541) (lf 130305886822541)) (node (lf 3211529) (lf 6789149493632830849036) (lf 3211529) (lf 3211529))) (node (node (lf 2214731785) (lf 131948912050187) (lf 2214731785) (lf 2214731785)) (node (lf 35737416622125) (lf 1117018059967332392) (lf 35737416622125) (lf 35737416622125)) (node (lf 118761685827734) (lf 8855491114249139077204) (lf 118761685827734) (lf 118761685827734)) (node (lf 3309873) (lf 828743702276407316) (lf 3309873) (lf 3309873))) (node (node (lf 48930482233367) (lf 1080992562489983082) (lf 48930482233367) (lf 48930482233367)) (node (lf 35737953443865) (lf 131948912050228) (lf 35737953443865) (lf 35737953443865)) (node (lf 8634112179769926238370) (lf 1103492971728814136) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162463) (lf 891800694129475616) (lf 3162463) (lf 3162463))) (node (node (lf 10805829787) (lf 963882476215304216) (lf 10805829787) (lf 10805829787)) (node (lf 117111478853765) (lf 109963645550650) (lf 117111478853765) (lf 117111478853765)) (node (lf 1974479) (lf 7305658325498614562824) (lf 1974479) (lf 1974479)) (node (lf 131948911722507) (lf 6980091984) (lf 131948911722507) (lf 131948911722507))))) (node (node (node (node (lf 1138821) (lf 1026906486276390940) (lf 1138821) (lf 1138821)) (node (lf 11476967587) (lf 1117024657037197336) (lf 11476967587) (lf 11476967587)) (node (lf 127008023060679) (lf 8855392020763685584954) (lf 127008023060679) (lf 127008023060679)) (node (lf 2007267) (lf 882780299124572168) (lf 2007267) (lf 2007267))) (node (node (lf 1400971) (lf 136348502523956) (lf 1400971) (lf 1400971)) (node (lf 129204227498147) (lf 1080958476085461032) (lf 129204227498147) (lf 129204227498147)) (node (lf 1513271052884099088) (lf 1080980472224153684) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 3326229) (lf 675621313334919188) (lf 3326229) (lf 3326229))) (node (node (lf 14161191059) (lf 131954818023435) (lf 14161191059) (lf 14161191059)) (node (lf 12550856883) (lf 954857684640202796) (lf 12550856883) (lf 12550856883)) (node (lf 1794139) (lf 9150621013826612281444) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 6789140491931134230550) (lf 3547567) (lf 3547567))) (node (node (lf 50031738707987) (lf 3489988632) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550824091) (lf 1117010363385823284) (lf 12550824091) (lf 12550824091)) (node (lf 15504007335) (lf 630578719991365640) (lf 15504007335) (lf 15504007335)) (node (lf 3457387) (lf 6789194543922755797030) (lf 3457387) (lf 3457387)))) (node (node (node (lf 872488965) (lf 112155286634507) (lf 872488965) (lf 872488965)) (node (lf 125905692565667) (lf 1080949679992504348) (lf 125905692565667) (lf 125905692565667)) (node (lf 50033081294923) (lf 954875276826345536) (lf 50033081294923) (lf 50033081294923)) (node (lf 2039929) (lf 7453151215494289850380) (lf 2039929) (lf 2039929))) (node (node (lf 7526974222789667537028) (lf 1035930175722176523) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1351106279510458380) (lf 1080966172666970152) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8043744303020015894674) (lf 1117018065336205412) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3440925) (lf 6789122476433113088020) (lf 3440925) (lf 3440925))) (node (node (lf 85771907383428) (lf 1080980466318344203) (lf 85771907383428) (lf 85771907383428)) (node (lf 12416639155) (lf 8855392013067104190508) (lf 12416639155) (lf 12416639155)) (node (lf 1810589) (lf 134699570413580) (lf 1810589) (lf 1810589)) (node (lf 3375437) (lf 882787995705966614) (lf 3375437) (lf 3375437))) (node (node (lf 15944730714125) (lf 13422198808) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 954863182198341686) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860028456) (lf 6789077433839769534472) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3539321) (lf 792726999885283370) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221601413) (lf 94567060209708) (lf 13221601413) (lf 13221601413)) (node (lf 127005875298467) (lf 1035913683047809052) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 1026938369496236096) (lf 44535388921925) (lf 44535388921925)) (node (lf 991297) (lf 693631314737446924) (lf 991297) (lf 991297))) (node (node (lf 1695889) (lf 117657073008704) (lf 1695889) (lf 1695889)) (node (lf 130303739076749) (lf 128656283090984) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834291348) (lf 8634112166567665778764) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3457321) (lf 6789167512429386874900) (lf 3457321) (lf 3457321))) (node (node (lf 118209782210711) (lf 1035953267949748324) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953558569) (lf 102258876825652) (lf 35737953558569) (lf 35737953558569)) (node (lf 6913040483) (lf 1103483074781839396) (lf 6913040483) (lf 6913040483)) (node (lf 3539285) (lf 7453313352777456877594) (lf 3539285) (lf 3539285))) (node (node (lf 8117288054694580748428) (lf 128649974513688) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11953868503918561476612) (lf 8634031089679745056822) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15906726061) (lf 7453205256490795139080) (lf 15906726061) (lf 15906726061)) (node (lf 9328656408) (lf 909828285167910968) (lf 9328656408) (lf 9328656408)))) (node (node (node (lf 9740061023700435124228) (lf 9060220980) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 31339370061861) (lf 8855392004271011168284) (lf 31339370061861) (lf 31339370061861)) (node (lf 1062970472097464460) (lf 1117019159478976576) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 3326217) (lf 6789194529629104635916) (lf 3326217) (lf 3326217))) (node (node (lf 5436088337) (lf 136348770959424) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672361) (lf 1117024657037197352) (lf 62125695672361) (lf 62125695672361)) (node (lf 48934106603545) (lf 8855419057754612645974) (lf 48934106603545) (lf 48934106603545)) (node (lf 3424565) (lf 882786897133862932) (lf 3424565) (lf 3424565))) (node (node (lf 18143619751945) (lf 1117021358502264843) (lf 18143619751945) (lf 18143619751945)) (node (lf 1515702) (lf 117661166649396) (lf 1515702) (lf 1515702)) (node (lf 1603338648727339076) (lf 134702523285560) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3318163) (lf 6789149506826970382372) (lf 3318163) (lf 3318163))) (node (node (lf 1302683) (lf 1026937269984591896) (lf 1302683) (lf 1302683)) (node (lf 125907840311429) (lf 981886979388473402) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892559) (lf 6494019600652427411464) (lf 1892559) (lf 1892559)) (lf 85764591550475))))) (node (node (node (node (node (lf 286725) (lf 85771235524636) (lf 286725) (lf 286725)) (node (lf 10625473221738958618640) (lf 1026938369496236056) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8412670170696942895236) (lf 1116994970222854202) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454063665) (lf 6789194527430081380360) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 900799099506311300) (lf 112155286732811) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57727112224777) (lf 8634103132980131954716) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465223) (lf 963882483865796684) (lf 5436465223) (lf 5436465223)) (node (lf 3293453) (lf 828739302619283468) (lf 3293453) (lf 3293453))) (node (node (lf 10805715081) (lf 116561655455828) (lf 10805715081) (lf 10805715081)) (node (lf 132503030833297) (lf 1080958476085526572) (lf 132503030833297) (lf 132503030833297)) (node (lf 1549304248486494232) (lf 8634112172065223917654) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 3408183) (lf 891794097059708948) (lf 3408183) (lf 3408183))) (node (node (lf 48932092846101) (lf 85764591550488) (lf 48932092846101) (lf 48932092846101)) (node (lf 2031801) (lf 136352864600116) (lf 2031801) (lf 2031801)) (node (lf 125909316706469) (lf 5460866824533992112136) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424613) (lf 765702103586127908) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1204359) (lf 1116978478823964700) (lf 1204359) (lf 1204359)) (node (lf 15235080355) (lf 774704901304713244) (lf 15235080355) (lf 15235080355)) (node (lf 8486466157489704943750) (lf 9150639005135377612858) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1728691) (lf 74773770780680) (lf 1728691) (lf 1728691))) (node (node (lf 81000833945388945089052676) (lf 1035927979182309430) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1053944578930204810) (lf 13422198824) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 6107586627) (lf 1053959973971509334) (lf 6107586627) (lf 6107586627)) (node (lf 3293463) (lf 6125012668180596998164) (lf 3293463) (lf 3293463))) (node (node (lf 14161240211) (lf 1026932874555457612) (lf 14161240211) (lf 14161240211)) (node (lf 837769598262853778) (lf 1053936877918748716) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 120410684874907) (lf 9150666053121420951658) (lf 120410684874907) (lf 120410684874907)) (node (lf 3342661) (lf 6494019608349008805910) (lf 3342661) (lf 3342661))) (node (node (lf 120407060603027) (lf 131948911853592) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107357) (lf 1080989262411497524) (lf 12685107357) (lf 12685107357)) (node (lf 66527500755045) (lf 6789068426640514777096) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359091) (lf 7305739406784581795878) (lf 3359091) (lf 3359091)))) (node (node (node (lf 2483134469) (lf 125353654517800) (lf 2483134469) (lf 2483134469)) (node (lf 125355399856260) (lf 8633895967397272535068) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291233317385788735498) (lf 1053954470104891456) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712106168) (lf 5682272791614206427148) (lf 16712106168) (lf 16712106168))) (node (node (lf 139271) (lf 1116994971498381370) (lf 139271) (lf 139271)) (node (lf 97318390292621) (lf 119852807749672) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522515988) (lf 1117021363871088746) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3211553) (lf 720657311219318804) (lf 3211553) (lf 3211553))) (node (node (lf 116558702747780) (lf 1035945571368353878) (lf 116558702747780) (lf 116558702747780)) (node (lf 101717107859607) (lf 8855419034664868462636) (lf 101717107859607) (lf 101717107859607)) (node (lf 12913148743045081579550) (lf 134700107169812) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3178833) (lf 82470352175126) (lf 3178833) (lf 3178833))) (node (node (lf 1279038238836817932) (lf 136347495333912) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624713411) (lf 1053942375476887606) (lf 13624713411) (lf 13624713411)) (node (lf 1630361895557480490) (lf 675614717875765256) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 126452897726475) (lf 909820590197129258) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 73735) (lf 954857684640038923) (lf 73735) (lf 73735)) (node (lf 1035927981061849222) (lf 954873082634993692) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1495239061920104460) (lf 1026940568519524416) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3227907) (lf 7305631306099873546252) (lf 3227907) (lf 3227907))) (node (node (lf 1695903) (lf 126452897726528) (lf 1695903) (lf 1695903)) (node (lf 8707709974640019669132) (lf 1117009263874179112) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311441748167) (lf 8855401042256591503444) (lf 119311441748167) (lf 119311441748167)) (node (lf 3375405) (lf 792714905257377812) (lf 3375405) (lf 3375405))) (node (node (lf 7896026205551422750854) (lf 1117018059967332363) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 66524279136281) (lf 112155286831156) (lf 66524279136281) (lf 66524279136281)) (node (lf 15369789635) (lf 134701181026340) (lf 15369789635) (lf 15369789635)) (node (lf 3342681) (lf 6789149504627947126816) (lf 3342681) (lf 3342681))) (node (node (lf 1302559) (lf 117661166649368) (lf 1302559) (lf 1302559)) (node (lf 117111747289283) (lf 8486529194683838267446) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906676909) (lf 6493992579054663139336) (lf 15906676909) (lf 15906676909)) (node (lf 116553869885451) (lf 101162049847352) (lf 116553869885451) (lf 116553869885451))))) (node (node (node (node (lf 286731) (lf 85771235622940) (lf 286731) (lf 286731)) (node (lf 10805813393) (lf 1117012562409111576) (lf 10805813393) (lf 10805813393)) (node (lf 12027664488512300269574) (lf 981894682412531770) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 974947) (lf 792708307516522504) (lf 974947) (lf 974947))) (node (node (lf 1138699) (lf 119852807651339) (lf 1138699) (lf 1138699)) (node (lf 57728185999369) (lf 9150638988642703196188) (lf 57728185999369) (lf 57728185999369)) (node (lf 6375989319) (lf 1080976074177642572) (lf 6375989319) (lf 6375989319)) (node (lf 3244303) (lf 76972794036236) (lf 3244303) (lf 3244303))) (node (node (lf 1204243) (lf 119860190339162) (lf 1204243) (lf 1204243)) (node (lf 131953275011216) (lf 8412535047308448284716) (lf 131953275011216) (lf 131953275011216)) (node (lf 16711885015) (lf 9150666042126304673878) (lf 16711885015) (lf 16711885015)) (node (lf 3440955) (lf 81370840432660) (lf 3440955) (lf 3440955))) (node (node (lf 48932092846089) (lf 109961631989784) (lf 48932092846089) (lf 48932092846089)) (node (lf 172627285393434) (lf 1026937269984591924) (lf 172627285393434) (lf 172627285393434)) (node (lf 1099004218327990436) (lf 6051162634893771505672) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3424615) (lf 7231952429390097743908) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1335435) (lf 9328558120) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 8633850931400998748188) (lf 1351717) (lf 1351717)) (node (lf 119310502109321) (lf 117661166649408) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007253) (lf 6051198665889813790732) (lf 2007253) (lf 2007253))) (node (node (lf 95118293082253) (lf 102263641604154) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131685) (lf 131948911951912) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 1035947774485250138) (lf 14295916739) (lf 14295916739)) (node (lf 3522841) (lf 7453178241490100633620) (lf 3522841) (lf 3522841))) (node (node (lf 46731190542357) (lf 1117004865827602443) (lf 46731190542357) (lf 46731190542357)) (node (lf 1387137825643986964) (lf 963880282963492908) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 990912328639266970) (lf 1103469879031496716) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260743) (lf 7305739397988488773654) (lf 3260743) (lf 3260743))) (node (node (lf 6862900449933387776138) (lf 954857684640038936) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1532087) (lf 1117019159478976564) (lf 1532087) (lf 1532087)) (node (lf 66527500754985) (lf 7969660047360073564168) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506547) (lf 828753597209968678) (lf 3506547) (lf 3506547)))) (node (node (node (lf 4630814725) (lf 128652189450280) (lf 4630814725) (lf 4630814725)) (node (lf 56628003282983) (lf 8855274910680699322396) (lf 56628003282983) (lf 56628003282983)) (node (lf 129207314768067) (lf 981901273039798336) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007261) (lf 675616915288408076) (lf 2007261) (lf 2007261))) (node (node (lf 385055) (lf 112155286831115) (lf 385055) (lf 385055)) (node (lf 103915460059277) (lf 131948912050216) (lf 103915460059277) (lf 103915460059277)) (node (lf 117112149942421) (lf 9150539935839179931724) (lf 117112149942421) (lf 117112149942421)) (node (lf 3309861) (lf 6789140490831622602772) (lf 3309861) (lf 3309861))) (node (node (lf 84022336846697872777953286) (lf 1117010363385823243) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282290327) (lf 9150620983040286703660) (lf 12282290327) (lf 12282290327)) (node (lf 14832836769) (lf 134700510019610) (lf 14832836769) (lf 14832836769)) (node (lf 3293521) (lf 6493974574551758274586) (lf 3293521) (lf 3293521))) (node (node (lf 103914654638235) (lf 1116994970222805016) (lf 103914654638235) (lf 103914654638235)) (node (lf 14161600707) (lf 963880283634581558) (lf 14161600707) (lf 14161600707)) (node (lf 15772442795) (lf 7305604282303086018568) (lf 15772442795) (lf 15772442795)) (node (lf 85771235328024) (lf 891809490222497840) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 1122439) (lf 1053936877918584843) (lf 1122439) (lf 1122439)) (node (lf 57727112241189) (lf 1080973872201596956) (lf 57727112241189) (lf 57727112241189)) (node (lf 121509793849485) (lf 1117012562409111616) (lf 121509793849485) (lf 121509793849485)) (node (lf 3514795) (lf 6789140486433576091660) (lf 3514795) (lf 3514795))) (node (node (lf 2214731789) (lf 128649974513675) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 1117012562409111592) (lf 3154468903) (lf 3154468903)) (node (lf 118761685926086) (lf 8634103163766457532500) (lf 118761685926086) (lf 118761685926086)) (node (lf 3522861) (lf 828743700665794580) (lf 3522861) (lf 3522861))) (node (node (lf 48929945346069) (lf 1117019160485757030) (lf 48929945346069) (lf 48929945346069)) (node (lf 31339638497305) (lf 125351036977204) (lf 31339638497305) (lf 31339638497305)) (node (lf 15504007331) (lf 1103483075587145776) (lf 15504007331) (lf 15504007331)) (node (lf 3473755) (lf 7305739403486046912544) (lf 3473755) (lf 3473755))) (node (node (lf 2080595991) (lf 128656283090968) (lf 2080595991) (lf 2080595991)) (node (lf 125907840344261) (lf 9150620988537844842550) (lf 125907840344261) (lf 125907840344261)) (node (lf 1974507) (lf 6272640657369000624136) (lf 1974507) (lf 1974507)) (node (lf 125353654517784) (lf 909835983359918150) (lf 125353654517784) (lf 125353654517784))))) (node (node (node (node (lf 548899) (lf 954848888546885643) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 1080990361923141656) (lf 2885984291) (lf 2885984291)) (node (lf 127007083520195) (lf 1080973874214862906) (lf 127007083520195) (lf 127007083520195)) (node (lf 811059) (lf 7969822176946659196936) (lf 811059) (lf 811059))) (node (node (lf 614411) (lf 126453166161972) (lf 614411) (lf 614411)) (node (lf 58827831894059) (lf 109962705862696) (lf 58827831894059) (lf 58827831894059)) (node (lf 1513254010252525584) (lf 1026937276695609428) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 3178773) (lf 6789077440436839301140) (lf 3178773) (lf 3178773))) (node (node (lf 10134659219) (lf 128656283328618) (lf 10134659219) (lf 10134659219)) (node (lf 3959857203) (lf 9150422824656682041388) (lf 3959857203) (lf 3959857203)) (node (lf 136903762026697) (lf 9150639022727563657306) (lf 136903762026697) (lf 136903762026697)) (node (lf 3350935) (lf 7305631311597431685142) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 1035913683047514136) (lf 1269787) (lf 1269787)) (node (lf 12685107371) (lf 1026938369496236084) (lf 12685107371) (lf 12685107371)) (node (lf 57731273252903) (lf 7231754255613330292744) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359083) (lf 90166933569572) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597603) (lf 9328656424) (lf 1597603) (lf 1597603)) (node (lf 55528894308389) (lf 954848888547082268) (lf 55528894308389) (lf 55528894308389)) (node (lf 118760746303624) (lf 128656283091008) (lf 118760746303624) (lf 118760746303624)) (node (lf 7986798679) (lf 6789068428839538032652) (lf 7986798679) (lf 7986798679))) (node (node (lf 112711552835717) (lf 954865381221548043) (lf 112711552835717) (lf 112711552835717)) (node (lf 11068262641749675245580) (lf 1116992771199516712) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14430134419) (lf 1035953272043389028) (lf 14430134419) (lf 14430134419)) (node (lf 3277083) (lf 6125039689778361270292) (lf 3277083) (lf 3277083))) (node (node (lf 83418980732527781374738436) (lf 1035944469373550603) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11437512781245968695334) (lf 8855355984270085161004) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 14832853149) (lf 1103483073171226636) (lf 14832853149) (lf 14832853149)) (node (lf 3195211) (lf 828744801116946454) (lf 3195211) (lf 3195211))) (node (node (lf 1286173) (lf 100059182432280) (lf 1286173) (lf 1286173)) (node (lf 35737953509409) (lf 837769590544482358) (lf 35737953509409) (lf 35737953509409)) (node (lf 66528037642281) (lf 6124994647185017716744) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408249) (lf 6789194546121779052586) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221568645) (lf 136347495235595) (lf 13221568645) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 954848888547180572) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058123378647646346) (lf 1080980466318344256) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1810621) (lf 6789095450437302304780) (lf 1810621) (lf 1810621))) (node (node (lf 1187979) (lf 116557561364544) (lf 1187979) (lf 1187979)) (node (lf 130304007577765) (lf 119860189937704) (lf 130304007577765) (lf 130304007577765)) (node (lf 9003002018649834406036) (lf 8486529206778466173004) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260711) (lf 7453232284685629177876) (lf 3260711) (lf 3260711))) (node (node (lf 100615985488019) (lf 1117012562409111563) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772813353) (lf 963870381587218484) (lf 31339772813353) (lf 31339772813353)) (node (lf 1769632) (lf 134700912476192) (lf 1769632) (lf 1769632)) (node (lf 3424597) (lf 6272631660065350516762) (lf 3424597) (lf 3424597))) (node (node (lf 103914654638221) (lf 117653516058648) (lf 103914654638221) (lf 103914654638221)) (node (lf 8338874188302428700867) (lf 8412634131997808754742) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177963) (lf 6493974564656153624584) (lf 16175177963) (lf 16175177963)) (node (lf 9328558104) (lf 882806689014251576) (lf 9328558104) (lf 9328558104)))) (node (node (node (lf 1122313) (lf 1116987274648551468) (lf 1122313) (lf 1122313)) (node (lf 31338833174537) (lf 8412670146501176623132) (lf 31338833174537) (lf 31338833174537)) (node (lf 1062970472097464516) (lf 1117018059967332416) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 3227913) (lf 6789167508031340363788) (lf 3227913) (lf 3227913))) (node (node (lf 3288473609) (lf 131950724382784) (lf 3288473609) (lf 3288473609)) (node (lf 35737416622121) (lf 1080990361923141672) (lf 35737416622121) (lf 35737416622121)) (node (lf 118211594469526) (lf 9150639019429028773972) (lf 118211594469526) (lf 118211594469526)) (node (lf 3326257) (lf 7305793440084505690132) (lf 3326257) (lf 3326257))) (node (node (lf 31337759301641) (lf 1080992560946429963) (lf 31337759301641) (lf 31337759301641)) (node (lf 66524816023593) (lf 136347495432244) (lf 66524816023593) (lf 66524816023593)) (node (lf 1876069) (lf 134702523088952) (lf 1876069) (lf 1876069)) (node (lf 3211615) (lf 909815092638990368) (lf 3211615) (lf 3211615))) (node (node (lf 10805829783) (lf 1026932871938015256) (lf 10805829783) (lf 10805829783)) (node (lf 125907571875973) (lf 918836583665762362) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925351) (lf 7453232278088559411208) (lf 1925351) (lf 1925351)) (lf 136348502523928)))) (node (node (node (node (lf 1204357) (lf 1035913683047514123) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 85766202261532) (lf 12013838499) (lf 12013838499)) (node (lf 7896134315035445444742) (lf 9150539925943575281722) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2007251) (lf 7453376393276635529224) (lf 2007251) (lf 2007251))) (node (node (lf 1663115) (lf 136347495333899) (lf 1663115) (lf 1663115)) (node (lf 129205167038635) (lf 1116987273641295912) (lf 129205167038635) (lf 129205167038635)) (node (lf 1728595) (lf 1117009269243183188) (lf 1728595) (lf 1728595)) (node (lf 3162391) (lf 7969669061156398088212) (lf 3162391) (lf 3162391))) (node (node (lf 10403111059) (lf 136352864723064) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 963864884029161516) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 9150639028225121796196) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178821) (lf 738672809240461334) (lf 3178821) (lf 3178821))) (node (node (lf 85231410240267290920763402) (lf 100059182333976) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12550758555) (lf 1080983764853276724) (lf 12550758555) (lf 12550758555)) (node (lf 127008828350631) (lf 5534689829625983565832) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506539) (lf 7305703377987562766374) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1409359877) (lf 112159514787880) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565637) (lf 1116978477548339228) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 963882476215304256) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121032793) (lf 666609716033650700) (lf 8121032793) (lf 8121032793))) (node (node (lf 7527046280383705464964) (lf 1080966172666970123) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1351104630041640972) (lf 1116994970222805032) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1744981) (lf 1053968770064531558) (lf 1744981) (lf 1744981)) (node (lf 3473693) (lf 7305631310497920057364) (lf 3473693) (lf 3473693))) (node (node (lf 954848892909928580) (lf 1117009264881107028) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957927) (lf 9150539918246993887276) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832804045) (lf 134699570495500) (lf 14832804045) (lf 14832804045)) (node (lf 3440973) (lf 882787997316579350) (lf 3440973) (lf 3440973))) (node (node (lf 18143888187405) (lf 112155286732824) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 963870381587300406) (lf 4765294659) (lf 4765294659)) (node (lf 1925227) (lf 7305586267904576503816) (lf 1925227) (lf 1925227)) (node (lf 3187075) (lf 7305739408983605051434) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 94562295316491) (lf 11074183301) (lf 11074183301)) (node (lf 100066766635142) (lf 1053928081825726492) (lf 100066766635142) (lf 100066766635142)) (node (lf 44535388921869) (lf 1035945568885194816) (lf 44535388921869) (lf 44535388921869)) (node (lf 925761) (lf 6051252709085342334988) (lf 925761) (lf 925761))) (node (node (lf 1302667) (lf 119852807749643) (lf 1302667) (lf 1302667)) (node (lf 6936768500368374268044) (lf 131954818023464) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1761367) (lf 8855473095452583051340) (lf 1761367) (lf 1761367)) (node (lf 3162411) (lf 7305676346494193844244) (lf 3162411) (lf 3162411))) (node (node (lf 819742003734659206) (lf 1053967664244621323) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35737953558553) (lf 1035930175722176564) (lf 35737953558553) (lf 35737953558553)) (node (lf 7181475939) (lf 1103489671851704356) (lf 7181475939) (lf 7181475939)) (node (lf 3178841) (lf 828747000811290650) (lf 3178841) (lf 3178841))) (node (node (lf 8117414157133615939732) (lf 131948912050200) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11953940561512599404548) (lf 8855392018564662329398) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175177957) (lf 7969714090555602108424) (lf 16175177957) (lf 16175177957)) (node (lf 13422878744) (lf 7969903268128231079992) (lf 13422878744) (lf 13422878744)))) (node (node (node (lf 9740061028098481635332) (lf 4295393291) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 26940786647049) (lf 9150539909450900865052) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854107422429315212) (lf 1080992560946430016) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3178765) (lf 792710507210866700) (lf 3178765) (lf 3178765))) (node (node (lf 5436219409) (lf 112163608911948) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446957) (lf 94562295382060) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426882073) (lf 9150566962934502342742) (lf 66526426882073) (lf 66526426882073)) (node (lf 3473717) (lf 882786897804951572) (lf 3473717) (lf 3473717))) (node (node (lf 31338296188949) (lf 1117021359777448042) (lf 31338296188949) (lf 31338296188949)) (node (lf 16644513974) (lf 119860189937716) (lf 16644513974) (lf 16644513974)) (node (lf 1603338648727339044) (lf 134703328395332) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3342687) (lf 7453232293481722200100) (lf 3342687) (lf 3342687))) (node (node (lf 1302679) (lf 1035944469373550616) (lf 1302679) (lf 1302679)) (node (lf 125908377182341) (lf 1026922976333267002) (lf 125908377182341) (lf 125908377182341)) (node (lf 131957100691662) (lf 6789167505832317108232) (lf 131957100691662) (lf 131957100691662)) (lf 85771235426332))))))
set_option maxRecDepth 524288 in
private def p30791 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x411604e9044a073027481c4451813e1142061c099018502fe04c80be8b1b18b42c64ffd80e63ff212fc07304bd114e04f845288af027c22b426380e6098a130c07304c1099603982648557027415542a3813a0a8a152c09d05490aa604e82a889af18bc26b442180ea10820afc07102bd0596038816482cf01c40b3408b80de022a05ec099017902ee04c80ba81830264060416380e2058a0b0c07102c1162e316858a8b2718b42c9458f8c5a163a2c8c62d0b21137631784dc89b318bc26c44d58c5e135226dc62f09b5021e03780869ff7026c7fd41b1813606c20d7c09b035d108e03a8422884b01d4212441f80ea107a815c3cd2055405602a9014a03b015c80e426780e6099a16dc2db0cb119de33b87b30d92081a832c07120c943ce0c58206a1e307dc83fc07120fd1bae37f86458f4a1baa0eec07103ee057a0edc1dd0cae076a288c5110c8943be87781bb037238f2877ce69037a3b02832c05120c943b62f48476884f01d4213473b8e2e1cea358c7bf0d6143ae32f820aa1d307dc07450e7806e1022858c06f00aa021a06ac54901aa42c43bd46918d220352840c05100de4202872c055204140de02a9036810700a40108082a1c701c40b0801f20c9023602b808ca1c31ca433950df8d661caa86ec2010aa9096612c80d4a0df0bbc83747378f821cda86dc09d01d1115604f84548d17019c06a868b0f7e19cc03e80070495436618380e8a133035484c815088b3027c22c50d780e603a286ac0dd0621432e8658458a1a700f405450d1890a019c1e18410a19f019c208466981ee123c2cb86688d1f1a3c06a50cd8e8e1262865c02b01d11a3e34790a900f91a5634a80d4a193019c0b88150a13b42a43a54669851a019c334420582e208123e1c68b01a9092e12582568f531f0c3d4861aa127019c136804100f141f63d186cb040d1b66033804300f5004e03390930efa1b6412a8013000e41f2849c0670cf61a9c84e4259a1260962372c77d0dc91c8e3d98722a18f087417247338e2e1cca82dd05b210d431602d82cb21870874120468d8d1a0352807c0d5093a403c34550c18436423a85fc05f0436090285ec06701da029403d90bba1521a0a14cc09505311c363e1870c840b019c07a81eb040a053c35186c8a17301bc0299064a0bb0c5c82e50b78ea21c5c34446878dca1df434350b5820a0b5418450a18132041416a90a0a1671bfc36ec7a50db942c63d186908ed71f0c3b546938d2603523aac7c30ea942be18b832aa15b0c5c1c75087862e0ca2336c1010cd941ce03881ff20e51b8614d80d5210e1b8236fc7bf0dbd1b563d986d4a1571b24854c7b30ced429e03480d521320552385c7c50e151a063e086808de31bc418150a58afe41de30d90770f05428602d80baa12f1f043705093a12e1b52368c06b214119b604c80510175198e36886d90cc619b4339873121251cb634780d48cd30354345868f0cc619a4339872d2127424c03e50a38f661cb2850c21904ad427e1e184e50829427603c8005029d426e0298082810b014c0425095a12a0352351c7b30d45426635190978f661a3a84ac6912062053a37ac66d0de9424e00484108d3f1efc34f509180d2010407a817120db01e406a906d0ce5423e039834304bd1ade3d186b6a0f341e4368508d83de053a845c7bf0da1420e841869e8d671f0435947298f7e1ca2844c747092d421e3e0868c8367026c0d9508581b60c22841c6630d8a081a840c101010541fe08b815e8d4b1a943d186d6a0fb053c03c907b8d3e41e63df86728d8f1b1c34cc7c10d3141de3e287a6854f027415350758cda1b623ccc7c30f3141ce1a2815e84971b6406a866d0d25090e1218021049541c62178088836b026c0da506f843209520dac11f03691bc606a86f120db1efc345506b80e6086c12f408980de0222834c07304360982833c023006e0902832c10701051c2604d81b48ce319c43845057a0ae1c2a831c225044e18a2830c62b0a2e191282fc19b03854176195905b8f6e1bee3e186faa0b340b401c47058f8a1c1282bc7c50df1415625184c68673053419c47ab8f56186a3b4c6bd0eaf1ee43ab46ad8ed21f1435d46478c56191a337c66f0d59414e3a990518f8a1da2827c10b061141363158644a0934124314504b8d7a1bf63dc86fca09300cc01a8574a08f150c058820f03c1411611582a4a087187428a86448953128c25483dd00321c7c3df8660a0831284262503f803e00d4201503d874640ee04e821d054940e610e82c9054540de0378109010540361e6900c99bf027c24883cd08b1336e08b813c99b3336466d85a50b62338266dcce50b4e337a66cccdb19b216ac66b5035874a0e8a042c06f020e0212819c72f20631e8c352502f81c2039401c502d843e0884314502b80ea124420f502996a60e9461450278a7611f2812c62309e1408e242849aa043041c80fc06f01054076083806f085e02123bac7bf0ee9406e08b813ea03314ec240501796560e94603464b8a32192a324c62b0c9140560378109010d404e24b90118e52403e3df8746a01b027c2488450a01717a430f90098a860ea432c50078a861962802c43f0b891e163e18784a007187c2f490018a7619627ffc43f0a493ff62d082669ff7049c0d844b1895e12c401c4ff986360e32133c22304cd3fde128835d0521) (ReplayFast.packedGroup 6 0x2abc2da8ba6a37b15742bf50a58aba42928ddc5390cb146e629c84d4a36f12cc2954147823206ba0a0c147003e05028dac769038d46ce1ec84c4a363188c2c551af895a13528d6c5d70cb146ae1e68420a353179c32c51a78afa1e043cd51a58bbe1832205c569047a1632200c4010046102a8d1c3c7080546863818328a33f14cc25684d6a32312b426d44d987e612ac26c518d87e613728c3c75709890f26311858d0b16018c1e48402a30712ac26b4e5d8f261b9a723c3f90b2125c682b90ae92db0a7c81a496b8eae1c3a4adc53712a306a429549458126025c8bf84a30eda1d5c263493787de1202494c3df112b1c843a4486d8276136a425c5690ace00e240fc4ad0a510e461c8876f0f2a1d0404b809111d225ac44a892908d20f6440f86530a7224dc1ed912b12b5207e1c8876f0f2a23a44b583910ede207c4b687730e2a191442589450bba21b244ac81f12da0e443b987150ede191429d85db1097024404a89510cb22254425886c912b024c04a83a5112925463158970928b0e443b7864501220254425c2bd05fa212a474c097012a171240fc3910ede1e548c147c7874a19621c8c093012e0e4424f87c70a4a25423e3c8e9072217d48c687c7011e024c04b8091012a12e425984bb084e251440f855503f245ec72e8e5909ca0584723481f897617d429381fd117a06bc1cf855522f639e21c8c391103e23a48c687c7011e22f62fa919d0aa90e468c688e90aaa080445e9187072122f64748093012218b44ad85ef038a25ac35f879523110e468c6919112a214ac0498091012a19640e283990d7622f43858390a33b083c10680e8a30f024c04891870f421b0c8cdd0dd0389466617f82bca32f45ec2aa51958266071a8c9c6ef057d23a64b6865f11d146468c68093012e45fc2928937094a25148c7c5090aa1463604980970a6214e44a8917f126d225645e889523170c5c1c95189812e02548c249718cb625c28c1c097012a17bc8c15187812e02542ef85d712b625ac8c2c55f0b8d460e2e2896aa303124c2ff517f894614928bec06b0e62428c83a872d001e095a8bdc099020603a28bcc01f048145de29a852ea2eb0f14214841ea2e7017405e517188aa11641e39018a2df1a04395516d878645ae2089169a1c201f28b3c06909ca1ebc8198154a2cb06fc05251638c5a091a8b0c04301ee0a3403e513fa1c201ea025c04b227d39a68b08ddd01da39a28b0c0f501de366a8afc0510179077608f81dca2bb12cc294515b83f6047c0d751598bd211fa8abc4e90a5145560fd815ea2a712cc2988528a2a303cc02484630151447e2ec911ea29f06bc0d981270a5145362cd8628a297150432c43cf87a20f3c31451498e66103a83cd07904ad442e885838ca28f0f2c2015145828615040f05143894614828a0c42d010d44fe1198134a27b122439a513b805a057a89cc07103fe03a289bc03d08c601ec89ad0bb014d44ce2ed85d4a26319dc849512f803e407a896c01d203d44ae2b2858aa1d301c487451298752178c1735127877e103a2f8c5f101d1449626f8160a24719dc03c508d8796101a19ac3352119448612b80170821447e2b285d4a23b06ec103511b8ef6152a85ec03d01da42f288cc3170719445e23180a6a22b0ccc1da51138c0216f2888c3c50805443e3158658a21b13940aa50cd8e6a4332885c7150c3544262618136a1371b5484d419f8712067a883d07920dd4416854807ca20712541e28420a20318ac1c050ff8cd61be287ec33306f943ee2cb90f9877e104287bc36d13890b8e24a80e885bf0b8c32a82dea1eb1a7c84650d387120ed283ec0a520fa1a12338c6710c35433e1e28406a193177417250bd814a1a1c14d509f83ae076432c43cb87960f2431442dd80b60b7423a80be85b70b7416d509b83e21224396509183e21cd23e2c07920f642323e1c7050df11f06029901e8f7f015480f44a982e24232125c06b049509660358258894f129c254466985da19a2331c06d0cc51ee60f590908f6703e424b47b1891212723d7c48d213d1eae04890bc8f4b07ac86447a3890e433a3cec09121a5192e315864a80fb019c03e407980ce01e203fc06700fd01ee033807a8103019c040419f8126067a12ac06b04a902a604880a88537025414d41a1812606820d1c093034510460368410814b02440524443812e110a207c06d081d10560368414882701b4209425b80d6096a12bc06b04ad0556034815482a301a40a8415380d2054a0a7c069029d110604b8440888b025c22240a78122029a055c0910155111e04b84468a2318ac288479780e2426a3c7c7b90f551e1e3dc878e8f031ee43c346678f66199a3b1c7b30ec51a6e3d9869a8e6b1efc3e146618f7e198238ec7bf0e691c6e38e871a8e2b1c7438a47038e3a1c0a377c71d0ddd1b0e38e86c28d5f1c7435747718f021dc23adc7810eb51d0e3c087428d831e0436047958f4a1e723a0c7a50e811e263d287888cd71f1433547938f8a1e5a38bc7170f291dfe38b877e8ecf1c5c3b347518e2e1d42393c7170e4d1df63be87928d9f1df4367477b8f461dea3b2c7a30ec91b2e3d186ca8ccb1f0433247218f821c8230dc7b10c351eb63d7861a8f4f1eb430d466b8f4e186a00cc66b0031199e33380188ccb199400c46618cc20062837c06b20dd423608a80692119)) (q (ReplayFast.packedGroup 6 0x90297bc1bf25ed199604a82190cc94bde07780a6a5eb036410852f38c46136a978c17122454bbe15a80a8a5db177c93a52eb8a8e4ba63bf86a8a237446c3974ff9852a3fe2973c75d0e060cc2972c6a90efe152a971c8150c854b76013801b25b94b8610c824a8da30bbc36852df8bc61962954c26925514b761d4813c9b3b388c2308d9c9ea7158c2c64e119c2237ea733c53f2305396672c8f53037a399a72cc1bf03723962908c1ef2421372611b90869b17362c6c681bd1b91362e0df81b91b1545ae00b800722d54b6e22d8408a5b3177c2c552d787be1c8433a52d58aba15f2969d16f014d4b46849867304a61cd2967d0ff06514b368d091bca59701d403884ab09e54b2639083dca58f36d40bd8dd8a58b05cc6cf4ebd82d236f2748c0270036050a352c6a5031205c40be8e968d4b1a9475e81771d211a960b581831e29096e12d86a502a938461348e10a5871bec19552c18b2e368a7b2c2751bcd375e6ea82751bad200e13d828d1ec91f2e40187caa57f14dc32c523180e601bc91852bd826242bc380875b24654aee7738da504f63b4295cd227215d4ade139826d1f114ad62f38592a567158c2d152b1803600a412351638ca2458a957d01f255b008412f52ab8cf21cbc207800900f54aa6176824a8cc7198c12b52a78c46189c11652a583f613ac0b052a38a6e0792882c497220a1d2a946c051251941c602b9070a05f40bc2104f6d892a10827b4cf6d04e63da2950c99b131a0db44c5529f88da4a761e38450a537044c0de81a0a533418c12f5007874e401a0d1c51f03451a1e1758686a52f07bc08a8154a52b01a40f98692a5270f54314529185de096a947c1d3028d457629a844922b94a360808086a5170dd41b58ab0971f14342a84a3998f617dc63f49fd892617341ea84529383467493f49958f2a1702479c7950edd22263c986f8902b18c431986350c26183c32d865d102a1e8438a8c63111231b45e48531236e0ebc0cb838f180922264798c7b11ee2f242fe85f707660ebc0748c7f180a0e341c78295032e066c5948a61075202bc29e919d03c12056631881511e631ec47b8bc90bfa17dc1d983af01d231fc60285c10b8610fc21d829518922ca429d80b30bd211f240acc7b18da17dc8a98c7f0fcb10ec2e045798df21c0c33587bd0af2190a3eac7d50fca26540988a768fcb04b409989fc8fab270451c812f171d1f2e3e587e502661f52401c889100604c440a4889825e04b4444528980e6098401780e899af157c2b08cd68d5b1ab40e25287895618a2942c05301114a0e2af857ca5031844309922aa4ff14f42aa527d896614a48d584f6a4f707e486d5279a072447a93bc44d08fd49d62b1858aa4e71d0c3c551a38b1a162c03191a2a34f157c8d385c0a4e31e0c937c7930b8149b62b085c0a4d70ea42f480b905c949a61f283f70071499e11a82fb0581499602e80c2a4c70d941288fb0a4c325cc2d68858a4bf157c2bf91a1a3421e3292ec12b065941e683c807ca4b73f0c74482b11f993cf609792329c9f066c91a89589c973cf4727845d1c953cf622f84611e7949661778734a4af00bc12f52558a2a1922929c50f0c913ae629d8eb8a4a3188c2c6524f87b649363d6924b8eb61312924c75b0f59491e2ef8658a48b150c23e4eab9d7a3aac0dd8e369d73178475c52438a261352920c57f247f1e2437f523d862a04b4195523b862a0caa91cceb5037638ba896c0d72259224e44982330472211a449c82f046a224a75cc09f013211f2730c55f0afd395604e8e551cc206ec0de8eb89cc3395404c809d1c6606e47305237887e1702912c5b30afd223604f809b0a6648923f4d237111a1f5c09987e8911b04bc096888ca46f1f3c403813110310ce631d8338a46b027c04d85310a5948ce25084fd098d48c675b8da104f63b1a917c295087e3e12916c55f052a10fc2e3522b898e48a619592278e061d728a2c099005a007404d914503b54896256852ea44716cc42c513b81be44ea729c09901363d2c75381bf1ca5458e8b182e6a443178c1724f4d8f1215f2754c2352379395604c809d013639547a681bf1d5145b6245916ca43f035c18647078e1a1c1a85dc03d00f642ec3ce521d8cb6230290dc65d116548661118260a42f0a1c2bd8ad8a42b017405f5213845208ac3145211822a4262907c45308b214d48db520d812e123439a520b851a0a247d852098696057a903c1fd073e06ba902c10b240707e4074446b8a7611ac32c5201892a10928ffc2c323fb087415142898512384413b8fa2a3f73a240228ef485130a2c13882891bf547e62d88cc0a3ef16ac2d38cbaa3eb12cc4a851f38abe160a8f8c063211947be86d80e901360e8a8f6c45f08ba38e28f5d1e5070947a632f8d26a27f44fc20751e79c8205e471451e58a1e41328f1c1031c7d45a6243916908250f461e8859b0841478601e845f014d477e28f84408d0f0ac434351dd80be050a343c0a50d0e0a628edc50f09e147660fc83b4a3af42ec0525109809a44228eac111022a38aa8e9c1250e1142660349098a3a3018c01c51cf8ada18a28e6c0b305c9472e1758217055e0a6a8e4c1fb023e059a8d5c4912355471e0fe839f076947161cf82a2a3871424286840285b30b648e0c105017d46fe8df91c1156216cc5d451c18b6e16c455551bf976a) (ReplayFast.packedGroup 6 0x461e25091870f35464e90381fd004e03a28b4c5a52599459e07a92f0a20b03e4882516580ee482a83ec0ef20f9458e2499318a2ab19348b14f6981f24aaa343c0f10d0d200e4018f68a26f16bc93150f381ea43ca891c0f922d1445e0f99166a08b17749854fc7808e4bba4bbc277256d19960358664834707c40d1496386f24a2a4afc53524ed254e31792869297169c8fc493d81e6445a48ec04522c924462f0860c917f03cc89b47b181fa1ec23d7c06d0f5d1eae01e87aa910f14e4921486f8a6e25da431c53310c52146242931a907b011497b482983ee0582411c11f25491e762d291bc8baf14dc8fa4467823e45521c9c0ed0f390afe2e79044857b0e4c2eb82bd0bb2258c233883d0122025c04a85dd10e608e415f88870dd90e4e15e84670126025c048809510de0e4c4118e791cb620a4488887310a21c44465839f117d24460488095012e39e441e85e7059a258c73891890f3e1d0c234857b1d1920a61c988230122025c2f185df08ce20a41218e709053177c2f188289047119c15e883d08b6194c04980971222257c43988510d7e1c443b788cb117e3f1c4118e6d125a254c22b852522fe0f1c1e984a5127a13544a5850b12393f1e049809123353d5e1e384da9cdb124c4a8c45508a600dc1e989510551257e4af83930122025423382bd1222177c12188291cd9257e23382bd122220f422d82a5006e24662498452920b0e7c295439388ce0af43298393120a21bc4af883d08b6194c0498097242a030405f8059123221cc42887110ede232c45f897712a614948bf849f09b624f248cc83d0bbe116c05f805900b6014406081b7018a000c0668093012e02547ab8f5b1f0a380c77081cd12323dac0be91229eaf116c05f8021054925de0d4852c92bf20f4329864d012e024404a85e70bc60b6c16889631f0a46243cf874308d215ec7e3439388ce0af43298393120b040c2aa4393907a116c04980951222030405f80210046016c22b82a5125a241443988bf10a20c5c3888392925b1954329892b835224962958627074524163298093012a177c41489051ead20a64148919846e08cc434491190de20f404b80910bce178c4b191890f3e221e3a1846907b624f4443891c90df20f404b8091012a25dc43785df12be08e415f86ed0e8611a41ed893b110e2462465c093012a462a443c65310c920a642282391051214604880950c8a0afc119885090df25dc2f1886e857b119c41e8653012e024415e85d9122211a42a888cb0cbe221a488c2bd0bb217743a286ef0cbe024404a885f119e238a465c3db11950af615e865f11dd24160e68554919f08e415f48cb9222146432d8966910f194c46588d510cb144c2a8486383524c7a15ec097012a171441e865f0cb60af4329886311f6025c048879f0e8611a42a885190a2a24441ed890490c7179c43188790c13146482642bd812e024404a85c50f421e7c37787430c120af241ec83d0bbe1794496865f119d20f641e8091012a24942f485e10bb621a44b1895f10ca0af417e884490cb025c04a86e70f26171241ec091012a20f444388650bc2176c4bb887311d3462411c91930f4121964438091012a24b443285d7047224ac15f8e5d2311221e2f185e9125920f644392250bba17a449591890abe1e6c3c088e91079221e04a809104720afc37387932312197c443522590ca176c43791890abe1e6c3c088e910514186098923291d308dc9124899846e20a2443c8ef0bb6233a233d33f1136418423388870bd24d12233d061267e226c4748891012e02449a184670e7a1e4c8c488990bba4d1642d82ff10fd23a699f889b20c2025c04885d90bca226444388e90f3e1d0c304c60908cd4d0e830933f0c12226a9a0c50b09a94cfe2eb88990bbe22448c4879f0e86025c04885e1110e11a42f1885b012a1e84377933f0af60afa99fc5e310b6177c44885d7113246243cd87810abe15fc11a882ca0c3024404a90611136178c2eb85df10b62264448933f23114186416865b113e4d0444c85dd0bb2176c9a1885b1122221c37482350b661e048308584a6834d143cd87810cb6227c416934110b6179c2f48891110e157c2d9857d20c30f6c442906111154d168c488910bce4d0442d5343812202542ee85d910b6224411a82baa683024404a88e9267f1e8437782bc9d5316a4754533d8066007c123533b8c4a168a99cc5650bb2163299bc62706a145ae24985d10bfd198e8b58662a52308649485335896613ba999c05f02894cc61ed91f2830f061c6cf532f8216155a996d32d0b5616dc56d532d95c216b4661532b82120c4281ec3a3058640f2994d32916ca0dcc4e8532986da0de44de4b819702325c0998a6aa64f32f42db8ad8a64b33cc1ed8ce0a64716942d88cc2a3ef32f48fb8cb6a3af00f48eb515f8202457a80dc0532035091610e8244a64314c498fc4ad0a554c762b78038a6370f0422e8440a6331744907531784460a928ebc0ed23ae01e298ac04f0af60f7a989c11f20e54c4618485e306214c3e085821106120c4496fc53d07524b7a986c21b04c54c2e14f82e09d3f017405d4daf9b5e05dc74f53098e96125a983c023083d4c160e680bca607128c26252a9842a4aa281cc39720714c061208590a5ff0ccc8e352fd897a18a297dc1f309ca05428cfd19f08054be6169801b0052))) (q (q (ReplayFast.packedGroup 6 0x13e48264a7b862a43fc9554a7789f215422ccc40d0b31290e2aa8a43042129ce1b389ba948f185c2e04a45862a0ca2521c10b0c1928de2938628945704c44c7492b874e06a49ab491982660cc48fc870107b21b0424080a103911d1691490608e7f05343ae86af03211cf620e84ee872b241421d85f3075e1cfc3a2873d072a28b453d8a79148a295c53b8a37047215845a54395920a1d1439e83af12320e5459d8ccd17ba33bc62a8239014628bc37f864526020b021cac3af08760e546288b1d177a08e418a89950dfe0ca41ab8ac2872b0ebc21d865d125628ac11c89950dfe28bc1ca8be0945f0c541aa832894570e5459f4951862a0d5411c832892570e546784919920a1d1439e8b690cba0e545ca4745a39a246239ec9050e7e0ebc2f9873d0e8a24ac5398a2f1516291c5438a5f07b608e42ae831506aa46842c1492b8e7e10ec4958a5b145229542af8a42925710ec1d7873f125628ac2af8951161a04c44c48a43847249c49984a2b8e7e0e5454449518abe28ac5218239169524ae32e8a5b145229549b18a408e8b1cfc519865d072a28fa39fc537125617d44a8473d8be6241421d873d0e7e1d146238b2718e631e41ed82390146157423492730b051d1621d874502662c1458783db164a028c9af4b25872a2d42587c3af0be62f6466e8ce3062a4aac31c855d0a621c0c30d910f093e2c3a582c3951a3d1d16582865d188e2c9c29883db01461d12582c65d18e51cfe482873d02660ebc9a4843b160a1cfc5868b2507b6265437f87590996132427c861909424cd41978239163d2c962af8bbb16360c5411c8b8b065d2c361d7934908762c941ed89950dfe1d6426584c909f21864250933506560cbc1aa8239161926562af8994964b157c1d7843b164a08e45cc862b0926114c1e983d50c521704189879b0dfa0cba5cccbdb16970c541aa8b8b06512c961ca8b38961f0e64295473f887617cc1d789050e7a04cc5828b25161e028c1ca813326b234745f585610c720c5491d85310e7d2c3e5a58b0f0ac22e2a592ccd7164a2e2e4ca86fe961f2c3c9558b22964b2f5c9558c42960b04cc2f9865d0a622c142af8b8b07b61d140518b251616169c952923f25052e2e6228bbb1636169c952823924812c160998bc31646310c63883150c6a4a9405185610e7f1be4380866b0d824d6a39ec5f308761cf45c58b05174a2eac1ed80a30aba11a439f87810eae15f42d38bb31706413428884f920822e6239ec5f308764d9c9b4855f26d60f6c9b680a308d249bc39e536d872a2c229b5c39517194da65d483958c56124c229853107a60f5488783950c514d9e32e8b6716de2bfc5b880a307b6169c234927325054d961a98646a6c708e418a936186b64684998492b8a6e0e9c495535f8a621d12949c3d325254d761ab91f88e8b04cc234873f0e8a1d5c36184c926b7465424f81970a554d665f5835518ed473601b802323994d5e295861f0cb14c06178860ca39b0f541e39300a32f016c05e4905874a473448283b1232d4d563c5878d0e061d6c9a9832ea44b0db49125197813e14c42fa8453005643648cb82e4a6a71864264535186ae2b42482c53126a2187c48253518a621f1a9a7c4bb035a14aa9a6c23723794d2e1ed9040a6930f342488452a68f10c402b8436a39b0e9429a82c91256464e16491cd01ca0e941d89192a39b0e94164809f089214d449281ab23994bd61088554a327027c2499192a3df40d40fe81b0a39b0e942aa92f5232743648e680e8845708ac1554f578b622e12436c09f007204f47ab43fb8a7e0fec43642c98592464c1cd83b1074a039429d849308b247bc1e380b309014d165d993438cba2dca99fc023048d4c7e91384c4a63704ac19553198cba31fa072c02b01c94c2e1c38d5c81cb039422c52f78a1e13ba95bc75b0f15464e2499192a4ef0f54928c3c70b1508ae115821d0b19464e155803708b1415e31184eea0a70fbc93a500b83f6047c0d850038f6e1bec3aa832b0c32131a67ac63924ed2ec65d8836906aa2ad25d8cacf06ae2f2257dc4b70c512636251917f20a613123b6c1330262263238ac36906da2bea167c6fd0ed90b2604f844905920b3c4e08029055517168c59057210d0b3e29a81a9201614aa164d193059214d4295861f256e0b3c3878bb1052610ec2e287a10e2a44645fc865f18392ec667a865f18a91c3e5b4865f17250b268c982c90e1d0b3e29a8bb085934adc164843b0a6a14ac30f8bb1052617143d0871522320b3c32f865d18524bdc60b42cf980a196c60392f717e90b2622585350a56187c95b8bb10cb20b2480182cf0cbe19745da92f717090b3e5ba865b059e2dda801c53524a214aa5d8c659058a1832387d193256e14d4387852a859f4bdc32c82cf0902101c01082aa8e1f2ec424f853520060b1430682930e1e197432f8d27198a4bde28c85508e1f300c52f8c7f062e04cc32d838d19021c3c37e87570656131c1a984f90c91442e18b86370aba442a978c3ef0b212ec680182c50c1a2ec2977c51b0aa14ade29a852b0c3e1f1a955c35524754a961ad923aa51708fc2c85287952204cc67c52778f1e1e6a8c9c449013e0e7c8cd9192a4c707d41084bb196e6197c5d8524383ea03a2912c35b178d482e1ad837306e2267a8fcd2e7099547d611182aaa337036c1558033035d) (ReplayFast.packedGroup 6 0x23fe1d38a09115324fc45e88a890ef24ac68b8ced169233fc66a855f09420f6c26287590f12160c11a8aee8f4f1e9c1d3853d221e17ac3048a0910ee23fc48b88bc91ff0e9c29e910f0bd61824504898d11fe22f243bc3a70a7a443c2f58609120622f2438c60918591e9e1d3853d221e17ac304892b1412243445e470f87b63222072c3a714121c3c43893db0f4e039432f83af12ea22f44bd88771156253454ac55f0f3925d66938b531a1e4f345f9855f27551e7631d93a912a103961d38a0910e24f6c3d3853d165631646408c650472157c1d78bcb0c760c543ce924d19060f64072479d91f21e723d3c89d16ee197c45e8bb48f3b18ec18a87a727ba1e243ce8c7c92932ddc32f8bb49153316432f8cf890e324ac68b8ced19fe157c2508ba1075e21765f293ab23251c3e495934f074e14f431593a5075e4e149cd8629152a1c3c5a38b9f10ba197c438894912ea4edc454485d90ba23b445193b711b12e7e31583af12560e9c50493d927ba2e7c2ba8021080e2f5a5a3cb470cbe0e9c1d7853d274a2e145cfc51925492d1e1d3853d274a21f45ba8b73094618ac314855b074e065c50493dd199a2dc2387ca95074e18ac1d7853d274a1c3c5a38b3d0cbe2c725a3c3a7269e24ac9c2939b0c52156c11c8b470cbe2f7c9d78ce6968f0e9c504934f12564e149cd86290ab6315c4698bbd189a18ec18a84a527ba1e9c62987890f391c3e1d3853d274a1c3a54ac3a712560ebc29e93a519d62e7c5f18a9504722c8432f8b4697c731ac32f8d14952b4f7c32f8cfd152a2f8a9efcbc1152a316a5cfc3a70a7a4e9449593df0cbe2e7a9efc92b16d933ae627865f19d522f629e88bc999b1694666939707b210ec49653dda4fe17f48ce53db8946129467453d987960f544964bd797ae24b29cdc4bd07960f4c496c53d08f2073493f492b874e282429e81a910da0ec4437892b005224b4823939b01d123ce4798ffe87cf0f9c26d53d78c0e1bc298ec6290adb15b498e43ed8bc20fb423b53cb8c6a4f2a9eac3af07094f4e637836915dd26de1aa89b712c62dda072c5e101c94f4620e8430a79f42dc24b53cd976a25445f9533187b64cc495b93028c1f183c2bf53cb862a0d6c335924d0af21ed4194857b0c854b3e18a835b259d4f2631d924ca78f178480353c5a44e13223d6c63b062a1eb29e1c3db191d4f0695b9330a77f1f0c19553bda09a1e2c9ddc4f927731d6c98153b784722a5618a855f094218ec30d870315294e3695b91f2a1ff2eec61f8b670c76129418a90ff27194ed61ec8ccca493492426453b38d224ec63bd8546a69f0e9c019934ea75f08e418a84a50c7643fc51753ad8cd61e0c73053ab8c764ea618a90fea197027c86553a782620caa3c7c3150c761e3a8e4d1c902c600cc192886ca74b178488753a38abe170a1fdc6ef0f190f9e1fd83e7266949c693887a8a74308e492f539f8b662b029cec10703c91aae37d86aaa7371124296539989264a4c22c5397a2fe4e5647985c0a72701d41715391806e12f29c7c4c9256e4a0a232c43f08c94e364e98b1b17764e2e1ac8b3b847229124c6c43f07b64c0c4c68759032e1e5459d83a2a70b21b41d1803327094e26306903708654e1e1e78426a70b00dc25e92128b0b4adc2c2538387b63332915c315094648aa9c0c05902854dfe1be8646a6fb162c0318240a6f7048c0b15379896a18a29bbc6990e552f7618a823317b94dd6934858aa6e70fdc2c7474582621d129b8c4b324814dbe20e8436a6db158c2c7536b8bbe3d4a9b4c5df0b254d9e20e85a2a6c7077c0f18103017d4d7e2518ffea6b7008401b8402954318b42b1862894e72a841b08a7295432a841bb8b54a6534ca45c389f306d630ea9acc36d06e226829abc369135126de1aa89b713760d844e34a09813600bc4364355a4160d5450440e581ca11da9aac5610b852d5e31a863316ad4d462db85af17594d3e0d2886ca66b0c8c1928038a637026c04c81e2a60318d43198bbea5eb0374186435586da0d541b589ca94134d445e549f5941210fc4fa52a586fa1922923c62d248d49de1fc83c708a549ce1898328a4e3127c30c931b09b549be2ef910ea4970974920c5a32453125420f50538bca414a8fcc62d0bca401a8e6c3c708ad468602c80ba872b178c3e341aba4ee114a015c0e5005606ac1ca4f1d829a3c728c9cb4918de25445f24bd98ac23472521c035004604f2436c2a5074506ae29f85e10c5e401c3e3853f0bc215545ec80e7232500ae0728863095a14cc9a7852b035600ac2f08a428057464c22980370056008c436519381ba4bd2736d241066133be27c84d699bb177c8e64cd78cba3152623c65d17290e562fa845481cb0e5462385e10a7603942aa849317b13336941924b0f1524161ed890498f3128467f4c47872a124c22a4a95a6ca0ca2164c239046e2a52072c5e1072a039404f82c9076231162fa90d8988704c42634bdd86ae0ca25ecc0e5013e11648b880230206270405d42c9a3260b249354bd7892611625d2c0dd06112e661b68ac8971714ec2a84b4b89ca390a496c6531cda24b21cac3950ca619342f085f508a627f41e9852b073a18a259dc29323092c9691484ca961b1df4398490582664d548f94395872a24145864b0f845e0f648fc4b0d8a6a1834582d04f0aa92a2e1cc91b6950f)) (q (ReplayFast.packedGroup 6 0xd741af89a8933f272c1ba8ab686c30de41b08377133d0a26144828f051609e46f84f838a7a443a7abc11b023a18a2798c5dd0cb124de2a189369cdf31fc7ce827b1c0d345e2a191589a2b14dc2944cfd91f220cc2d788e699d70dcc9ac44f3824213ca66ac4bb0a55333657e8369190531fe13a828d1be5316e53989b6924b0ea414f8c5b035214dc4924c5ba3f215942ee829f0baa124c928845097cb17741d48be38a7a19625efc4a50a4929ce9058a7297af2f5c6164b21964231625a2cb4509f62d1428089d697af274427e8c2e92b7256c4378b738972114a5abc4ff14012d1662684ff13a92c8663284fd13c1282632e8c2e925700b43d048838cb621de32e8c3890c713e41eb43e793c2197c50e413b8a7a29dc072c53d0aa2218c18e86270276039431783a70a2614248e483e7278e256c43b920b0cba30dc32e83a7239218f41c0802b16422f5c7988c2f177205344e8487794e618f41c0865d268a2db45aa89bb16d62f5c015814d1e610f9e072851310c60c74189813b0c5e14f41d386590bd621dc9058b7307ce220c3db865d102a2d5c321488382564b0a43bc513110624aa431cb45141203943178877278e218c9a7813b0c7a14f48c783b1075e059c90583811e6a19745ef802b16422f5c7ef4bdf978e27740a68c6097af157c21f90fe968b03942898a0902760ebc9058bd70cba2f7c61b4b21968a2c825efcb1917be2ee25ebc0e50a2604ec2da865d1581282643b813b074e282432e8be2975b169c2d88bac90ef0f5c1d7887696af16c461c487782762eec09d80e50a2614244318b5717ae196c32e881518c631b45e48b29094a21da5ebc55f0b622f5c6548cb318724ebc5e94b57875e04ec31e934501ca04ec2898f570a122d5c53986430f6e1e1473088830c7a0e041d38a0927ba0c2c1328fb1154e09a47e64bd78b622cc25ddc65b26312dce32d891a8b8f0a4c2e34b5b856a475a343cb7712c6271a2e3c43b0b8d175e11c8237153d04ee09d83d78a7a1542191c3d7266904ee2eb80e50a26145429e891f074e04ec98d88bc82772d6c19185d7054a039431785150a7a0ebc4db83810a26247c1d38659071204ec2688249036e17cc45e8263013221ec450860b04721a1a5adc3a7141203942eb85130a2a247c45e46879efa3e247378f831f1e086402486868baf039428a853d0a26247c1d3862f0cb217ac49585d6931b157c2e0492b8a7a0f9c313895b074e0ec41ce904724fe14f4495898c87cf189c1d3931b07cd263626881d508f124ae24990ca8baf039428a83af074e2824289891f24fe175c9ee82648baf03942898515075e26dc18582430702083c04585d71256197c48b492b85922dda2ebcde91efa3e247c98f9112ee181c56f45798b6a16c456f40e581ca24ac313831d0bae197462a895b0af1175e495831d0c420c4c31380e50abe263432e8b73278e175c5ad8bd709462f945858bbb04724cc25ebcb211782310411c936096e7197432d8bc916ea256c5f284a318d92d6e5b68b5516ce128c31a924e931b039432d865d11ae2d6c62b4435883a143421a492b931a039449583af17ae316c32e857996e631ac5938bc70472489418a84a30c6a0ca438085792771316e32e83af1256316c57f8b211616128c5f24c5b875e24ac1d38a09168a128c5f18be5114622f25f2c55f27952f8e43e88bc968b2db45e08b4506b62f7e18a93a097af03941d38a09131a19745adc8d311792d162da8ac6952b14349e8498d925603944c6865d102a2dd462b8c6d18fe2ca411c84a30abe4b3c1d78bc8931b196c072492d8cba196c59448ff8b6a2b3a377c4a30942316a1aac65b0cba315a072c0e5131a1bbc1aa485d87b63242377c621278e0c7419283130c4e0e9c4ad892d16b61bbc42e83b124fe083c54a46ef96a2338c68b8bf119020f6c377485d8abe21742518bd7168a2ce447f8b1097af128c2af823911520f6c5ed8c4b0f3a334a5adcb8d17662d6c5d083db0abe128c92686390be62eba496c93f128622f21aac0e5131a188429e83a706aa24b25cfc50d0ab10d561aa831d064a189c1d383b1073a411c54ac53d0f42057c5c784f7123e0b8a1aac31d0626189c4ad83550f4f349c32f8c8086ab252454a855f10ba4f6c1aa87a706520cac11c813113691e9e1aa86f90cd64a043d3813113c1217667f84a110b92a566748b3f19ee2f8462c8ced094a2a524c6c31d26fd23fe1ed93c88f4300740a1931a8ddf254491393028baf189c4ad40e5874e282407291e50f4223fc37780e523ca175c4bdc53d171d175e2eb83a7196a2634648492d8bd6196247fc0e523ca23fa377c6ef01c9245e5a98239176922a69c693028ddf0e9c50483af168e1bbc3d0c97b190222f48f446ef874e282429e8b8f075e2d1c45485d7196a49fc599855f0dde065c0e69397122e10ec3d093030eb21e248f9823912911e861ec892c8ddf4d3c29e83a710da0e8c010829302864e8c0f187a101421bbc4678b86968f47ac92949758a32156248bc5e1121b00ac81349038e6e1d2243bc55f04720c549d643fb9d520fec93347a78cbe25d2072c3a701ca1e9c43b93db120624341d7891716a232046718bf107b64c7c4a849178abe26346258b3919a61e745ed490d99d22cfc67b8c590abe1e741d78be0920703943d38877074e23fc5c6898d2689) (ReplayFast.packedGroup 6 0x18ac3178c9f170e04cc5384a138b56284aa3ec9c704722852a3dca7f026228faa3cccf128ef33e42d28cf2a8eb197c63b5473954e04cc51054138c5628640988baea1670134a094291a1660a42a38c0af05d1452e31783a9229551be11b8357062a497aa36c5e720cd51ae2f3858ca8d312cc1e94fa38c5a427c23a85e7242938467d18e111bd93e8e7d1827304da3e327d1cf8104fe3e8aa33c4090a2610125d5c06728cd2c0e5818b5f052a2eaaa33c06900da36faa32c06701ee0bac34854618a6214f40d853d38ca6195c17244d58a8213527a8c05127a528de51b83a29a37518468d81bd1ea1518e2f28592823b046408e852aa68312ac9a041df8ca2193c0ef5461837e346a96bc0430782118496b93fd81da01f213ec63904a24ff2138c27d28c209c47e682691f615186a30828104de3e72a30cf8904ea3df213ec27d05160a1413c8f7a84fb09c4135827d1f455136144896284e33e347c082711f253b1629f84dc9ccb399471d4e579cae38c2759c023010d3ab67208eb303763b12732cebf03763ab272bcea703763ada68dce650372395a578caf1289a2bd457e85a515f12bde57a8ab104722a7a579c233046a2ea2578cd1b15ee2bcc2d58af095ef169c2d88af69a3716bc2da85b71a355136a268d210b5a3472a26c5a90b66349292bd25701d13cb6020944c9c2f0a340404e0d808201ea6e2ce0d1b8a05d40b98e169b8b38346de818d1b8938360c5818902e23cd26ddcdbb031605c47964dbb9b7605d47064e71887e39c2a2fd06304c1517608a8150a8b73d5c09e5459822a0682a2bc1fd073e453aa2ac51d0a91511e29c9446a8a705c475054519d423c442728f06a89f484c151544d84fe01e2a25c3c309161042a24c03d00f5511e28a8552a797028c4da52c586360e3a0bfc17f2589369674a93cb1b494b1610086a5258a3762a22c16902e638da393c7270d11510e02a8247048251062f3858aa87f0ea42ee8f82a87b03f4103543b8446097a9abc11f26ad50e60298142a86f12441e68426a86b45f420894338022005c12554318caa18328bbc44d22ed50be298852aa85b07fc0b2542b826648ea517c31506b61d123e1c7c3145d50a628a904c967309741204b378a72219259acb35166e197c58d4b358be62a6459a85af1672182459654279672197458d46b38a8e0684359877689ab12c426a53fb8abe1e243ca93fb0afd509603193189f2301dc7378f90809f07d40d740198782013c00c542383a606c2347c0670d1d508604e809905be20aaa0fc03f022606e407a941d83424ee403d531588ba4c52a0dc1f309c64b0aa0cc48f224d505e24583c3081d50560f78150a21b07cc8865413877e504626183dc9d2b05f40b88e94a81f03dc03e5169846e45a2a06c67900f5502e82581c2a813174422951bd8b4e46f2a03c07500e63e9ca02c4e51f5d500e0b581691bc1500631283508cd70c5c33553bf862a4efc19d53ff89ca1e929fec31b066d4fee9d1822f05260b829fcc5e725e74bcc2c853f78bbe4fd61f99274a7e711542f09170a7e316841304f69890e3da289fc169227d345e05c8d1687db14fc1f64e478bca391a822c3a520893f1e0788fc692bf176c4af491d81de24729f7c531236d069e29b81a68817179c20551af8a6646ba968c1171051463e29c918ea26301ac968509580d2425223dc0f5226111e623d865308f144fe0f592c28f4b05c47b490310f4a0054002913ea7db14e42aa53eb8a6215529f4c2030ed14f9e2898552a7cb04cc85753e380c2100a9f0d05f209642ba9efc5f501d11da6251812f098e1da482f4bc78cba2f1a9eecdaf1de2385c0b58f34a7b7017403081da88ff026404f847e8a5f026c04f852ea7b3056c1a853d3820202fa9e8c56707d6162a9e6c295223149469288592a79705f40b48dbaa793197448f53c789fe242a9dcc6b30ce94ede25184c8a75f01840a152258ad24d3a4cec2ab05cd0dbe1b7922519d626729d6c36713414eae9e98ba0a7532db41b88ac685730a5415c53a58b5e30d275ecf931d120acc7e14dd98d4a376475e8da6911322242e1539b8bbe44aa9c6c3871f113e2e38187bd0c8512be1f584af09b53e1604d809d074539c67388f8b05623e1298cc09f26314e16865937c99ab035c18441a7834e33529bec4b30c51337666e8452a6c30a541c6535980ae02229abc1fb02c143fe2b2858d263643fa9a7c5df0b1924f6024893c8553087415453318c4a087c9be4daf9b5e060c0b68dc4a63f07f43845179806645e298dc0630b154c661e38038a59f115c2b383c70b214b0e0888150a4a3100c2b3858c97672ecc58443d387a61142927c351249b07fc0b043238c4e1894191522599d626ec1bd8aa4a42313949084ff785f63fda63cd3db18f233b28f5c3a717c5475e865862892ef00fc03d496392c637a44bb8f7c852308cc14851c98466421a8c9c35122b3048c3144bb396c60a545d950ff8aca1754861858ca1970c7c8654b4589d218a24b1cb4512c5432e19080389f43371c2728e209c1f383c7d0828d1bf1383e13a827b1c1d2d1613f82691be52c865a28b209fbf38647c8cfcd04e63ec226bc4b7064218a209cc541096200e409c84d69f1f02e492249639f3a25dc7034687864e18a21b7c68706de258c9ab436f95a20dbc4f0499d92c60ddc4ce499f933e)))) (q (q (q (ReplayFast.packedGroup 6 0x451400e802d027a41341a187d1112e1f2444685171026066c48747d181363d2c7298ea702fa1f3a3e1c099013a214c172471983324dfc06b8309051e0a1c146801d005e09044b087c2891706649bf86470916191c146827b01be035c04c802d003a026c1d4813d04221c64169880f0fa21f5c40382031d76398c0de8f4e8fa30a3447e801d005a04f43e88203025a3aea407c0df01ae084400e802d027a026404d8881101e1f740968e571d760d1c74a471981be035c108801d005a04f4143809901361c64440880f0fba04b491c8ea48e330074016813d050e026404d87190fae201c1018e5f1e9206f475a4719850e23f400e802d027a1c643e8c6090fc11c66101812d1d69122e1a187c283334dfc0cc83af10610666315937f0c8e0d4c1a1833d0e321f4441788370666037c06b809f0132023c016801d01360e2441583a90ffe04f41088203025a248c72a8ea31c5a3b0475b848b033203b42cb82ef04b120ae32b865506a6035c04f8099003a00bc184882b0482211ca14860908fa494238cc0e101ae00740178f8510621c64329931110a620ac120884729424acc92385fe908f20bc4188317108e224c19486f90e16446442785f70bde52c442648538132007404e802f0bce091c16f4719905e0c5c41b87d101be026404e865910a60b9c9e9822f05e24c3c19491450df61ffc38c82030775214e41b80d70612197c30688528f87035c00e802f0612090419bc27b051a0a1c7bd402581be1f0c1da811510b20a3c3e1886b004a037c07080d724ae027404d903506fe4cec7c89311066d21ae01280df01c2035c92b885906120dfc7c847c38f86045442c827b051a0a3c14b897f013a0ebc46388a10752026400e802f22aa035c435931117c521ae04c809d05ca179c2f1886a9143035c04e830910f60a547cc83431f6d1f0e08a8859051e0a1c146827b01ae007401788a1118e24543e1830904823dec4b0c3431f11245608a885904f60a1c14780e101be009406b801d005e495c1bf8f911efa4c44184824725660cda450c82710b2045414782871142421c37c870b1c9e42b2375d1c90dd60ae214bd4a112d216a42d989730bda261208ac115052e469448a8115294203842ff4897863a3e1214bc915022a18b406f80d7005a007414b912d06124c3c45a813d12f2208444b88eb0fe204b44b04979803a00b409e802f04c2362447ec609102522d61d491448f93182445a47c3813a026c3e442978f86035c04e809b06120a5c46387c9863a40d214bc387022a52844bf8859122a34ac47e88a106d225e414b89730f92177c300802f04c2027c6c58d991fb1362e04f8099011e026c2cb8e751f523d642458fab01e6117c7d781f12199362604c809b1b164b044914979922a25cc017826101ae026400e809d013625e481087c11caa076c4134d2b81ae0c4248ac7c3022a158c48a85a2928f17cc18849158be61ebc1a186468f8704544a389150f8633524bcce010b2e37ba4b0c2031b411f0e08a85e726fe0cde04c809d115a25cc42c88a1136e23f431c825111760c541d282e7066e08bc3e1495da4c2261248ad12d1229248e72c8e64922b045445d8923013202742f3891492470074017824112464dfc43d4947805e097c9594923813202746c889231b1e0abc6c9492385620acc6f34915874a0b9245dc0df0769229e717857b1c71045689688a7022a34ac48a94af0b2e00bc3238261068a22ec6db491592e6182448a48c19eca378a453c1151a5623042cb895d12e6229c4a385111229229e2cb88a701be027c04c802d013a137c0b387f1029a36246dc8dc109160f0c2088731214641d43a586d10b66370c079845f093123060178263118244ec6db48c1805e098c45dcdf90136372c0f7809f1bee0f0c24584e50a3e15343bc90a3081d21d6851841090d737944b44115822a191c4b48de5295a248a3d7c8fd0cbe261208ac1151a55092e3d790df0345045604e824b10d6026c6e6837d0b2a0ccc1a28db9022a445c702486b8bee035c00e802f0be60c441be83af048e026404e82df10ea213c2d9896110d60a5445d484f909e508414a883090eb21d44bc82951181092e0178deb211e027404f8e03013637442ca80d7011e37dc17782190be638940f8848f049609d41888e0a9bd7027c04c8d9b01e6388a6f2d223130936466c88de5056a37f26e7c4090865366604f8099246a256421f9027126134ae04d8dcf0132366469580df01ae007404e802f048e37aca5982df26224c3c1738ddb075206ec403881d046e1ffaa59c0991b32027470082b319aa20ac1408e08a963169442954af92d216a442c54ad8062007475c843728ce10caa55c6570caa0fbc240859321422442a54d1ab08f9529e2f2858aa94b178c887478f894a10fc3c7879b0b81528e25c8528864b112429441ad806a0a7c192911f206a124c0d68450a943027404f911ea517179c1ff928aa08b0a7c1d29045293f0b9c08280bca93b0f6c941549b82622b9aa4ad4951729526632d8b74975b196c4ef4ba78cba26ea5d1cbad174616ac5d35497822207cc0a8549587b62e32969c1b725a5524e30b8328a9230e1c6be548f89f2522aa46d0e1282d522e3278550a0ef41dc2be5489993a196c64f54878e521c7aa42c46d08114b4e079941708be4b4aa41c0f90db1520610e9424a8ff) (ReplayFast.packedGroup 6 0x357c69888530f5606dc0df8d41111b01840a2484d878e52120efc84305aa357c6a88853003218bc300884d00f600fc0ef484d911a19f2421c0431086213416a885300f619f416a8d650c0222363a887b11acd214e3158852909b210c02180190c02213469d8d31108e220603d867d0ea221ae3d88d3c90b31174811484d80320ab4021862b109a35948a88683215201ec429c18926152136021862f108e01ec3d58675036e06fc340933322a2351a423c62f02fa477441048438c5620ee1c3836f1aa520de32e8aca900f18b4317802121cd1f5604c87d705cd077e9d78d40803318ac1c3862b06de009c0168c4501ce077c08b8d49023235340f7862d267a35744038067021e00d400f8027005a193c317861f240a35ec29581411a9a024c327862d0ca218bc0db81e1058e02e46b6840908a2085c6b88d750032147c35b81a083bf009c01686210c3e0c1c0ef81290faa07f407447d59086201c315836f070e18b499e8d5d1aee03e401a801f0c5e20dc2038d71242e35f20efc8430c560e1c316933d06de3574410811f03be07dc41d41df9a9a18b43178d5303be06e43ea898b046e261a41dc027005a0c1c41d4843900e18ac1b783871042009c016830702d605f46a48d53107f07dc41dc8bd042120de4038041090601dc01a801f0c5a18bc300849500f619f43a8849908b6373a413c62b06fe316c6bc48218c560e1c1b78d42903b03e424e909d00f5201e00f8307100d206661988138cba32f2403d01f0fe5199e315807b00fa060c143930a849b019c31590a32152199c208807b00fa09342ca818304c20e1c6b54803a16e12623ffd47315a91fce315838706de34a23f8c37f18b635f23f7c037004645523f5c62f028208441c3836f1aa605f46a147e3802a103a137c26f1f263ec41368e1884df1f8c13d826f1bd11f8e7be82871be51f263e48f81051e378a3e4c283050a37ea3d7c99714f204c451d4289851239bc7ef47919006375c6f046a58d4a3d8c13d8dd28d4b0a1c1378dd483b7076c1d543eda5760fb46d982731db1182e09281ae87db1ebc13a8da2866f38441f68337118114fe55282c915910fb67088281050e09bc6f842059d522b020bfc6a51bb205fc6d0816d1b690676084808a822b158491b40e1814604cc0e440df894213ec2634031894604bc26340258062209c01240318f92045404f802d003a00c444680df036e04f40708205033a0fb43f042058f9200c400e802d01be06dc09e811501c2081404c809b025a3ab475c85130c1614fc21f89008c171f24012847f8cba17bc4784205822a13e429c8558833b00943f587e3087e1fcca50860a81c3027c04c809b21de20647aa81bf1cb5037e01881150132026c07080df03b61e8440940df806203843e485df08fe5284446862f022a009406f80d7013e00b400e809d013604f445a91eb100e197443087dd11c222cc478843f052a20bc8c78f6b1eb6021c0b088dd033a380c794814d040903860188115004a03842a0865d27ce2332070c791004900c608a8025013200b400e809b0286076c07080310f2320742da87fe8063009431f80308c171fbc2f685a70fe100c604d811501320074016814303b61fa475680e10f92045400e802d0286026404d81db0fd220640188eb928ce1e448f6860a8f23026404d8ec31d6206ec71f40e181c218fc01240e1804a1e442d78595022a026404d801d005a050c0ed87e901c200c401787ff1d5a20ec1308e570b2e248c28684269033027c04c809b21de3aba3c8c1150132026c00e802d0286076c3f487c90f2220642f98938903300941b888370cba23aa3c8c577022a1f2430080250b721e4484586410132026c00e802d0286076c3f488191caa1b4472b8843005e20dc13048199042206441bd2ed161e4daa417c3f32362221a29fc88d0a26243a23fc53f07f211fa08ac025022a1f0a415c3f326811f463ca8a468f4314e4289918c8c17009449385b5107d045691a802501be035c75c87d104221f5c4078115074e209c32e88e511a2169c47585ed013e027432e88e111ca218445988f1047248ba08ac0df01ae084429e802d0f420454317860b17c5209e32e8880901f026404e91288faf00740178246822b037c06b82110fa2007401787d704920ea408a47d78fa23ae491a80250cba17bc3eb48078cba23423ebc09d01320b7c04f88e111ca23444788861110208e473847d18bbe52843168eb9246a009431e80df01ae027c04e82110a7a47ac32c83a90cba190447088b311a223c4430843f052a0e1c7e047c9804a1f0e32e865b11ed148621f93950a411ebe13d828d1da10a5e15982b11d99009601280e100620a5c8f28609083d0a5e14b85f30f5d145e2f49008852f03844b985171d7224c43e188ad005e098c04d802501c200c421393ef12b225cc04f8859052e09444bf843f136e0dfc7d447c3813600940708031084e4fbc4ac8973003a00bc016902f10b2257414b8eb912fe24c42b0843f075e2e3c8c788c70a7a250c9cb819b104d1c6630686530aa1145e4c285a512d252842ff448b807a16f49fe81998e2e19f208ac099013a4882012c11501be0264016801d01360094315937f033209ec24587190f86191c9879145027a0d0c28b87e91cae3adc3e78171068a3a4a28bc19904f64dfc24587190f86191c06f862b261e)) (q (ReplayFast.packedGroup 6 0xa160848261203e391402a805726da0d0c02b8055114e38bc71482271c5a38dca228285134923ae08590e88b73121c020890f0cfa1d4407c86030939103624283c108850b8e1428e44844f0b8c7188e45020e23dc71a8275081a38ec51d8e33011643942158e2f114e0b7c71f82af044e181c2c985df1539103672282750b72103472045b99c8a041c04590e51c7e10b471785b91c750b8e17190208b7316e420688ea85c7391402b8e3900aa38bc5238e3705c60a1471d85b91c7d291e1a192ad20410b8e037810703f200941714a3b892a041c037927a84b70034007825a912f07ac3bec34f1c511bc604a85a11c7601b472280eb01ba036c06b877d1b0e041c4c38e3f1c5a38d4243860705d60abc14088970de11df672282870ef928b63038e3e944f168471d477d9c7e036c02085951a5a168471d912309be16743be8167869e059c4fbc12122b126fe4ae8e3e8f7338fc4ae81091b0e38fc0858e2d0f7238c44fb8e3b137e09824fbc10b1c5a04246c38e3f01d62d2c3d249bf81d604246c3810b1c5a00dc0b881eb01ba109c26f8e0d1c8619cc3ba854a8f730254177826d12ba1ee24c5c15f1c510a6617582af21a60a62273c4df09ca139a0eec1f303e207b47148e2b03ba38b2133c7290d3e099c199834f068638a471b817702a5099e7fe82671c761654209418d891223c2086ce450c0e0bc40758201021a265c2168e291c8226fc71b818d0516262a4dfc345262650ec7158e31012607a403582ed1c8626de244900e932f042471a89971c8a09d414582811c6226be71b90c11c5d265e0838e2d1c7e042471a842d1c8a390430381751317269c30689898ca615624c3c06f021203a24bcd0eb0f612586147841121c202024aec4891c8525661e591d0928701cc6968f2d00f238bc01d821b008600e41e58e389273165c7224927820e478c6c3827f1247010448744e782ce38a2113ce331c5e38d416f82af124508966968021006e089c11284e7020e155a491c2811535139e21684e7083e03740434915891e390a47ec1f31c85020e0418260912b07dc87145b9877e121c01288f71c6a03fc30385b9081e23f42498e3d10b2225498a48fd820e43a43becb4b1c5116e62bd83bf0e561c8498a8e3d0e621df447b84931c6a181c47e85b8921f03e403e48fd8b2e38c403987330cfa00948b08d87020e480a463c8c7082123de696843183f24c3a206c107081a13e447b8431011523de02b902091e303fc303849c91d7390480e8e3884d30abc1348302918f2c342dc48c18856023245ac09525c122b671991c71c5522860128e44912f07b472148938006003c83c48818856021a435d43b1c65214e4b890ac909b0e5c1d482a2908f0ea405781e48ccf199c423837306d6312a423cb6706f22e32421cd1b1d55139e2738628907f20fc6ef8f7102ee3c6241fd2c702f2063c78a483b98b2298c0998b7682bb057427847ef8fde20ec5168131144d20ee096812f16011fbe4d78989026626aa290c4a50a411fae2a184768ccf27e44df836d13a509368f68efa8343068478484611c7d0686231845d1c7900660d087f30c560e1c00c87ef0c9e18b431785e30fd6354c6a190371aba523c6bc901d21021ffc3338d7d1aee12042bd8463199627dc0988b888033006412647ef84021fba126c62f2871077e243849c834318ac1c381df058e02640d080190c5618bc18387ef107620841b78d6d107e35240b58d7701f2093241fc09900e220fa126c0671af6122412686731c1909366bd81f30222025434f873525864bec1779407049a35ca41dc1d50289201e32e8aa48fdf193c2aa47eb8c560dba0efc7ff0fd60c1c15687ab036e18ac317838706de05040ef88208fd7201c07c81a1008218ac18382ad070e0dbc3ff87eb014a1a0c854807d050e35f23f5c62b06de0e1c31781b70fd6050441081bf02d6354c0fb8d4883bf06fc0de8d5324c635320d0c1a103be1ffa24cc0630811077e40381a10cca0b0c3f7862d0fae077c00c8307055a180441d849908c6199e3158666893303e4315862f21760e4c344838706de477424c483b81f218b4315862f00c6102422d90bb07261a241c3836f275e1266410875102d612646a4848321d1201e315838706de35da3ffc62b070e0dbc69b4667870e0dbc6b846658c560e1c1b78d5c834306840ef80750132093624a92048343210c41d82d503be01dc00c862f060e18046b08d69034210cc12686651a82051602c81448ccb18b4317947f170216d43ff424d85aa358430083070032077c41d88431ad206846af83bf00860b1c6ad8099039a07546a58d410226199c33a866503f235642fa90d68343121c16a82c71ab6025402e88471ac60f0c426880722e606dc0e681d51a9635046b38113007e147c0f8824d0d6a0682426c62f08b602e424c81450e963504854803f0ccd211e02e862d0c5e2132421c2d51ac920ee16a80f91ac9077e0ef80f501da354485a8d2e83bf210c00c862d0c5e0ab40ef8d651afe355c85a82c300c6211c69d87ef25b642ea0efc843003218bc15681df10a620ec6aa8d39108e1eac0db81bf2666351241dc62b107618b40318247043618bc16187ef0812116c00c82ad0c02211c4359333217634b401f888090d70ab40db87ab1a6621ac3a590a9010209ec69f486b8c0221aa429c62f1aa2) (ReplayFast.packedGroup 6 0x38c401993f081971a446c38155206219e435390750192111c2a68e3501960a3a348c1550d521d442b5ce3f17121b5c71a454d8192332c12cc25900f9111e1398d1b04b3001c12a415581aa38a447e80d51c520324087803502aa053c26f8447084e361c2ca8e3f1c8a093c4ae82590b4238c212cc27b11260962223c227085a25e4716428f81aa38a4064810f004e00b404180e9130e03ac0858d871c5a05c40f5814f212a068e81880032819035669d802d004e020c06a80e901d60a3c718806b023e38ac0498123024203240878035006634b43148e4303e21ae471e848d0a3e1a4434986950d6e1dec83a873b034615341c484df088e0aac719911520dd111e2df856b088e26941e18e3a9a7700b406a828f1a7338c469bc6f11c891ae62e686b89a67125471d40d5851e38c42cf848300d6047c71580930192124c7218e3d03e2147c06a46f1810609d413d8e35130e361a35cc45908a614d4295428f869e0a3a2cfc24f1c7d0e5e2cf8628819303242fb839700660982147c03304bd092e35c815481930e5c0878033019212542498e3b1c8638f4125826306660a3c71484e5221a1ae68199416851f00cc1cb824b069e098a125c5fd01930e5c06980c9006a007c013802d0066020c69680e904960aac71982eb1c6a261c0858d871c5a09842ca859d0b421bc47228e3b1c5e43048358e370666475c1a788f703120a3c0938e2900121f14715424b805a009c1cb8035003e00cc696933504960984222c59d0c51092e01a8389072e043c01981230976049c71484591c5638f422285950b4238ec1258e42888b0ebc13143978192043c01a801f004e00b401980831c620bb41778e351c6638fc6999205130e38b46c38d3707124cd41cf83971c561114152903d21b238bc2ff804104da390c35c8123097638a422c81711c7a424c9dc81a28d73165406980c91a5a18a48a68e3b22da441471e845b13f911167218e3105de38cc2e88e3d0b7e34dc1cf8e2b07120bb471a8083005a34cc4c38d87004e48147168e3f01a6033c087851f03461ad435c90a90e761dfc22384450a8e00241e191ed09be38ec8ba819d1c8134de71882ed1c6a020c0168d33130e361c01392051c5a38fc1778e3301a6032401a80331a5a0aac2e783b506422bec69885f71c86048c4d28e2927fe38ea699ce31092638f472182ef1c66034c067810f006617ec1558389073e38ac28f81a30d721dfc2a44d318b9e18a2697c489010634b4989834520e638ac0b28121096e137c2758e3b0c5234bc71e851f282e4ec43974d2fa0e600d4041834502ca4c4c24985cd241d34ae0418160936f07b44db4d1b84e6503a622c98708652e267218b0d8912229e4788e449143121424b46d7892a020c450898681f70bb407d81eb042a095c36b90750ef6390c2449295116a025c7198e3d0ba240ac66f84df0a3a151a254c06f0106042445081e7a7be0c420cec0f502a7062c03d40839c7e257471f824f03ce054c0fc8e2d114e361c0ff81fd1c5247547218083033a390427181510d521d443b387b10cb614120cec8a71b0e311471d842d1711020e2548e3f049e311471d80831c62079c06d81751c8210b4858819d1c5e4aa471a497982ea3902453c1f91c5a38fc12780831c62079c722827b1c86229c04086790cfa1b2c3a889788f7f197c3d842858ea2125a127c0f901fa0a120a9c595188a38ec0a98d87049e10ac7228e390952311471d8e3f010638c403581e70f7e50dc26f8b0d0d221cd43bd8747092e116c806851d0a8e390a586cc451c760f340418e3105de38cc0fe91628f7f38fc0418e3100d6079c71e81a10782125c3a587490e8e1c8c39b8735262a110c17782ed1c5e16fc7198e3504a7087416182a4849f311471d80e701b63acc21041538b2a311471d80831c62079c07381530f7e10848d583c51c7a38e404b804319961a3a0a9c0831c62094c12788a7118e054a3dfcd1b1c822c343df8e449a37311471d80831c62079c2148e451c7209ec02184a90d1d311662281ff1c51332e13d8e44988b2d2c6224c5b885e391487d8e38988b311471f8e43090e079c88d8412988b020c49c8e309713036c04548c7a0f60202453c1f903fe38b40b88e288f7f020c718827b1c860204339869f03fe07f47148e2b09c64754a0a44a9812607f47154347a4260aaa171c0fb01ee0a1671682271b0d054e0fc81ff03fa38b42548e28810707fc714808301b60b8c130825f02a64fc42ca8e3b050a361c0b88346850b391480f828500aa015c71a8e39114e0efc71f8607090e231a171c0db0042407c1a382e31c510d1e0fc8e2c85c7361c04180f502e2054c10d8e2f008201e4339869f03ce07f451d91d502a105262169307010d020e06d8b81255e2e040418e2901b60d1c71b901f00aa0b8c71740838292020c5c0414981b6097c010821b203e2a6c6c340838106036c12e81491c8a0a1471a82810f7e38ba041c0db01052e067228d87050e0a3c4d7415384c24fc471d825f066616540f38e43091e07fc71484e502a52a6e71782871c89054e0a986a90e662a6a587c4e122365062586ce4123ce062c0fb8e2c960314e426d4a9b89ca104a254c4a91c5529e6199825e948f03e43474a3b89be00dc72184e51c7616844d2c495084d25861758e350de21ee247bc34f068638a471b817712c1))) (q (q (ReplayFast.packedGroup 6 0x38fc4df80d11c76069471880fb0112361c275828f0e96229a112c2251c66034471d80750106436c0688d32844b38fc4df80d11c7603ec0d28e3105da02246c3827305c6019c04a88b50e5a165485481dd1c720f147b680891b0e03ec0d28e3104e638fc85481dd1c72034471d8429051d0776021890e81a3089406881dc82970ccc06480830296262a112c0891b0e03ec17181a51c620bb413989390cc5077607d81a51c620bb40448d8704e60b8c0ee8595122a198a0eec0fb034a38c40448d871c8a165c1c886691c85069671f807301f602246c380831c8a009414680e9034a125471d81dd0926098c7218e3d0666167c3be84e50496505c00287330cfa243a0d2ce45144e165424180891b0e03ec2498e3d21a2428c3a588f081f738d407d8e4482cf50ec83582e6824b09b410a8041121e08ec367867a81f704942ca80fb02ce049401280830b2e4e4c71d41258112361c09280731c6209ec4a3884882cf38c48348e2f02ce153471d41678112361c2dc8e3e824b00940448d87010638fc074824f092a124c71d8e3d21a21cc483a85fd01f645b40208e2f20d238c43688e330bf6094a07dc0891b0e09ec1438e3120d238ba044c0fb0b2a049404482251c69022671f812501f616540448e3b1c8a00940378083090e03a424981a51c7a1d2c1e18874824b03ec0928e310b3a39140848e351c7e022471d84870b2a020c69682271c5223c43a590a30826137c0b34227824a38c472281091c6a38fc0448e3b090e03ec2ca806f019223c43a590a30822096420983c31c7238f402b8a3b263104960448e3b1c8a38fc0848e3501ba0094378869281f7022471d8e45004a03ec718812501ba04243788e350d2638fa092c0891c76391407d8e310b2e00941138e2d010609a40928e350d2238fc71e84870786390c20890110f61049671880891c8a0094037808304ea03a40928e3e84d3022471d8e4501f638c42cb8225145a38d2112c0891c76391401280830d2238fc71e824f090e0f0c20890a30e96125c8f6810d80ae407a07dc2271c5a099490c826120d2225c71980211c5e407c04a80891c7601b472280eb021238d471f82eb055e0a0424393d681130e5c07d80891c62089413040899c8a1b5c71a83971c7e181c0448e2f0502089c716856b0e9e1bd43a586d501f60b8c24a80831a5a0bb410a82690606095471982ad0666043415f83b5084a10841cd9378811303ec72286d71c6a0e5c71f860700aa41a471882ed04ea15ac3a786f5060a022471440fb9c8a1b5c71a8e3f0c0e0b8c012806f019216542d08e3105da09d407d86f30dee1b543a8825704260854717805500720ede1e283cd1c72216471e40fb876e38cc36b8e351c8a1684718827505da16541cb8e3f0c0e0b8c1138e2d060a0c0c71482ad021a1a9c07d8e2e8d4f015486143b78dae38d472285a11c6209d41768595072e38fc30382e30da21b543798269060a38bc71480550113265c0444397892a3914012806f010603a2182c2e3044e38b40648305076e0e5a349c2ed090e165c478874b21461b5489046918926261a345c0c91a55139e02a808884b3121c87c41a5890e229a092ce3b1c620bb41278483092638f47218125127250d2092c0c9010607b40f98e2d1c52089c0928d87282e1cc439990750cfa069412c41dd892638f472183c3012e01b412784830192020c1118e3305d6077439690a3081e139c272877c83bb07742cfc1f30ef9153624a854b01064a222a5c26520d238bc90c8e330f721df2254c04101d6067403e8e2d04fe042c71a4397a0e638da147c27305da0b8c064808321521b54040844723ce0696199815e82ab15942c841258192020c89240d584be4fc471d8261077e16547228e3f049e121c47b40cb83da4832064c0cb1c7624547218033034a38c453c81a51c62035471481f3019638ec27281551c56049c09280c9021e34b42cf90a7012a025c7198e3d073e47d42e98628834b0a3c71a80d51c5207cc0658e3b09ca055471580c9021e020c2cf8397214e12a41998e2d02160ed40d2821089530a3c71a859f01aa38a40f980cb1c761394064810f213205c42548d86851f035471481f3019638ec27280690192043c00f82e3051e361c1138e2d072e426434a81750e66390462d8088872f00cc04a80971c6638f41cb84158ba20aaa1cbc155073e38aa147c2e301aa38a40f980cb1c761394064827304b724e48be9433082905560aa80d51c52024c0658e3b0192009c01680830b3e096c07489870216361c7168e3f02e2121c9088e4284b7035471481ef0126032c71d80690192120c24986951c7a390c39983c309ca103a0aace3505c6035471481ef0192024c03481550d2a1dfc72180cb1c76035471484e503de152a0aac0cb122a38ea065c0d51c5223f41478e3104b6361c66580cb019205542ca89bf04b6361c1998e3f049e22d471991c71c56024c345428f8b42055212dc25b01aa38a40aa8027005a020c20d899701d1096e00f808882ab38fc721824f006a125421080d51c5207cc24481551b0e089c0d1c42d0aad055601a8495084e137c06a8e290192043c0aa8151034642620aac0cb01aa38a40bb90fd1c6d032e24a8e3f1c86093c01a80cb0842165420f84b709be035471480c9021e34b40f98489214e024c12d8e2b1c6204941cb40cb8196) (ReplayFast.packedGroup 6 0x1ebc1cb812f0266270a1cbc9ff025a2e421a6c10301810d16240853508b211e219ac181287a1b1c8844305891a477a0f1c05f00b6078a181c29526a90b8e14f81ad124a47ba0d8c11903610b3608c81f503610b1602c80bc858704b41ac81910d5648ea159c3cf08450abe11b85b51cd90a862ea82e709264a7a13ccadb0b4a2b62137c26f04f21f22135c26f0f9209dc1358dec84d308dc13483308533177414f83a505cd0a3e1ea845685071784800428187b615f2136c56326e509a691f858084cf08dc92f425b883a4aca12bc48108fa0f1c22c424f81ba0ecc2868b8f0aae14f4108423b8bc61832113c227025e04c451e422794fa04b45c9400f801e39fc73982af1cf5060e548812d176905b60b68e9d1e66060c6e1416d82da36b40bb8eee82db05b40b58e1481934f7406482271d2e06146de422782f205bc6d342258c5a46a2111c57126f1069603981a4842b0bbc45a41d19b8a20fa0c3c1332572132a0bdc69b026d052e2ec82a124d244aa07dc4fb2695035618a874481a7177414f85d481a3113489940cd8bd23e3a064cdaf02f6063c0c3408982823762041c1192845004e0299140801f003c7de82b31f19003e15a82b11f0d003607e913c801347dc4a593231991001e2728f0c800b001c19980131c620024714800501a241ac717896110d5001e0098e31001238a40448d87001a38b40b8800501a203ac0648083000e38d41758e331c8a088c70b80cd0ce643d47154007802638c400280091c52034406c80d70112361c0648d2d001e38cc4b08e2f20d6086c003400f802638c400780091c5202246c3800d1c5a05c406880eb0192020c11180cd1c561f1401d80411c5e0b0c12040cd873e481c8e287090a6e211a009c0091c5202246c3800d1c5a05c400280cf01920bb41778e351c66004c715839f240e47fc0db847b1c5d004e0048e29002638dc068800f0112361c0068e2d02e203ac4638334802703340048e290112361c0068e2d02e2034407580131c5e010400282ed1c6a0bbc719800f0192020c18582c506fa0ccc3e28e2b073e481c9518708819b002471480891b0e0034716817101a203ac0098e2f212619f43a880051c7e034c300849c802700141768e3505de38cc161821d061617bc152400f81a2037406b8d3901122e02006c00501a202246c3810b1c6a0bb47188013001a09fc0078e2e80270014068810b1c6a0bac71982ed1c62034c06780091c5202246c380131c7603343398b4b04cd033606880891b0e042c71a800505da38c40048e2901d602044938177135d004e00282eb1c660bb471880d3019e002471480d101d6037406b80891b0e032469685a11ffa0d0c1a48e37270e05dc26f894304ce19ca002c9bf0009003e068821b01b2035c0448d87019234b4003c349001d001606880d901ae02246c380c91a5a001c7188005001a0d0c1a48e37050638bc10d800f834a035471c400d8112361c8358a9a800b001c71880091c5202246c3800502ee38dc1a1837c800b03ec0038e31001a002471480d101d602246c3806720da001402090951c5e0ccc835400d801238a406880eb0112361c041809501260334001800d1c6638ac03c839f0ce61a7c88a814e800f02246c38083000e38bc10a80d101d608940e8867321160954199800f0dbe093c71a82991c66095c0048e290026471c89881ef1c55003e0038e2f042a08940e886732116095406880eb0112361c033814b001e1cd20e8c0071c5e02246c38041044a0344075807c800f08940048e2901a203640448d87019208ec0b88e2d23c6074433981dd1c72001c83a8227012a025c71994811c79089e06880091c5203ac94a8e42800f089406880091c5202246c3823b02e238b48f181d10ce6077471c80070e8e042c71a91e701d6095c12a8595029605341138e451c76181c1db84291ed9001e0448d87000e243a0e8c0891b0e0024714823b02e238b411280d101d6019c0648d2d2116003c39a814b03de09548378e2b042638cc90391c5207207441668658801f0254049800f1c6638ac97f8254847708940048e29002623f411d40fb801203ea11dc22504760342009c0091c52034407580891b0e025404980cd1c6638ac97f8012849f08940048e2901a203ac0448d87021638b40f580130666093c04a80931159093e0048e2901a2042c71681eb047703ac0448d8700ce1cd43398080844b034406e80d71a6d069610d89588013002434583451c6e494c1b74009801208ec718400981a2002434581a51c7613ac99741a5834a089211dc2250e520344004868b09be34b42a58595253213b471d89bf082508963458d2d044a38c411d8e4109d2418c12f8225069e38c211dc0d10112361c00482251c6219cc0858e2d01d6036406b80c91a5a062c25486d91c5e38e4835821b069a2562112c6730112361c66580d10012042c7168e3f01d602246c382251c82390c0f68081031234bc71b422583160202004c68b001238ec72184eb0112361c71a82251c620a3c3a58b0d1c7d00260048673044a38c40d2c68b09be24e40d240098192020c0af8e35044a38c434584df0666390c17680891b0e09cc068848f044e07b471691e3121e111c00491490db5089e06880eb04b508960648083069e057a0d2ce43091e1ca420940d1844a03ec345822501a203ee47e8e2881a3)) (q (ReplayFast.packedGroup 6 0x23e431e859519f935e647c848100e644dc4194d7586e220ca47cc4810c8e23e22bec55d0b4a15f2240c387119201bc28c84809adb14e49f343a18c520e84a274ae195c2330c2d48cbc9ad3049c9b14d67825e037a6b2c2631ac715a410d858c9ac3117c1c94d5f8136490a6adce89037e3dca2bccd5b0af24c9c65d4d5b99924c9c2d98ae09ab3028c0024407880e460c73386531ea61012203c407080617947a94d579aae30e432d8c3a9aaf197432f8cc89a8b351424d4d558b3a139a6a8c091012e396a6a6cc770cbe3482125c4e50495352e17d830116a5351e242845f092e351685b80a89a83196c63a4d3f8a2614e426e4d3d8cb62b3a69dc4a5189d34e63148d37897612e401c4d2f8cba196c62444119c96104469b8e4c8b3b41a4697821b0b3a510a69bc4631e8134ce2f490189a5f43942178556999b33345da4d2d95fa2a7c17f8ad091ff31d447f8c829a57035c80f4d1b82160c3a665c50f0aa131fe999888d0b2111ce239917298b73e847134c4780fa23f401f8004983b0e9414f90c896af13ec5ab4b95892650225c8c91522de45425c4c09321212e0e27187c88197121407e80cb2111182e0fe839d0c152e0682d864296c300ac40f4b4b83da07cc78d4b0d80ae102254dc227133204cc4e24297852e001203cc03f01ea05f403c447d812a0bac39644778a76183423e810508ed1da62f38769081649a223bc47d1d3e11da542c13309420f6c9244a83894a066c3344a7987520e945288a3f032a2a0c53c8a7f14c628941b492bd133529e632b8865075229c2526c0dd01ce084251ec493253928ee9688558945b0da46e44a27a81642ba1c7d04d09f20e3c32349ff96da28cc0cd8b5c8e0f4b14383827c84af195c32a8256938713e40988752937f3e2c8574953a19600e42b98952935f294c09689d0933f0fbc0aa499d94c22dd409689de932f47642a947698ed2162a0cac19509f20eea4c5c19b0dab4f9482586d48ed3212c11f85928e37102c9ba448180ea10dc46443d58126147c24693b287a312ac8dc43bb8cae15420cac657032a15421c7c3530ea506561c785090a1a143c1e883a507aa1da44cb81330cba0654507898b139d065632e83d109be32d4101836b026619741d483a5055a1d4c82a87590eba1e5438d86af0d861c0c1dd819503221b540e484812556197c1789297014208bc61486a105be17bc3408293184e40141c94997932e1974501499786d6080c096865d183e4f846764769988e1da432e8b628ed319745d093e9138d0f561c7850f07520f5432e8a3e87ab143c1d483d5071e14241e883a50ed2197453f47698ed2197454247698ed2197452847698ea619744ae4753a57241521c7c50d07a20ea41d282ad14a61424287838f16da2da45bb8b5d1376128c32d819b00621da45ba8753040217bc82886df2686149421f8b66871f14244cb838f189e27545fc8373025a214e0cd8852871f143461881330a1a41543a9870b17ea0c5c0cd838e932f14242878c6f18b2257480b898ba0aa066c2cf43d187520e941e8495d92ba51ec097812d17292576501899b0266271a0c1c18314390f4632b91b707a225724bccec712d7500c78d483f8c1641240d74267862e099a2bac62506424dd21ead2a107aa28fc1bc8a3287ab4a841b9836b14c50f4625986570ca246dc41f83b30a52124c8ad83d513fa17340d784f700660f442cd8575295617fa4b0cc1d149e04cc5b0495d83fa0ed24acc9fd0a510cbe913832e907f12cc8db862903fa182a310d27d22b646da1a3c6210c4e0d1a0f4c1e9107d152e0f4854a8d2709d4349494b81fa077a1aec44b294509f61ae827c928f0254a3240f781ee385a4a1c5310aa122b631188ac926f179449b413b8aee04ea072c57701c924e628983d6914f09cc453492788ba1032159c61d0565245624391268d23027c34843258a620c9223fc47f0f85243e076944891fb00f49fe416f82de506a47bc4e12831136628584d8903f14cc40f42cd83960b32479c5d9225506d60fd81b4918f0c848c948b58bc62672456c4b926e1229e178916486c30d844cf428b851631fa44bd2eb2585224e815847c90eb040c8b9486b82064c12424c05f20b120fe077911c8f9307bca2e422380e2027410e811700be00e415181ff20760e6c11181608f8b0104143890e8f73174481d47af8a2a1542159c62505651e9629d85e507de11da36bc55d0b4e13ec36b477d8bc6452a3a7c35f0ded1cee13090690ad21632398c21d05551c9e959906b1ea51b5e36b90408e130ea4a52422d84ba08b237bc31b06711bd681590ec8de717a43e346f1970618249a246e18c5e46ea36fc53b0aa91b5e7a687588dab04cc0e1457f8afe48fc35546d185d20b7c1d282aa8d9f0fbc96c46c7812a1b8235cc06109a240fc0a146ab862e0cba353c53d0ab11a2ea2f83508cf73d9c79081711be519a621f88f30b810a062ae82808cc7176c80341558bb2055230dc04907ba1c9c053426f84721e1437d94930afd091e12182470bc6431a135c26f04d516e69e18c9c8b3f25ac856457193a2197c4f8456b890e1e922a6c1eb040d152e0be941e8a6f1894190831f24d24b62254c12d0262295a240d087066204b40988a4c88b3157431b861a888f0fbca3144258b4e4b32211ce1d08be386a208ce4b1e750ede0f59166872f) (ReplayFast.packedGroup 6 0x32b42518cb70bde32e42b0801b122619a40cd88bd14d5174e2e98c2b0cba3242426c5b50b4e2b6a3c8c5af15b1174e2e986a5996a197461845d380522064352870f0be60f6c2e98c3b186e30d42d3838a8ba7174c1ed838b0cba331a387cc9f0cba30b2352c5ef0051174e32e8ae08a4719745fa402992ca255447c8d57005224fc21ec43f07b6413427c9303132a1d62014c029198a197c61b438b887e469a13cc43f07b6469a014c965005230b43528029805209e42fb81b511f20f6c1c58cb3195e15f43c5875b209a13e4262934b093e476c650438b91f20f6c13c85f70ba623e41ed82790bee1e4213cc5f711a652240148009036a065c20088a307b63cfc1c583db1966330413c92d4871706d41ed8f3f109a0f6c0cb857d118609e63c5875b0f064144251917f2606148c264843d09c607cc972816e805317dc4b2893f00520e2c13c849f11f20f6c3878cc1209a13e426287590f124b542d48ade8e1f253446485a512e916e60199390871717dc46994890052002420088a307b609e438788ab196509e62fd83d2805317dc4b2893f0b7223e41ed80290ba632ca014c5b911f20f6c13c8029195d09e647c838b0b6609e21c5c38b0b7223e445783db080241347b084f903364c0c3ac87890afa14f453648c987b6100445548af87b6303c60b8c13277a15f236bc65f197516e62fb88d307165224004840111b2403445183db1ec2232445785b90dad2366004840111460f6c7b0870f196622be60b819b0a7a29ba387c96b118516e60cd865b0a7a29c21c5c38b0bee25942dc893e8d4b197c64e45b992aa23e41ed85b90ba7330482684f926061d643c492d50b521a922dcc3db0f210e2e2fb870f119252242e980090802128c48d8c171992330465d85b90c6215747b08fc5071641da426c65b19851b5e1ed8c1918261b5c2be8c0d0f164eec27745d38ba6522400484010946246c6648cc1197616e42ae86311b0241dc18986288e1f213445789650bee23644b78cad192a32cc657870f005315f43c5875b209a27a42878029194125be2fb88f9127e0f6c3c88b311982413427c93030eb21e247548ade8f231e4432f8c35277a4b523c8c79104f1236631585dd0baa19642ad8195075225944b78cad192a32cc650870f094223624b7c8f9127e128c1ed88d9182e33045378b8519520c5c31b8a8491b323644ba85a512de197c18b8b6492eb197c61a496f8aba41dc32f8637185d25ae1ed88aa9237196c32f8c3a909b0a4c42688af0c56513c2ee85f70cb2065448d8965991e197c615491b92362556659894d8cbe30c248dc8f9123624fe64e891f8cbe30b248dc4a31236197c60b8cc1170a32a431b855d062e2a1248dcbf516ca30d48858c2e91f332ec476c65f186522be46985f7115d239e60b88d98cbe2fd2426c84d0c9a1774a2748d39922196c64748af915e232665988c38cb632d2457c009080222ac3d488af0cb63272457c3db114522ae7f68feb0a3e3d82451ccbd0cb632ea426c401109a0a8c11485f71a6218ac455484d853a228c3158659109a294c32f8a6e9147100445185f7115700246c18d4f1b0a360428f8cad0e1e3252451c29d0cb2213453c885d8cba294a408c0c324ca016c0aa47df99522cc465d8c8f17a62544913934a8f9714d422680d128ae14b23d7c5af1fed1ea664f885d1979173629886230b9a14a2299c5330f5d1e462d685b3196d1a9613c8ade89ef179480c44818bc24062211c39f03650b062728b9083a3042c1884189822e05820b9c9f702c1038e2118d9681b3371c0c48f1a80eb05dc0b98de080e714c4923407181460b02037c5a925a900a627e9040804f14cc8c8401b8052006c01384f700e601bc06c830904820cda013c0710f221f7c00c85e317c61e443ef801900e2178c370807509ee038c9878027003604fc3e5923080e301d43ef84f701c61e4400c930f0f5201cc038806f25ba4be491886a512d501d63ef80e30f22006498787a903a2120410180750cae0ea44088975070d01d624087a904061e443ef80190bc607445f1881100ea1fde28c83868fbf08ec3c8c1d10f22246c30483868f2301cc03784f701b20c443d481d1090201c418087df070e1fdc3c88dbb1b4a145474847f781c603643fb82108fbf13dc039806f01b20c4495883368f531f7c03a87df090214643d444f78902197427b4855890e103a41cc51d08a113de42a88390a32413427b8075123d22760989353065521f61d482e090670ea405c85e905d11fde1d485e71f050746240865d03a2191c240889d06d221520e8c647090207443d4407580ea01bc21b47a98cba1fda0e8c7a90c8e120403a807100de009c00d81d1097e050c064850d0cba22744a681311d2e3bac2728ef288b304c495541d1890219743d48647127e144c2408647113a1ea407180d900e601c4037802703a2032496582110256072c4a6883311564cdc1d7924f237250bc461831307e625548578965094a1c0c22c896f0cbe17cc4c0483380e201d40a68f2f1e6a138479b47a98902191c9e444f78cba120627b848101b201cc037883306220a2227bc4f70be6239a27bc8f90c62120403a807300e235e4451933719fa21f41d785ef115e23b427b83170ac223646bf88c911f22cdc46984a10f521edc6ba86429aff23e427c84fb11a635ee29c855099fb))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2df2489cd57285200a221ec43d170d16661d48598921b0414188443d84722cca125c1f30222092a037c6d7145500a6037843d0bde00a464d40c1820a0302014c029087a01bc64b8b7b0be6326456a85a928de0ebc5e649078bc62406258860c8037006c6af48f9803634e2476c01b1a6d239e00d89529093006c424476980361da238dc01b0e3515d600d85748297006c0a54537803614da46cc01b138115b600d856c91a7006c98e45f1803617c2466c01b2849079e00d81e69193006c90148c38036475a425c01b1095135600d84d4917b006c9ef432380360c8a457c01b263120fe00d93848273006c09c47a98036432a310c01b2669184600d92688997006c90244b180364362200c01b22f5095e00d919c81d3006c0744039803600e2102c01b096101be014862104ae100461784a118661884315843d005227445eb80e514a604bc26387590f1201bc29d86f30be62c641028c3480df10044e88029087a30cc310862b17ae0394529812f185e128426387590f1230ac1ed8ac100de204a200c6210052095c21e8029115e1002240c6110901100645e86d7005210f431087a9028220fc20084cb13c62de464387df046e2b4a265c3db075e1b5c95284f909961d7438185f32402230c5be92ab179d230ea168ef71dfa139474c48bd907e00a421e86210f52095c5348a35131e04c43ef8237144120fe014843d0c421ea45358ad913d60dd40978203107e4794651483f89fa48cc3ae86af032205341d78bd08f5318ac3d48a8701c91ea600d89131179188621e80290c4230cc61d87a914a620fc457c01b0bc217d436f83b10bde45ec486483f93a230ac1ed8501025e132c3ac87890be630d42d392d4902717cc61a47a9919a228a072c53d074e4b7c8d680e48c43204c21e8029265218840a0865d13e629c45c3895d04061ea42f0853b107e0e945998239115329dc48c483fa65220fa3d4d329005210043d493d51dd120fe14193d51a85188621e8029074e14f449588a2887b24fc3108c391866355c0148b65087a2d945298133186618ac01489d1107e14ec66586f3185e2c6483082390eba1c0c9b28330907f05044e88b6514a604cc619840118560f6c41f87590f1215f461a88a90bee30da454c3db2506180c77d443d98722744315853d019a30ac1ed8257185e41843ac875d0f121c0c2be8c350bfa10f4a1f83af16324e2c5dc443d8c5614f40668c2b186e10f44ad8c30907f294c09784cb099213e4251894318611f7e830836b25cd1886310865f0052355c4f88a6f0fbe479465447df825e080c27e92330eba1abc56f837503220ebc0a68bd28daf04cc09789bc8c4300a46ab862b0a7a095c36b80cd0cbe2e14310943f075e2a1c3ef46218c5614f40668c8f198a10f4659886f0926256a12bc3af168d03363798663027500a6014853111520334014862104ae006c2fa862b246a17cc41f88ab0bc21b7c902860c907f07f40d784bb107d22aea178b730a59188645480cd005214c42f986210a624bba454c0cd0e1e00a2451c01b11791c3e00d923511790e3e58c865d1665095e2f780cd927e355c3238d570052095c29a85510a1e03341a9870f13e20e3c654470f9aae00a412b870f0199227638286f68e1f14d42a8850f0e1e1fae32f8c2e8e1f0d4c32f89d1257a2d92352d14f0a59095e6ab80cd0052095c64e89430a1e32a44f8864706a60e3e95e8b8484af23e46ab8029128613e4287891f0cbe30ac61783db09424d2c3ac87890afa30d42fb8c37273e4e0a066c8e7182217cc60980cd1822239c291802904ae3024605801b0a6a17d42a885ef0dbe332c27c8c1503f230348bd84a1276a120212bcc0b0a6215442f985ef09f2143c6098c15181a12849c180cd8b522aea014c01b019a18ac014838f0bc214ec32c85f50dbe1a942f783b322f6095a352d1d90dbd184605081c904021b7a066c70f0a460e3c01480cd0bde206430887eb0d49184629d83ab0c22523c14147eb8a7629dc2f0889d0cba2d9461b87eb163122765c38b33198e1fae11c829511520f6480c87eb014210ec4678e5d23092176018812f23690336014853b071e148c06686690c2318443524787998e197461b46698a7629da308c57f0b3e04cc82a875d0d86437482f459f90ba29c22bfcb870cba2d92066c5e10172033424985ef22e1148e2918c18871f24fc6ab857f11ce167c6598b85071e04c44f8459f91f216cc32f8ac08aff355c01488e70b3e184465d8c3916622e144f88239062e04c41b5857f2742157466285f719811846476865f16322d9411c89d1026215fc2af855d186e17dc61a459f92aa18ac28b859f18722e1453785d313e1167e31585e90c22066c32f8b65200227440ca8c2f0b3e4182308c62b0a2e197c52945d386d6080c4c545998bd202e41734029805216646448c09190a30ac00d8ad3120222f453289e30336080c1ba86d516f116662e98029113a325464b85ef1936228c6058669094a324c308849f087e2b542d4855f131a1e6c3c3859925ed228e2f98c988cd3006c2af89070cd2066c45e8a66913b174c01488a30bde227445585f3195d22ae2f788ab113a30c465883db15ae16a4941878d0e0628b45bf489d87b610f461b889d0be632fa44ecadd13de16a41ba92d50f161e343ad8703113a1bc2455cc0f087a3052451c5f31822) (ReplayFast.packedGroup 6 0x289a503c5a7140d28ae5158aab966e289a2e1c5c10b8610fc14a8bfc945717d401288d9145529ae0ab89db154a2b145598a2f158528ae0ab8a2714a620642ef860d210a17d42f98a2b02ca18f41c2904f06de022432e89da8d9f177c22383ef0d9e244485085670689294e01285f50a1a25be4b788c90aad20662f98818945700943069085130d288602f803892b314c44ac4a0994560b824adc133164920de08182e4900f10fc14a80a31cf113d631685e52001137632e8ace83b705040024157900e20dc0ab81db0bce20ba0edc83709ea201c0ab81db14a618f441b84f5100e055c26e83f322f2256c3138387249e42fc3d044dd87e64db42c785930c46194c1c38ad309b5076e1f985df0be64da49e889a52711055e40384f5106e18b431e802502ae076c2f3840b047e4f4426e87a90072081431485871412045c58041db83b6220a26ec563004a4f442c5924104ba2a1a0edc157106e177c40384f50c7a45e499884dd075e076a26ec5df0c5a00942a0838714d6069492741db906e201c2ef83ab0dc1055e40384f5106e18b431e84dd1556177c9a78a210c4618942fa81db1412055c48341db875e20dc40384f509ba2aac9a785df0c4a188c510862d0c7a00945049357022e055c45e86e10c1a4c3c08281da979b29342ab49598c4625625ccc3a904492dfe319863116e7197462f4b618cba30125a3c3e9294d227632d889c9667447c598c5fb08a12b2e7ab813e900f201c565865d0b6d2b2e27a8807075e196c32e864118c6301462b92bd13bd2ab68bc9067048212f481645b7954a16dc5ba41e580b6017c0f24a618ac64acc1e2924093b726842d789da900f20dc2ef85f5004a13d43168807155a161c530853707ca18a41d9860d120e132c8bc93eb09792ab641b85df0bea00942f984f50c5a4b64312938714c20ecc622860c94c3009427a83b30c7a22f428d896e900f009441b85f30bbe18f49a7856904c217d41d980e90c1a0424530838704d6201a530c63d106e00942f9934f0bbe15a413086250bea18341d980e902120414085862309ea18b44518ceb14120e1c9ab814104d6210c32e8a1e8fcb4d4455644f58fca13d45138837004a2b2c1fb83e507de1ea412785d914c12b2e3f284f5144e20dc479824f849e17fa529c65d159616dc2d78c7a8fcb13d451388370c7a00942ef83b30bea14dc07491a50212294c1fb87e50c5a00940ad884b0c5213b4274843694a74b6421c84330c4613ac52944f589ea289e598865d144d2a1e1f58a8692b7158c9b6858b28da256a598c5f311052b76476852895b34b9c8304ad78a620892556caad0b562aba55dc03715752b2e5658ace8e37179c38d4ad38c4a188c316868b022e4932565c5ab15952aee01a802320ce179c5324aab8c7a4cb456f85af198116762ce858e89bb158c012936d07fe0fac92584dc92b718b4012858b0ca6256a543c56307fe1372542c63d06dd29b6286936e94d74f4431680250b16188c4ad43418682451a532c0250c22212c2c54a618c5a00942b284d70e3618a487f849328d1294e01285370c5a2822516c42b1aaa4aca515d19705c9289e9d28ac0944300942c9858d07fe212a3f2c3870fc928261c3868a8fcb1cec1a844778bc21f9423b43e3a4ca3d4421c413987c604e24a8c5310cb1241e0128906906f254440cc81912a2169c2da8836903328242d7881894131974564484d97322aaa21ec84d087912d625a8b0c93ef18bc256862889bb18bc10288c287eb0fd421c805309b916762ce8432875b0eb407449eba2720d42173c19505cd2706326860c92a317cc4a8498f92de10dc9a3901e93170f149144981803242124bac4eb06a125be997871892b7212426d49518c7a246640988ff8b62197447f49138cba318a469c65d16e90de61bc89df06e62dd21bcc37921ed227632e8a6089eb1074286905709ea0d3c2d148198cba31c2409c65b0cba31d23c8c25d0b451e1e2fe80e8898f045c1a844a1918e493a197c4a102660cbc26346ad896a234a2cfc4a3278a42ba1e8c50907a107861d480b90a8607821dbc5f901d1010602083b68587080c1614029805250a41af457f8bc61b82240c315084910f63c88cb686bf0d7c4f9835f0cba27421c7c5ef16c10d7e014918f0a720d7c489862f10324ca41c783950afe30ec599843d170e080c09683310dfe1c043c486c10392028c648848107b247cc2f78cc68aff19746178b1916ca13fc3198239025a0cc438187bd0c8616d4560438fa6520d7c014838f18762e1c60c8203025a25bc513438f92264ca440c8029231e0d7c32e8c2f17ea2d9427f8633025a0e3c4df45238d5a14921c7c5a710250d7e3c3859f0052463c489862f10320e3c31792df06be463c48c831512b613fc61d8b3312a20ce637c870506710e3e96f835f01ca148c4ad857f071e2cec44e86f886bf0d9c1af8c3a8f0f167c014918f122618bc40c878701ca0ebc5ea84ff179d1e1e40c8913005218bc96f85ef0a464ca41c7857f062e08e484386f90e160e3414a878692df065c0cd9321196925ae3c18793274525960cd8ffe92b7282465549559fb63a247f38fe31e720b047eb4953949a17fa49fc1bd0f55247e48f893f08be1174740493f9fa6118c74240e381c6367422e84631b35247e7438fdd08c23f5248dc5fb11b124665c389bd09fe)) (q (ReplayFast.packedGroup 6 0x1edc37d8073159a04945938bdd0de1049603980d504fa18d432187b70df604943788a7d2476291462a812b045e15049fc83f3186d049656680d50c6a190c3db86fb18e61bc411b8a4480e701cc092831b8cba2722092c65d01aa01cc18d812514822acc1bd8b0b16aa04b4119833115361c0c2f987bd178a18c43214125863601cc539865d01aa04943168ab316162d541198a9b0be6177c5e291eb0c622e045db41258cba2acc5aa812517850c6e32e831a8677065432c431b80e6035418d8b5515362acc1bd8125178618b4520812d06762ef49408643137e1edc5db83950eaa14c40188bc086772acc1bd81251786179c3168a41025a14e43708395032a2edc98089be863719740398a9b00e62acc1bd80d5063616bc5e1431b95662d54092c2371cc21e343c487030f760ca4309864280e7196c06a8073024a09f431a86430f6e1bec32e8ae0824b197403980d50c6a09f432187b70df6049432d8acf16522f745ba4125824a0b4e31683a90593179c5f142838cba2eb2092c65d00e6350406a80730c6a09f432187b70f0a398469e823729310226045928d250a4e72039c12505920354044865d00e618d413e86430f6e1bec14182d316c901ce13e865d0c6a190c3da87050f6e1d5437d8361146626ec18d86f716d22dac018819500e62db218dc9bb0506177c31686350a721b843e3819516ba29ac18d814d067617cc2cc43658eda12a44ea4361935e48ea169cbdd14510a0e4d08aa506b2287a044c1250592177c13e863d070a03547f2882f0c1a14347f181411dea1fa41419085174a0c248278165130e1b3c66e81051ab602247f08e8908be2642141cfe30bbe183431682ad104e0b4c16a87690506491c8fd8e89006a14c40798d4708ae3f8213ec63d06c20d92092c2c90bbe18b431a863d070a035453986430f6e1eec3da86fb0e1a1b7438291eb0b5e04941179179148a09f48ee85c70f5e139c2fa88bb076a095c0ff817e8f5f177c7f2860d0a1a33545d2903704ae058c0bf427d845e18b42ef91eb14e618f41c289b1150228bc2f9918f04fa3fe43d78b5e936329cc31e8385154a28bc5b2427d84fa26c458a874f168109f613e8b12824b0b2431685df23d618f406a838514e616bc0924a8195263fe45514125a6d6177c306826506120a9c09281051d7928be15480d527ee3f0c98691371605209e9b582ad024a102c13141258aee3f949b48f931f6241c470c81251fc516661288b708a7f2b0c6298a0104a23ea21b2c36527590b2632e80d50c6a29cc32187b70df61e1431e83850a7e28bc7308599059205044138a3313762da40978ef48593035431a86430f6e1e1437d82c9032a15fa517ca8113b1166606a863514e6190c3db86fb0a7e29ac3aa87851cc2166437b8827846e48ec25489a08def28cc4dd8d6716d1166606a863514e6190c3db878525060f642af86fb0a7e29ac16487b50e0a18bc29c83950b3226ec37b8b5c8b331bec18a92708a7f035431a8a730c861edc3c286fb0592166431a86430f6e1e1437d82c90a7e1434014453f904e4b7a164c2c915922c8c5ee8b6e85933984164853f046a2bfa2ccc0d50c6a29cc32187b70f321d5437d87850b3227643be8a2e8b33178c1d4855f1cc24a0c11783d90b321b84587823724762b0c09889a0961f2dac5b380fb16d128be5178c5c960319745e14a9b8cba196c5e44a01987a10fc62742279536089c5004ae196ea267491d4303963a314c1818bf895572fe414a8b1c945348ec4d6812d14512a065b7835914b501be36b806f146929f618a93a6945f31445178b6e94d7275c5b5835914b116de91a85b6819b150c066443d887a2b8252ec50f1285082607e82088ad703d42b5435986b248f2211c1fd08450d7629a835c94a7159c5a34a2b812635421a3c39b068d0abe1b882ae8d6707c4359414b813a052a006c1ed0019289e2478b0e9417177482249c582063e8a104c1ed041126e62ec90fe9357197432d8c7504de24b22e3c9ab1ff226e22ccc5990b8e345a469c65b11a52666616850113a124e632d8a0a8fcb189c305942e8f4334ec626466fa3b24faa320c6530c523d5c6b440d58cb6035206fc25f04b5035651380df127203522dbc5fd11b1153e16a91c081ab037c2a78a2702ae14f432e8641171e16dc5e489df18ae035463143f5979a17fa0c9cd030b4e342206fc0df0a9e1f9406f854f144e18f48df8563032618b428985390f420fd4a2d41938a9e037c51381570cb6050431e838316b22abc5c989c506ca2a6c2808ef10a1a2e6c0a6942d1d2d037e555865b02ae482c31e83830282289c2a78a2b01be29f44cc8a9b0a0228bc778850d1501037e0ab8a270a9e18f41c1920b145620540a080df15ca2804113923d0e0218fc3378ef10a1a339c0a6819304f64efa06fc157144e153c31e8383241628ac0a08a9b28561c043ad80df0cba18fc778850d18c528ae32e8bc894172d5c67385011415276e0ab8be90b4e2fb24c7c65d1641153e5138b370a9d20661f993688a9f153c51588190b5f18b496f454f9456153c06d80dd120d153e2fa8a2b0bc6289c0128a530be62c0440c862d0ed21b3c00f8035017a109c80f898f17a219642a7865d0282055c539863d070a276c53580890b5e119c4218a5c97a3195c5e7c1f90aa92c96015852c9603009445e4a5394a6) (ReplayFast.packedGroup 6 0x22aa137c23906e604b413783310f6e1bfc32187890c1d170e09887de8b3315dc01441258cba0492116c56f04590f560f883d48aeb03f44db44fb863e15d2240c2390901133611b8b06895308dc24042278cb6089a1ffc531171d0e36056838d16460faa1c6c63d06de02b47a9865314ee2c2c05683ff1ea64dac329936d07b20e321ffc0ad07d74dac441438da5c61edc3aa8b8f0cb619741aa904118c502b654280ac86c322bc56e43038c5a17648f5427d82b61a2a056c0ad0a7a0d8443280ad0a7a0d841c68b8f127202b429e9339071a0d845c78b0316164b8c3da83af04fa02b429e8b9916060e3499c8b0b075e4b8c3db87990eaa48d44ac93eb041e232432e84930606345424f91b30b1d09f632d8bbb0cba205445d827d16ea166463d438d86c202b429e8b99161618b431e85df23d64d3c9b48b8f0e1e20642ad83d91146263c1f187b70eaa1e6432e847f0952170c4304361815a218c58180ad26720d8429e8b99075e2c2c97187b70e1a196c5dd865d117624b49e68b7486c30fac8c780ad06c218d44514361a67202b4581863d07d6463c58583e30f6e1c348c78acd06c218b42ef91eb0a7a2e649ac8387114600bc0168cd504c2493c4b183131062213c1c643eb910602b42ef896511450f8e5bf864286cb03cc6a341b382d63c5a056ca8503660d94056885c836702b45818b0b075e196c32e881511762dd44ce89be815b2c0c05683e31032177c1b2862d0c7a0ecc2e391bb06c20ffc1d781b307560e1c9ac83f5013a00b404c89d5027a0584421817f0f9d0f8e58180ad0c5a52840aa856507fe0fac3d48629099a35ea1b2d18f01590d861c3836085c32d9c4ff935f16d902b654280ad06aa02b458183650cba0ecc2fa88d707c502b60568b0b16522c0c1b280ad05c213ec32e88dd07eb0ecc2fa83e389624692170c0ad16160b8431986430f6e1d5458a904085c319745b58b1d14b102b658580ad26720f8a056c365032a4ce491285e716060ecc1d782ab116a1f841708099015a079a1b2cb0b06ca0fd45988b2887eb18f41b783650c7a263c585933906ca2c0c32e85af0b8e190c13e87b726d20f641d7876a86cb2c2c99c8365150a0f8e59384f907e90d9631e836f0bbe4ce43168951259e48945818b0b0c7a0d9428683e3054a0e1c3f74365901e050432e83af054a1ab41b28b1318aa28045558ee08d5b26ec5b48a3315fe2d9c5b689ff0d5925464a8915300560eaa598c65b06f12ca649c8b278cb6227432e8c57163a2dd23f7c1411d7a1fbc77a4ad39eae31fa116c31f04590d862c78ad306c12c8e1f9936c963b04cc5894b1587b24da2589d2812006190a587c133278a50aa279c0f31a890a861d2829f054112de25b84f29417282c02e829889e713cc3144b0ba6720352581d33900e5225e0f9889695bf4534219802895472a8c6964a579582197c56f4965803a49423b5c7550ed613142548c4f17f2295c4b28c5495d7283c21f89f895c33fec80584f0944b289457180a3153d255692d89549547352c6418d4b15452b3629e9246956703742ff496b92d639820f1c1e326c52a962fd80e88a9f016c2a743678bc60d9a551c2fd16552a4e32d84dc95030a4c21d911e94fb2bac57384fd13510c6e2568959063526664cc8d2494d717bc4094a478bde22ea520c5d91ac928be57e865f15a128a647980d48e9f0fcc47946718ce21d3a4eac211021621d416f49d1980e197c61449c9876603a23d7c7af19c917568fe85d493632ccc1e3911e935f2cc42ea49a1800a36340b58e489333197c63e41b383fa06ca4c8cb530cbe2caa4c3c2971d950f2e1e592fc92f30ecc45e4303860631524b7c3b30a62460435248bb8cb62d82455cbe90b562f9a42ec65b0cba277c27f8c628f9717343e5482f8cba196c4ef850118ad209e628850113b1203e32e89988d1f331c648843f1969038e0d080e302d610420c7c68f031e36ca3f4d0150c191b3e67b86cf183d1f86a4f82e08fbb169450e47d5931a2f642e047af87b633e203ac0751c323dcc0b88f388f4313b41a846ef91e617fa257d3d10ca612ba356c0a310b91a3e4bc817d28a5093657d86ad007106860d0824d1df1063ea018dc682f326a43778ab682ef05dc7d681791e4105de0c781771e4509de523868f01da3a1a09fcfe31fae118c74440d99fce389c13b8fb480eb01d406c4023806a008c09f476da0822d0a382c03f007a001237bc0f504151bbe0a68aea8dbb14c445546cf852a2cfa31ad3c70fc1184e61f84ff13a5171e1d98531075e1a942498453115600d40d7456da39e15b446145af8c6218cc62f45998ac219aa1a6c34d27d514fe30a84c889cf178c04e87d4895330f49818c4086cf203c258947101d10d8632b865525e50c6e3f2862884fb1bbc3d04073863609f418d80730a0212a466b431b86c20c6c1b080730a020d9c32e8bbc86cf01cc27f83610cba463c5df43618cba0d8403984f90fba196c4ef85f512dd0d8632e84e700e6140431e836709f2196c62b85f30bea09944a18b8b06c1139e32e84a9166e2742254c65d06f601cc27f84f9231e30bc1f991b90c464b64092437b966e00a21b0c38508aa14fa092c65b231e318a039c073178e01cc092827d8cba2772092c65d024a035413e86350c861edc37d807314be0d6437841258cba035413e86350c86))) (q (q (ReplayFast.packedGroup 6 0x4cca1586ff0e021c64483875b09f24fec82a8d1d15ae344a1ffc97311450a4e4a88c2507fe14f496f8b99175e347400c8cf30dae504c85786f90e164464149887d24d608bc99284c487ff25446798a8d175e309436b8cc327ca1be438590ad0336344c1ff87831a1525462f186d70c5e14e43e38c25175e4b7c54689510df219ac85749518e1642b40cb819b2642344a3c1d2bd14311b5e3c18af88a7f160c3ad853e898b1bfc38087890eb6160c30a948f098919ae0968a1889e308cc57c44ab895619ac27841aba0a606aa09fce891fc638647f3813f007a122427943a3892627f422892d9074501be0378a350dae2dea037c06f14ce04b44f24929949204cc5f047198aae522c218871892173f8c8fd8fe106ca3a22192c7cb0bd214ec30f86510a5607f419280b323364fac08582e4920713449d7487d8bc621f2297c52f17510a5e14b898691ff117c74448e78e1a2c222ebc5d715ed235e0f282408baf235c57985d71611235e57a8af316991fae32f8b648543197c0aac3f51aad03462f38565124a0a7c0aa82a101a2282a3a9c56320d649021fac3f526fd174e86a85fe87eb0fd41d78c168b5b14f466543f587ea50a464e43f5970a27c4356831707ea143c3a2834c87eb27c409886ad128630e465983f50ea613f41a643f5a31e2e1428789f1193a250c6658cb30a7a174c537434d96fa0d3461742918b5a0bf4128829117b90d36356834d165e235c2cc8ca311ce242c1fa807326fe32aa1a6c5991946235c2ef87eb194a239c65385610c5a1974655904d285213e464989e7026223fc60691eb02820d343cd86fd0eae0cac30c8c42869b29a415687eb194a15842e08477190e028c21f8005069a328247fc295111242ba375c2fb0dd5239e32f85ef1951237617e86ea8fd717cc3f58ca88dd708cc37548d78cbe32a245ac5fd139122be11f823d007120fe382807a82bf058441f815e91574dec2954275915622bc71082751be922be14682731f6522ae7e78e0904f63e7a443c0f5010110ce219939b2691216622e8859078224a2432ca2d24e9213e2758162909b0e1c7c942b9852a0ae472e93a2909325b431280d2908717949784837846a2ada418cfbb1e4e13947dc48278fc6240c42840f181e211f23f1c48508ba1eca1cec39d23a516e604a9258891f1a7c39484e5091e1f8c97d42db8b7240b20f1c2db03c5206640c89ad06020bec4d9481985fa0bec4ef43cf879e269240ac0db06210b5e16b830a809f013ca1744c781b60ed21fcca43027a1ea426340ad815a0fe4a31480f844e25723f7d47d13690dd67d3848f1f5d0dc61b88af5142a0dd463b47df8fbe081444347e18fc21842363c21905de1b1a1b6c36d2755188e1bc8ccc84fb18b431185670f5209f401c47e184c20c823efc5e70ad208f42c842058c464a2c10244d5906e28221bbc81328e90db69d4836d09a90dc6426837706e22dba3e7d2ed26d629840318b388f6b097447643e987d20ff43d44799810e09aa3c6c49908651e0e63e837514311dae547813319ed1c3659f813314611ab69b2836e899b1ab42668a9c8d5b08d411c8aae852f001414b82b51db50c8619093d88bb74a4c22b444d8c46189c25040b18bb61f2c058844d204d1a2e9e0826e8cd7056c47346358cbe3492297cbb50b4a2eba1f8c351022e493a05bc0b707e234ca26ac37715510c9629d852f064a03a209cc13909a9184e03985ef0c7a0e1426486350c2635f406691d88c6b13242a185548c2718f42bb88fe8c1f21241d1c037267d0c8e19183a2899329cc03984c90b62169c170865d0c6913263078613062a0b8426480730bb616fc335889d0cb6197429d86ad0c5e1f1c4968239084a28e2335c61305c2132433588bb0a761ab4092868b05051ab632e865b18ae29dc58e466b85c22272309c2e111a5183e1708a9a8b6b08e45c044c98cba09a431e837f0cb601cc2fb930d05c2127e54d8acf226e31ea170c5ef00e509a632e8269071a2dbc24f84c902ae0b841c6826918ba296c4ec868b075e2ffa24fc38d04d229ac03942e18cba463c1c6826914b62dbc17080d5093e13261b88ac8893f3144099882716250b861c6826914d506560ca83aa855f0ecc5524269950a09a2137c3db099109a6157862f04d216d40ab85390cba34bc52a8b67231e274c3098c3f04de04b43198b1b137e0e545fb42af84d216d40ab865d14aa30f45b38b1d0a02274a134c269075e16d2134c65d04d20b8430785b50d5a157c0ab838d0a72463c157831724be08dc50f870d25061e0c3c687890e061eec857812b025a127c31989d6893f19ac321849f19dd1c368c783d9005234fc443812b093e42bc37c866b0c662b12157c55f1496273409682af15711ab60ab8a5f1806463c4ee8c610d1704b427f8633137d09a632e82e10c1e16d40ab8269062e1a2c92f8237143e1ab4941878d0e064f9456146ad87b62b0a345cc5514be171c1ed81330b3e31aa134cc0314962fe42af83db026609a455c42e18cba183c378855f0b6a28cc5ae82e116d2463c18d8b6b15062db2170c6f102ae52743c190510b8e0b82307c65d0c1d0c6e317831a8c1f183c32d868b046e291c18b84250bde18d62fb8c7a8b6b29cc32e86350b6a18f4356823706fe3e4a356c0730cb61a2e2f78b748c6b1974039860f8cb617bc567437382ae) (ReplayFast.packedGroup 6 0x42c6f98f9d007a03c47d4845f02a60d94179910481e3041c6f9803d02163e747d5848901d603c424b91050e9251343408393055a0ac441940f182163e740838df3012201b47d5848901d6037406d80d71ad6116c231827f13fa3e947cd83c7253a0bac22985bf01e21b8c84b86e521521a3494a81dd03e23c840318f59023e057a078c2b105d601b414d91cb04263df4466817301e207c40f98f59023e3c820b9d0a901ed01a6048806d1f56122407581ed00d215d439681731be604241118f9c80d33eac24482451be604247ce82eb1f3601a43a5874921461cdc340828b1f520f0c22f9417060a11042728f590a3a3c841cf81b485173eac07585d104fe3f1c7be821d20761054156839f05e202aa13fc45b08c62e541e38fa4848b07b47d5848901d603740b9874b0ef2125c22d845f08c63ea47d29455253905ce01e807704023eac06d90a32152243c0ce867b02fa3eb476981170312137c48a89031f49032e28e929c802301e47d38faf00223ea41e181031ece04147ce81011be601b47d58faf019605cc7d240cb8912010c3f1845d220a1d2c3a480cb051609fc391873705d60f7c4b5892682e73ea404b81031ece04147ce806d1f5605cc7cd82eb0aea088e3038fb082e701747d48105020237cc7d5817303ba0b2c81d89b9048907766f9944d12463df20b9c3c31f56122407580dd01b635ac339867d0e521d44868840f093a165426f84e50c0217fc79085cf02e500460818f6703da04147ce806d1f56122407580110ce619f485487290ea211f40ee84971f360ef422d8b94802304147ce8fab0912004422141dd9f5604147ce848901d6125c22d89fd093a18040818f6703da04046f980dd1ad61e8c2ca916b1f36251c3bd85490a3a0f4c314401182063d9c0808df300da3eac24480eb0e961d1c85181dd001a000c5c480110cf63d6420784df26ad07760828f9d01ba35ac1758f9b0ba20774949845283bb04147ce82eb1f3604046f981dd1f5501e67d58faf091219ac03c8fa9079a088c73a8101020a37cc7ce82eb00d23e6c3a58b9521520776059846d0f723e94a2681dc84473ebc7d5848908421a0c34490a90ea201a47ce810b02123d9c6f9890f044605f476944219f5e19ac03c8fa9079a035c2108df30212041c7ce8f6705d63e6c5ca85d108b6337c7e3883d0a6a3df4769811d043a2882210c0791f52033c7d5848901d6108c7ce810b1ece1084769817d037e19dc4874423879a0bac0348f9b0e962e54854845b11fa0bcc1c9442180f23ea40678fab091203ac11186730cfa1dd43a8849708b6515480642f183763d62111cf67007a01dc06d8223121d01e67d5848901b61a543a5874921521cdc34080791f3a041408581091cea3d9c6f9845f107a00f44878ed30447067433d8fad09d6062203ccfab1ad60bac7cd80791cea117c7e38f7d043a0bc47d2806301ee37cc08382230c6a3d9a178c851127a147428f81b708463d62111c0dd01ae0f1421580390842166c7ab40f7914e23f203ccf9b05e23eac6b58101020637cc7b38fb1051203dc3e280790cf63df476982cb04451a567d580eb092e117c73a810508863e72335cfab1f5e12240058e75020204140818f9d088637cc0338f671f561224075874700062e240c5867b1eb2208c7d6400380ce1d2c3a390a9001a000c03d406988863eaa005cfab1f5e122407580dd0122002c790806903e61cd434a87470efe125c22d846308be3e947d4900d0a3a151c26f84e3034745d47d6400b9f563ebc24480eb01ba035c0058f67020e23ac6f98f9d007a068c03e867d0ea2110e4788fb0834719ac6f941539be600f40338f9d1f561224075845f06ca125c88282ad05621d1ca268f9b171247f41cf8f58801702447d58faf0912080443e84df02a61c7400680670002002c6f981091f3a068c7d4845f06ca110c15682b5056216fc7be903b1f35068e0338df3034640aa0a9cfab01d603743398747092e118c22f8fa51f5245d48158fad085637cc01e815290fb3ebc0f680911f56122407588a90e6a4ecc3a3851d092e116c22f887c915308040338df303462424275855690fb40347d4484d837e420c89f48338f723e6a3c1d4170e6313847d746d783da3eba335c8a71f3918d641e8ed28ba73d9c6f9867b02fa41fc769425f9ac6097a2a1c8330e6249aa1feca8b03290fa62f2862b24ea414c2b183fd07d218a447c8d63115913c62e983368253293400d90e90251131632f8d0e830f33a46108187173910f69438bb487ff150c5cc43b9a7ca1be4828870b22fe2a048c54293894604cc53d40e1898a0a4c5468baf0cd62ebc5a784f118fa03846798baf169e0a4c54686d706621bfc38086450d820ee467083ff17150ee60518071077207221ffc5131985038663e865f1a4a2ebc5a78293151a0ffc0708203143103861498a8d0dae0cc438086c101c233842f0853b11510ffe5d784f1169d0a4e1ff8c2507622ebc1ff8c25074e14f463e865f1a4a491c68e8293169e08e436b82430c6a10f442646358dae0ffc61283a718fa197c692853d248e2ebc68e8293169e08e41218b8f14320e1c1d78d0b17de059478e43ff87fe131663e82930c690ffe5a78baf0dae31f44cc8af90dd617bc691429392a233cc2f186d712e60a4c1d283ff151a17bc2fa83af07622ebc6918bef0962)) (q (ReplayFast.packedGroup 6 0x1d4433c87650a061f8c26f8184831b1f046f9418b8316284c50a418b8b4e1f720c2d02b1f5105dea41845d07824b2433a417393ea28120b2d48d121d02965038a0c8017002c7d54077a1723d9a005c16500163d9c000821100ee42040528fa700163d9c0fb8f211f5e13940b28df302ee05ac76981410a2614241a6416580ee002c7b381651be603e40e68f5903ae07640528fa7090e01b40008d6b1f5e19640f881731f4a017416e847505b202fc0ee8f9d05a242a423e8f9a82e701dc0058f67039a3d640ea8ed302ca37cc7d7816b1e4207dc01f80a51f4e06140c581731f51062e0058f6700ee07646b581d70cb205940ea81cd08e2078c218944c830b121c882845d080206062498fa882eb01440544165a10201da052c077210201dc0058f67014a3b4c0ea800103f20842052cdf300163d9c0b581851e423eb42758829006a26940058f671be605ac79081f7030a3eb42758165014a35ac226914c82e7147c41340cf910237ca03bc0cf00ed057e24990e882a737cc01e806109be0f1c1e28fa91f4e4b4c66d407780ee3ec207bc2ad06c901de00080771f4a04346f98f9d1cea03dc33e8751031a3eba082c0f30203200c053407780ee033e0058f671ad610c203bc0771be63e7473a817308c61a0c39c83931f8e0ab41588f7d1f3608743dc82a51f5216fc20640779cea02a400f805500a63df47698fb10af601dc2318049008e033c0808fa70e4610b41f084c31f59040623180f32611033e231804900163d9c1df83df0e3e1ca47d7891509ca137c055c8291e41011e2448fae801700040058df3008e3c840b487c11da502a6000901e80fb118c30d40479f62011c0058df3015201f47d540a9801637cc0008fad03021e5c769407d81fa4d5c26f81fb104641c47d38fa506ea2454851874b11e2125c7ce845d0d223ea2023c00b1be600040238ed3030201f47d64083800201f689790711f4a3d647698faf00ee10b47d58fa7249a06e426f89150e5e428c365874b0f7e082203bc0010115011e0058df300021e5a005c20100ee05f40c5867b1da63eb408b800b008e13ac1f8884e808f01dc100867b03fe020c03b820103163eb41ba8fa7001605f4769867b022e03d40008d6b02c2137c2748b45008e39d404c805910964e04481850b1f4a010c89387330cfa01f43078798808f3d641ba8fa70376045c0b084df008d020e03b820103163eb41ba8faf03da05f4769867b022e03d4000809b03f6119c9ab84df010639d405481b7201606bc28e83ad0a8e1dec3a684931f563ea422f84968107026c94781d301060eb48ae82c481533e9c9ab84df022e011e4818fa5224e1cac3408011927a3eaa005c077040219ec0ff80470cf5000606b80db01523d9c0008e75020237cc05581b7001605f42e98ed300b20fe2005c0011cea04046f98067020a3e747d780a91ece07b47d5800b0912004407580db02a63e6c06782cb289a221c33986790cfa1b2c3a8839d04161ec47ac82f91711054e03381ed09120254175894708fa15d436590a904160c0444340cf802208a41cd82a2815700040d88e74808f0d2c2e940019f5e02a47b38fab091203ac04880cf092e1d243a3874d0d021b2c0a98209014e0004023803d001a3df46f990371f3a0bd4055415382a63b4c0548f670016036c0db81bb02bd033e7d58463019e3e920a9cfab1f5e02a47b3848901d601140df828b1f4a033c078d3cf014d033e0058fab01ba116c22f929d1f5102a67d7801101ba036c200810b1cea3e740678ed301e21ad405482ad056206d47cd8f5903e208a415181bd0226067a054c0f10d06036c06e84011cea041c6f9803d00163eac07591511ac202a47d28fa908b64a72078c0cf1da6036c06e84011cea041c6f98faf0022428c854890f02d606147908fad024220a405284df1f4e505c07840cf820e042c0058faf059a3d640f882890022033c10f80db01ba100473a8091020e37cc01e810b1f3a3eac7d7848911fa09dc33a82eb0d023e6c1a3839b054617441568d611f51033e06d80dd080239d404881071be600f40858f9d1f563ebc24480eb289a3df447e8277056a19d417586811f363584054827f1f51002e00886271f56147400580cf1eb214ac32986570a6a054c73a81bb037a3d9c769810702163e740ba805f00c251347be82e91f4a0ad42318a9882eb004428e800b019e3d640a98e75037a3b4c99081b70c4a35ac56541538022147406793211eb2002c0db81031ece06e4769811b0289033e00581b70c160042052c12109d620a2005c1751ece042c08381b11cea3ebc05280cf0016054c7d380f181e23ea2052c0eb1f563ebc24481b11cea05d47b381071be6042c7ce80a505163e94008854709be068c79081211051029601e87790eee1dec85486810e9a23f405282fd093905d60d88e751f563ebc244801101d6036c10081ed048a3c841458fa50346151c3bc877f0d461b3489f82071da619ec0ba82231f59068e7d780dd09be139427181a31f4d0a2e23193cf127906c600880db0362091609092088363040c7b3810101d63c8433d854d0d9242a40d84223885e4a12109c54b1eb106d600886250c4e35ac15682b107423e6a0d8cdf3121e221c73a81050511057e0d88f5880f3137c48a406991423ea2008cfab1f5e122403c8fa7002239d40348f67020e) (ReplayFast.packedGroup 6 0x1a0c00a817a820b18047d580111da601140ec8fa908be121408241d983b20f1404686011f560044769804500163ebc2448105103a116c6f9900d00ae10ac8cf41d980223b4c0228fab1f4e121c300800b000220740868df283ab03cc005894b03b21d32046c6011f560044769804503aa02340808fa703ba41c47d241dd890e0772080c0f300223b4c022800b085a13ac7d78f210346044435086810d3224f405381371f4a116c25f8057222102360ea86011f5603cc0088ed3008a02347d3842d20563ea422f8485020102363008fab00223b4c0228487011a3e940eec463020902360ea8001085e02320eac6011f5603cc0088ed3008a002c6f988bf1f4a243c0eb867d08be1d447d481510376077c7d341bb885240aa0d1c0111da6002c26f84eb292e3c820c6cdf31efa002c7ce944d16b5054626f809f001600040a88429085e3e9c6f98fab121e121c3398729081e00540c684931e4206c48748f6682a3137c0088ed3001605442758faf1e4207cc96190310cf2243c8388df282a33eac0d181511be5068e0798fa700223b4c02284df00163da403d86b70cea1a047d781a31eb207c40de929b014e147422d8a3c8363004476981bf0025068e26f8fa701e6002c0088ed3008a01ec24386730e52103c00a818d1e4207ec0cfc09f0002124c074418d80163da40c2d03102cb4bec7d74151800202320a4c0111da6002c00081f325861a8400d8681107a3d9a0a2c11109ca4b9497d414391ee4ddc884411b89be13949ab8f20808f0e7c15382ab0aa20ea40108037044a519a011c0010046230401183c5008e107c0738117819e3ec2077c45b08be100c02e8e74808f3eac6f980f900223b4c01f800b085201ec7d886730d3e011c067c02500024e4a023cfad00223b4c7d7855702de07dc79040239f563e9401180cf01de011c7d8800b1f5637cca41867d0ea203e424e88f10c0220547ce40ef81ce00040a440cf80463e947d580011f5e12240678df3011710b404540cf80160004a4180a90cfa3ea43a8809f286e1ecc22d83b7269102a6a41909d0fc5008e0118f2100223b4c7d28fad0986002c7d784e313f5008e01181f721c63e947d58fad00223b4c2618df3014b10e40c240238d4e3d9c7d28fad00223b4c26180111da6002c9ab899303723d62008c01101de008c7d280a51e42045c7d581a30152406c6f98151019d02a629c83d1147502960118fa501de3eb4008800b014a04647ac80a91be6010c0a181ba814b3ebc0528f5901de3eb4005800109c62e0c35490310ece19e428184bf031a0044005890f019f051473a40a5804603bc00880a5059a46bc0a040a581de155a040c48f1f5d008e011853b0a6202947d38081147a3ea2052c02309a6004408d888c810300040c680110002008c2398e7501de3eb400580808047008c7d540818e620592030c7310a05008e0308fa70022002c00080230e9642a40528fa9010239d4487818c810311b4162402380c23e9c040802301de121c0548df301f2125c22d843727c5008e0088022814b03bc7d690a30f05020604084bf1f4e03bc7d6848700161cc41a685030c960fcc3af8fb10e5202942094081899e03bc277406180c200040678fab010239d401e800b121e19f43a8815108be3ea404f8491008e207430080011f6223c47ce881501d10546005890f0cfa1d440768085808e125a040c01100163eac0428df301f206c43a590a91c1a02047be90a105110216077842b010a156208dc0ef1f5a00440058001021e045c08c8f211eb207bc08d8e75058a3eac0a9819f02a21aa43a881b1011a37ca0d8c0111f56000416280f900d1054e005842b1be63ec407c80690e9642a404081b11cdd046e08b8f2102323d640778fad0016046c2158df3121e050e339869f17063eba08dc1171e4204647ac81ef021e03bc7d6800b033e054435190310d9219e40f48f67010a243c6f940ef802235ac0a981d5028603bc7d2806109a20f1444690cf27c6046c29d85e5112652a42b18afa81df3eac00087c11be6011c07741d580020044162853b2342054c0ea85130a12134437a41d5802205020a9c0010f8237cc7d381431f56121c07c80ef1f4a13440a9845b092e06d43a5415381de3e9407c8011001600048b993e31cea0f1c4878fa90cfa117c14241438022144c0a040ef8022002c0d19483213a1eca034c45b08da01a2008c0111cea075493f4011802249fa009c0ed0016243c0ec86788023004c6f9803d00223e9403081b70016072c7ac80ef1e42045c87892d127de3eac0a981d708b6117c8e18fa9013e115c255814281df37cc7d581ef007a002c0eb890f08b6117c3398fa90d62516403bc51d1479004e03b80111f4a088c29e82010ab1004600880ed01de01dc6f94011836e00040088fad03ba004c7d58fa7090e0a2a0eec1b7001608246f94011836e00040088f2103ba002c104c8bf1f55078e80684ee83bb1e5c6f941d98d961b5c1034011833e06dc0ec8685002107660db800b20621b2c3e4854d1eb2072c7b341d7921e03b489a41bb9be6002c03f890f051209ac8508e74800707b407e800b0e961d3400190a90d96243c0408e0d0dee39d417b8f7d21423e72054c053015106d66f9800b2152243c0408e75051206c685a826a8347000422d8463058a39d20cfc4e31f5d061600594830cfa)))) (q (q (q (ReplayFast.packedGroup 6 0x428c365801a80f3000c7d483c31f5e3eac07e848d0016117405484971be61d2c02890a310a901a60368e751f5e3eac07e81ed0016000421781b50d92006e3a5801b040d01860db917280a33ebc00884e1023613940308fac804700fc0ce90ab21e5006e0db806922e500569468df28007006c7b3800300da39d2001c01b1ece3ebc0f680811f5611c423780231f4a002c6b58079036e000c0288673290637cc19d866c800702047d5801b1ece3ebc24480831f4e03f422d80152056125c21680031be501e600d8f6701fa002c03c8206810702047d580231f4a121c00d8f6701fa116c0088ed300163ebc03c81ed040e125c0dc874b1eb2428c08d89148103006c7b38fab01fa002c7d781ed00f2081c10581b722be37cc00187be80f3008c7d2801500161b2436290a900a2520c6f980791f4e10b481540798d8a002c0118fa50d9242a4a418df321463ebc00d8f67002a004448a811b091e01860418f208037027c0008fab00363e9c24888c88037006c79081f7033d006e03080770016008c7d2801b1be6520c339869f02c901de0088ed3021e0444055406180463e9400580510ce6520c00d8df280a3137c0118fa5002a1ca434f89151f4e068c7d7401b803605d473a401b80463e9400d84df00a23e9c7d580f308c62454243901280a30144000808b0029014600d80a100463e9400a800b1be603b40288faf034640c433c86d880a337cc26f80231f4a00440058fa7107e19cc3948375224d006e0088ed300363d640de8012803701147908faf00223b4c08880231f4a002c0008fab00a23e9c248801a80a3121c97d84e50d521ccc8934023802a0044769800b004639d40a881bb1f4e3eac00980f3037e06f47b38f59203a37cc41f8673008a02047904045823e20a2011c01500ba000423680bd242a0f1c29e8b9928cd005600880451cea0054028807700463e94236842b00c1008e01181b7002a01e47ac8faf03e200447698113008a39d47d6800b22121a5c34f816f1e423eac19a808c804701dc0228e75002a01447d780791eb23eb40088ed30016000405e846d1d8a3e9426180a50a06137c01140a580223b4c089800b0ec21d7c34c869f221205bc0dc80a480ef011473a801500a23ebc7d680111da600047d384e100ee02f422d846d1f563e9448a9487216501de7d78fad1f4e13841ba80111da601e47ac8113008a39d400581b702863e9423680770d6500567d7843b002a3eaa052cf21011b41947b3407d87523cc203ccfaf1f56011473a8fad08760044769800b00f201f40e68f6703da03f410386c90d4605bc79081fb0302027c00080e880fb011473a843b1f5600548af846f0aa101e60228e7508763eac00a80511f5a122404f80111da6002c00081b722be116c2368fa5009a130c03c84970e96428c391876311ee0f741f085071f4e0ef426484910f5227aa03ccfab1f5a011473a81b7087600548af846d1f4a0044769804d08b619b424481970016031c06280fd01fe3d9c7ce8079058e42847908f9b1efa138c10b8897094e148a00acdf301f20052022c04500da3d9a022c43b00fa01147d7407d80fa021c7d284911f5a00447698fab0026118c0de8f5900f23c847d784e30291021e00088c080fb3e9c0088ed31f56004c0de8f5900f23c840088ed300163ebc24381f3028901e60fa811f28c21542036c0111da606fc00940459be603b400acfad1f5200447698df3007e002c7d5807b0ce61ca40c080151f4a130c47b80a51f4d00567d58df30912002c0088ed3007e01ec33e8751092e116c94e851d1be63eb47d580111da6002c01f807b0ce61a7c0b78f21002a1dd424481171f4e13842a2401580223b4c0fb81fb04263d9a009c0151be60044769801302263d6404d81111e423eac022800b0002075c22f8fa90362057c7b3401580223b4c00981111e42044c7ac81fb011a3eac02280011f6200543038f9d0d223ea407b830c802b3eac00a800100da018c043842b1f4e40840ea8f6680db02340008f7d00da0ab415a830d1f3901b60088ed3008a00540368057001640847b386d720f901b6046806d1be6002c3d54013801600540098df30f560ab4046806d00c601e47ce82b121863e6a03cc001061901b61568001061a0632009c015000223040094061878e467c806401380263eb40088ed3008a002c7d3806d026e1a743b3806080db3e9c0098fad0e623eac0368015078e01e422d84bf1f622c3403e86071f3a124c2299037267101f67d58fa7090e004c7d680f3001612743a587630c7e141203ccfab1f4e121c07980111da60114078406d80223b4c0228fab1f52117c07980a70d121d4445040139f5600447698045001601b46f980131f52117c0eb401380da37cc00a8fab01e6004476980450142002c0a881bb1f4e20fc0eb867308b61a7c0098f671f5e4bec790882926ae048ca178a3c80db41c400acfab1f4a24f4341869b2146002c45f8df300223b4c02281051f5a005425f84c100f204d40368fa70202008a036c93d0d061c8c851867f08c6024403681dd077e245412c83df0cc218dc11885a50632429203cc0111da604440898f211eb2208c9ab80791f4d005649e86830d3603cc022807d002a04da082c93d0d061a6c07984c32212005403e408d9f5603cc0088ed3008a002c0468fad020a3e94261893d00fa) (ReplayFast.packedGroup 6 0x6c73b8d951d0641bc00b908b007219cc01d805f00fe1364a4d8004808b003400986ad0006144412d815701c2165c00a8001001618b413d8e130832005c3f088f30bfe14dc4ba8438807f004c190800b002a096c0068abb115e08743f088f32075006e009800b002a0004356825b001a055c288800301c2165c199862d0aee006c7098dff0832005c83787e10db623cc38b91130bfd006e00680130d5a000c288825b02ae03842cb800b002a0ccc31685770916006c3008fbf0832005c3f086ee802f087c3d0902c801b00b400986ad00060ccc0008e19001a005c744801b1f8500b6000801300160054190862d00b6212c38d906704821ea4816803f06a1005e00680010d5a3864009825b0016005400183330aee087486287e11d1223cc7eb803d11fa094c96b86730cea3f347f0908b0e420bb412a801707be116c219916a801b004c190800b00020a240068253029647fa006c01300020a24356800300d618b47e1809505de003430084311ee63f8c2ba80d8801b0034000800b0c5a00b4110821f205a00fe5a284ed086d00b600a80130642096c005802d047e09f438d402d80260004011c30b0511003600986ad00020a24005801506421444a0083510e3614dc18f84fb0482346c329865500be235c415800c8037441c47e40158002004c3568003013a00947e182ef1c32026474480ed01363d7c04f8fe100d6137c1ea8fe68027002c26f821b0026165420e80df06661ab400a809b013e00947f08fdb1ebe512c3979031252e0d3c79c40158c5a004c2b1800b0436037c00084d70c2210d2009d0690017002c9b483f7088e0f948e1871880171444223838d145e002c00a8f528023230c94c400ba67200040058337049e0992005d33900164bd42ff400b8a22111c000840b28d6158c130838d267213c451740018a220004223838d0022002c04e8099001e179c173400f804a026404e921f001e21ea005c00b002500563298b8e8027000400980150b1e4db42b48260802b004c00083f7085e043408389890b1a3d4c6b1827d04c5004e84080110002111c1c693390a22096c559901f021a163c2c992b50ca620ac029830b04e226a45738a9f156204c415f8296802300049b483f70026407a000c0551a560044000801382124692000c01100020154425871b06124692008c00100aa407c06b884b0022162c32990e5173d00460008055203e035c1f28611043a087c1f7884b01ba355412d862d26fa2ccc2ff4001800210ac217862d0b0e12da000cd5500160c84479803504b601542889081203e03748bc85e7068a114c000400d901e3bd2000d08100e61ab40708001123e2b8c1288bda801714441c34003801a3d9c00d845b002a3e940098fab00063ea422f8e7510ea0f1402e800b000237cc0088ed3007e03e403d86750d3206dc4358f59022604dc25f89c50811006e00580011be60044769803f1f5603e403d867d0ea2021200ac0151f5a004476980011be600fc0018fa90016130c0bb8faa802b00540008df30026000c7d4800b08523eac0548fa4802b3eac0018fa9002a3e940008df3001602a200ac013078a005426f9228802b3eac7d88013001a3d9c00a8f2103ee033a00ac00b000237cc0088ed3007e03e403d86730d3e4b0c0f98fae8003004c04380011f5a3eac0018fa900223b4c0058fa5009a0f0422e84c307ba1c7c392871d0eca249c2df8fb101aa141a000c0130002022a009c023001a3d9c0db80131cea3eac00a801b01f200b200dc0031f52006c7d394170e6619f4011800d1ece06dc0098e75002a0044769800b12ee00b68328df2804700347b38001002a07dc108401b8036137c0068f67002a00440008829005a048c09081288037137c0068f67002a000c7d480111da6002c0db801b1be600fc03b80451eb23ebc7d581f10a3e03e4a0e401b89be00347b38895002b3e9c79094051e42000c7d48fa7282e0044769811100160614397400d801600047d781ed1f5601b407e8e7500463e94006845b22e606dc10386c900a23eac0368e7500463e94000800d08b645cc02e80bf0752006c0018fa9078a03bc2028541044900360368e75003600340338014801b3ebc7d580fd00063ea424681ed012e002c030800d219a1b14875406180da39d40118fa500ba006c04c8011000235ac0308f2100d201e4028cfa700063ea41e190a921463eac07e80111da6002c42a805112ee37ca03cc3c522061254914859b01d213ac276862902ba05642038621043e0c9a034c06d1cea008c7d2805d01323ebc7d580fd03da000c7d480111da6002c00086c90e96081c1059023036e06e417c80bb08e63d647ce82c705aa047c8058361254e14a2030cfaf1f5603f40f6800b00d2018435186c921d501860088ed30222008c7d2801b1f5e002c030406980223b4c08880231f4a3ebc7d580fd00063ea4246800b09361d2c351913f02de4bec26f8fad1f4e12548ba4061a27e4bec26f898b1f4d008e00d806d1cea3eac0018fa9001602a400a401b9f5e3eac07e80031f5212340088ed30016006c7d380231f4a01341e0845d0152125c6f9874b085a1c8ca088fac8047006c7d3806d1cea3ebc7d581ed00223b4c000842908563eb46f9802302a6018200dc06d1cea3ebc7d580fd03da000c7d4800b00020f0c03c8fa500d23eb427088550e5e)) (q (ReplayFast.packedGroup 6 0x9a006c0310c5a48d4298849322d6095c2ff87e50f96159422785cb26fa109c02e8551020e040c00685330a32468a006c5310c5a15943f2937d001a2eac2a880eb01b61f2c2df86ad070201fc1c6930d0006020401882270a260a2452b40819d2e3bcc0f980051dde3b747718ef309120ac4363407f87021ab43e580310c5a14c41da87c7063601ee4ae806f95463b8a036cee31b4e3a5c139817880bb48d4464405787de13da028c493103d012e0368b108083391c1c6403f92be12b4013805122ed00f601f8609137900ee18583f513462a5c5608ad5154e2b6c17f81311dce3b442cb8ee4806b158c7a980671559008601086d0806300c4298807f0aa900c601a807f0bbe00c401e803b00ce0214a2385df006200ec01e803501064d6c130806f0c5a17bc8e6806700f6021c02083d923ca015c03f805d069a012c0308adb197e32bc645827b010101866d884e51b3d012e2cb80611d6e368c0b8804a80df00d4018803d0bbe00ec033808326b64d3c037853d0e120902025c04b13da27a44f289ef13c6158429085c109c2461a043c0410bbe00ec03380830bde00f48e6803123ca015c01a807f0c5a0174a14807b031e0d340258ff309ca3d0a03dd03f23ca058c1a086468083020c2f7803d239a010401891e50bbe00d401d806700ae02149008fef00fe3dd402e8f0700f63882042d1e50106177c3168647209a14545309147067e004a020c5df0076019c0188083007a479401a862d004a0104323904d0a2a29841e48013207e0cfc2b64041807618b404180350bbe00c48f2920100ba50a41e48041010a18a419e937f0061021602b80830bde00f48e686ad006a01fc7ec8f6f1c2601ee0be804a80bb00f401a808300fe1ae42a9853d0a720502020c057006247942ef8035240200ec04185ef007a4734356807f28523c046d48ebf1dd60f2481f804102c6021a020c62d067a18a201dc083007a00c401a90430c8e40fc839807b007a00c482180830c5a189401a914700ba00ec2b393e30ac6479415985870ad218f402b807f0bde01040428005011602346d88d9f09ca027c2cb809a813f341c67d843f19a1026e1308da2811b15dc300848b050e09ec1308ec8811736a475f80879d3605c402540858bde01fc0418057006247942b18035056601ec0258085010e376c0b48dbe810f05f40d940858aee17bc03f8083006a015c018863d23ca15a42b1803d0b0e410c159856727c618b431291470076017403d804100961804042817d02d6268478982870915021603d85ef00fe020c01a8057006247942b48563007a161c82182b30ace4f8c3168625228e00ec02e8041009602142cb808702d209846ea408784c236da042c031006a00f482180830c5a18948a3903f0ac601fc2ef839723d64c7c9ed404b93d227bc21f89e28083063c0b98c5b28a2010407a80ed1cd501060208f791d1e3d1c7cb81bf03d611ec1308fb480832d2c04284e502223a2c7ba8f95037e081c020907d0d921a6c02540859ca23c6c78f81bf08f60984792407b8062479401a8647007a410c041862d0c4a451c02e903f0ace4f8c2b182b30b0e15a42f791cd0c7a015c03f85771cd241cc0428f0b1fe63ddc7f78e8d031e3d0c5a5807a810b39a43008085010e09ec14382611efd021e62381990b7902167348ddd1c4a36ac70f8d9b1b8207b40b4807b89ca213201ec03123ca00d42ef858b208617bc041828f0b2608bc356807f0c1a49fc2a7814100de0d340d089e316f22b646424031806a020c2f7803d0d1e17bc04185df0c1a01fc93f803d0aaa14e44ae81410aae13e401a89f3196a29c46488b8700f60f640188cc680f7177c2c983a30a9e0682018c95d02821ab404185df006201ec19586ff0f2a17042ad91a3070e3bb203dc315062e2f841d78c1e806300c43ac87d112b501d65758a1a807b17bc2ef8083071a1ab403f86010c1a153c1c3803c80cf4c6c2c64057806a020c03f85df0fd216349b4856700ae4fb42014035a34a1c6401a903720e24da201ac07f010635b493f86ad0e32146404285ef234a00d40608601007a019c03a814112ba369a03ac6010bde01fc04191a50d5a021493f8d6d0e32146401a80c1007a018c30085ef00fe020c8d285df0d5a021493f8d6d0e32146401a80c1007a289413d85f30e76000a033ce191ee63a2403d817d02823bd201ec38d01aa094c81b8fe31c323f0c7b98e891fce03f43d88067091207b43a58747215216e4487800300ea0d3c83540358c020ab41838141006a0e3406a854f206e242c8e6813e806b0504156860112ba3bcc7778ef5091200943b4801f006a02f480f845700c6369c776803d08be13ca042c7f70e31020e03f86de810310fc76b407fa34a18b4218407b93f24f2c4cd407983360ee203bd15726ad01b641b8bea80d326c4514406392ba076a030cea10b2e3a4a02fc53b199501664cf838c80731594069823d047e06b4227803880a3016408c81d3027901161288002807f2e9c4e3402d84ca0944001838306664dfa00dd46903c5005e5d1852e802b2ec45574013a4ea3d4c39380632221003623388aa8017002c32d800b10260e1c1b7800d099a090c7c9400d9232002e1858aa30486175c1b7938c8003004c12d800b0002144431683330d5a0c840018015005a00340ab8abb01c2165c01f80451562) (ReplayFast.packedGroup 6 0x2242d8808713b502260448373029a3402044c5a70b560dcc043c14d032502160c58a171422020e2d880e081034fcc813407f95e2524203dc605002901161b1804480ef1bc406a8e6080df144c09c403b80761824010403b939e19744e64021804215c2019c02102a90056567803b00662ad45578015062a47941be89a715d249543a28ae4800f5284003406d86ae0a42032c3690dd5018e4328f5280c303cc8f0405d8c020dda029c3f30fbd014645d89d0809f15bc3c8404d91a62ed201fc6550c8100e61d483668067001401c8ae5285200ca01ccaaf0072288c57686ad007e011e0998852807300e4323803280730df4557803915ca0d4c26e8afd134e16b457492bd007f0ebc55e403b8cba2bf201cd429070d00ce26e8afc80572b04013c0210541004e3a98a5320ce179c9e88012804300c4014401f87ca49d200bc5f5120d003611c855f052a2224843400780720342002c0050bfa250c2fb803b000e144c40f80270051001e01580050be6001c1138005007e00344a185f30a62005ca1791b70a36414c005800d070e008200bc007000a17dc0398157128613e42f986ad25c61edc37d8785005648d401f93eb076617f420088b5002e0ebc1ae85310d4a1f9401d8527035e456c8cd8aa10066007c02385e9064a0b9416f83450c5245341fe822f07b2156ca2883310b022e5a023c249052e24b2003c03f005600ec00680050bee17f42f99235008e50bc0cb81fd01d2005c9f5820108021ab44ae800700a2013c1d582a70066007c27a8249009a0a5c58b8b090daa2cfa028c00d246a00142fe803f285e07f49f586ad01d2041c298852900561f9401d83af07320e0427a8d4308d62b7a003c02b001a00fc4ae86ad007614c400383af0de60e046a14007807e14c40238529089600142fb9235285e07f42fe93eb080217a41a283d9005600344ae86ad01d2041c00b80eb08b61f9401d894309f216548ad919b064a0b948a6844507fa29e41f68187000e01447828e9b1dbe3b5424481f30429014624380610e0a4412003cf03000e3a72023c00d128612cc02380510a360086298803f0c3e1bcc25d84b3000a48d405b93eb0cde20a40104051808e00ac01d800d000a17f42f9923500a20ec407480170d5a01ea028c4b30056003401f8005128613e42fb85f3075613d4026895d129226444e8805104723532028c3170d561be4385936119ee0cbc686404d94a2298c5488a3f151e2a2451882ff04720ae2023c00d070d00fe01f9235000a17f42fb86dd03fa03a400b802b0b8e01cc8e3831b007600349f58401020e1ab44ae838100c63bb46d38edd1dc63bbc38282b106c900fe00285fd0bee1b7401585c703fa0ed41cc8073238e0c6c4ac87e50076003451b86ad12ba44046a1403b800a16dc002803b0ac61f944fb8140807714c408e80051286240c01587e5027a0504029862f095a2b7a015c5b7000900863da9336801b00142fe92350a664fac12b8141000a17f42fb862b0a66250c28c9235001a03a400b93eb0802095c3f2937f0b8e0fa41ae802b0bd20d1484691f1004100ae9bf8005246a17f49f582570bee171c1f48531001a0ebc35287e501d2041c200862b054e0eac121822d08d62b7c03288ec802f042c9f5400d83f24faa002d3eb246a14c4002800d039614b42498256801b003433780050a6204744a18a4d0282240c1c7831b007e17fa006c00507660ebc0a3932102810016015800d076648d4298803b04ae083c241849300a217ec24a852d039e07340f385310a52187c95f852d1286454c03b870f075e1ab40028b9909ea0a9c0238017070e01ba023c38d01aa16241c38954802f005c4a480470d9e31646748cf905fe20c2023c13107cd005e4da8b0902622cfa002c9430a6214b403b870f0666147402384790bd60ab40028157002e336402e80e1034204c40c5400580da00147838fef1fe23a2c0268364800b01fc0028ea11e220b04787407f809a020403f8f431e8a0d94728407f822201fa040cff31d1e0d947fa407f89ca4434974854480db3fac7f68eff1e7e092c7f4405d82ae51e2023c5310a5a14a438783af00ba0a9c2a1804680bb12e4005854309320b7a01dc02b001a0ebc1d9853104221a940858107020600ec02e85ef0ba2172c86486590c5a002a02ec3af12de24442e3403b875e14c41d986a50fca250c91a865107fa50c41d583cf252625bc8b582df0b9a02c44fb86290a3612ec38d878c805700344a183af076648d429885330a3200ac2e685fb154a02c412b86a50b96468c014402ba46a14c400683af076600ac4b785ff041e124c29681cf039a079c298910f0bfe124c1d98ccb12860ebc4b781a702c2146429986ad0c8e0d0c044803b09ea00a201dd20100522e6402e8589066e00ea02ec34d02aa00ec13a805d0822038c27288191c1e3f4202ecc8d18122cb446e8b78805748d445189790b8e042c488400d8a62003401580830aa100ae0fc805d0bde01cc91a85310bea228c45e84cb076a154408386ad07020e3c0158b2504ca000c4ae915300ee01b202ec00d00ba14c403f80dd0aa2040c26380810107146401440818bfe3074005407f83f248d44648493076a21bc108405da46a4354265400d8a6200c4006810b061e08941d291d8801b00c4298800d0a5a07d41da91c70352447c4a94027a4ee))) (q (q (ReplayFast.packedGroup 6 0x1ab400f905326923f847f185a10ac60154214842d28824b647eb845d0c8e008c57140558d5a007c82993491fc23f8c2b1862d0b42231c32480550e36026447f893080ab015421585a1003e0fcc20e80310d5a3f94324830b051229f202ac6490d5a007c82993491fc23f8c2d0841d082e158c316936d1fae10e422e805512621ea4250404382463d5c064803c803f010c2b1809100031ab402785a31fb600442ce86ad1aaa38642c48fe300023f8424981aa8003121c000859528960f0c395872f0e6e1a04818834907e61ab42b1862d1542007c30883cb0132147474484411ac2028c030401f8d5a0ccc0878123024e3d5c79c8f5f1dea07bc0b5814e80231ab42b185a31aaa386402790530c5a1764a5088f30bf2019c00f84fb0022184447c8123024e3d5c22889af1e723d7c77a89b9218a05ac156893f1d11010e00086ad20a6106c20b8fe3011615dc3568fe5085210b44798fd71c32114c02180f91fc2196c42c40a787b608dc35680b70c2e18642c192b704dd024e429812d0079005e04980a7002e3464304815480df00c41bd40178126029c01880290c12344459b85f319da03840548cff17422bbc037878b0eb6418400b8c6e8153143438c40a7814e02cc04d80a9017219745fe40b98c7a0db418b865d18ce17cc6348425046e2b1a059c031013502a632e8b6c814f0ebc03985ef0137197463640978c5a0164048838d0c4a4e643d240938126196c32f8c6e812b18b49fa8034812718244a6409190860e3203ac6ad22d100f64f080178cbe28742f7865f143a00f404880050ff6005c29d86df149a023c5e780e8802f001403a8017070a02444cd8a0f0cbe287435685f508aa024c1d881fd013600ea049c65f143a00f42f187fb1201005e50d865f143a00f40188a15000a283c3fd83b30bea03a400b808f13f20e2c1ed8a03014e15fa047c5e30166020201ec0910cbe28740188a15007a1ab44da87ef012a023c50d809713960ebc04940978abe291437f879508ed025632f8a1d0bde02444fc865f143a00c43f7899b142a00f450d890514062cdc4f94093801a00ea048c65f143a1fec451408f8cbe17bc50e406f8b524d3202fc6f1171a28fc5d08b63100e2c2201bc0370cba017a003c00705c5017e01b805f0cb623d202fc5ef10fe00c4471805f101a024c04b88ef01a6462442f879f0efa1dc446a917f018d017e049809510fe1ab4037805f10fe00c44718237106901be0db8037099200c4471405f8b8a0ebc458403780de017c01b942911a900de02f8037012602443ed812f038e1aec35e875700de025c828917f11be3cf452e88da80bf017c047885b011e017c3e9808f00be197c439803110d200dc049809104061ab409681c10d7a1bf444c8330811f197c04780a9113608cc00a40a98062023c054823904662112054c82d012202a41c883fb112102a62f686f1105a224417d80d0811f023c014860900dd023e01b80930122025404782b70dda1b040e2820301d5023e17d8031002900de02f803701220254400808f102e201435680a90ffa08cc15b86e90dfa0cc409887cc815300dc406805f10020bec3fe408f80de1454826806e80bf01bca14806f000a00dc0498097012a023c35e86bf0d761bf43ca90510e1602a48bf85251116185425288cb126622dc287805f0182172449d40a9800a00dc40d88df111e24d4465813311724aac1d788a4811f001401b8093012202a4047881b111e465449a40a9806e024c048880d10fe465446a408f806e024c048808f038a02a410187e6811f201440b87cd0d5a03b40988809019e0ebc405406f81ae23ec01b88250126024407887730d86071410187f8806f024c04b80df0a7a00dc37390510e161e4c00280ef12ae23148bf83a7128218bc0378983006246b44b3918912f901be06f865f11f500de06f803710f223ec04880952332260c018896724ce215a01bc00501be02e449780f5011e025c048895701e61dbc3a0879501fe25f4492829f006e259c07b80b508d20f6c490806f128103fe06f81b714f246244b380fd8c5a0b2207bc0df11f6024404a80fc817303d406f81b714f223ec048809501720ffc4b380f712ae03cc3b78795231225f414f80fd9a6a4b7c32f898281ef02e404781a9208e0784515820d089203a207ac0df118a037c07787130ee2035c079c0df01e3024c04b917f1282463c5ef894e81df232c44f40ed8126025c8bf82cf08b1038e1d88aa481bf038c1d480de81c718241eb84f90a2a037c1d380ed01c6222a076c88501da1ab40988945019e001445c40ed812202543ed87d30fb2232c3888645119e46643f680eb80621fd2071c093012a23543f38867116e0dac2e282331081037e15e8f8281b31ab419540a9812602448ca80a881af00144ab40d38122025447440d18122025411a91891cba0aea067c971119502a605481c6818f001446f40c59dc63cac0b58e06818317ec1d88ae10036212201bc0370bba15cc14e89ae817f0d3c218817e817b2bbc5738abf0b3e2ac205dc3f707ca1ea4316841d0ac6013c12640b7846e0f6c19686ff0e021e2429f40b184a20d5c00140ab87b6161413740a9825e00f2053c3bb0a2a144c052c0290062355a04fca79055a013468c88532051026e0cd8f5c8117022c046c53914ed022e31e898e8113276c2d88372810f) (ReplayFast.packedGroup 6 0x55432f8b650d5a4794010834d075e2fd495e9429007d00ce01987eb0caa194c052802924de1764356822502aa00d458c8c3700722fd446e802a807302941d7937e806b194c32a80a5005249bc150401b813202bc0714009803600e4004801110c61edc02180410eaa4154141813111a5002600d8039006a002429e807300fa18f43f840098a7a01cc03e85f7173218f4044800917460d6c1c28085285a021c6a440378a7a24aa01ac65b006a00dc01c801b11a601cc2fb853d00be0c0c030400992f6002202fc9970a1a055201ac03700e6001402f865b00c618b42b280350072001404b887680c7010401c803700c6204a02fc0370072010402f865b00c718f446986231226184c32e892d1536312459d922701f5017e00d803700e60c0c01c8812806f0ebc01b4043800a196c01c809a806f00e44698039006e010c00887b70df61ab41c6822f0129010e01c80370c5a006c2f287c311b249fc249909f248900de00887b702ae1ab401b80398036001401882e100221eec3ca80390cba010c75c83af08fe22cc472886111a248b447040439146006a01cc3b30bea00c429e83a900724b7c273801904ae03a40f280af048d006e048806700360ecc2fa80238bc214ec00285ef0aaa1004040401b8d5a006c031801b04d208bc00887b700461e1446985ef0cba01aa00dc01b075e010a027c4c91601010e03980050bde20bc1aa865b0cba2a6c44e804318d9006e134808f000a47f403b804f0036055c26480691025006e02f808f00ee013c2fd8269045e001404a87030f7a004497183b509f207fc4cb801b204a194c2ea404f80e600443db8355113a013c45d40778bde01dc039405f84d2023c002805f0062090a02fc09f02ae18f402f8354813f027c3db893925c5027e134822f0df6025684388ba811f023c048c06700221edc37d86ad0c7a0d54469889d27ca0ebc028408f8062023c75c87d704d1023e03385f50bde0ecc00280e9011e01de134822f006200443db86fb0f0a055c35683af0e3213e432e803f00d6421c58e8a4a80d701dc5b7406780e617bc264881300e617dc0188a410c7a0dfc32d865d093d018e264865d11a600c45b740619026196c32e892d15360de42408c7a80bf227432d865d12722a6c0998623245631b202dc55d0ac2347a02ac37f016100d68bc82db006a1a1a027c6fb27c901260248609069901265b980e0808704cc91540418cba00fe01f8c570cb621c462c403f958600c4628803f046e2da201fc87118b200fc5de80110f6e1e140188c510be646f4629403f90e23164356803118a217cc62984a916d100ee18a86ad067248ea01bc9ab11a500d68339179097900061d7808b007e17942b180230d5a00443db86fb006e421c117859107b2000401d83ff0f9e00d43aa80410cb61db459e404184662a4a01bc001007600fc1ff8036807f008c35680110f6e1bec1c6822f065200d400083131106158c31685df25da019c8a3403b800200ec11783ea807700d401186ad00221edc37d90870662196c0188960806b00040118563008200d401f87cf00221edc37d822f0d5a0cc4843865b149e04b401d403f80461ab400887b70df6158c020822f210e486c316823d040a49cc31440358a8200fc1d492470ac6010411e80230d5a00443db86fb045e421c90e82050ac618b43568a87006a18a201fc0110f6e1bec01180010ac60104356822f210e00de3e788ba806b189c189925d09b50006000863d070d008e01888d2802300440ab86ad0046022c2f983e28047004400fc031015200a2008c3af0022197432d81570d5a4b8c00288d309f231b442e918f07ae0d54023889c802319740ab86ad0076004400f864325c618c42f98c00803f00ec32e850117f6463c5fc40118c6613fc321400f8c5a2b4a000c5630aee1654356833320a600040ab800f0022510496c858b11e6191c1d782a9003e000c959934915460b5c7e48fb71f964a441e086d30db61c8438b85bb05123d4448f8e7d00920f7a00fc5630022162c000800f288223cc1d782a90c8e4b640ab90530aee1ab412e8d5520ce2a8c16b82411f923edc703805b176639f400f8fcb0bfa114a00fc46125ae2cd46718ce511ba306a008c64700220f94000802507ee1ea43168563009e23e40078589017602541d783f307ca000401283f70f5218b42b18011009e23e40ab800f0d5a28b42d18aa10b1229940918f5720a617dc11585f3007a05b405f817f05a6031426a895d0c0e027a008c00f145a0f94000802507ee1ea455080bb02ae158c31684290c92010c0d284a0801f00040ab80250ac618b4323936d04da51ac99c83e51186003c214842b0086184411683af054d003e000802526da3d4c1f2862d0ac609b446187a90caa4ce4a358b230c8e055c82986ad009e168c30888f9262e049c7ab803f0bb621b4061805f001e28c44738b4910a62c5a007c3d90d5a257476782330179000682985630c5a1ab400f8023009e168c0088001269e191c9b68f5304da2c8ca3583e50caa4c5c00786110f52230c0938f57007e12ec4368ef50186176c02f8ebd0e1900062b180230001004601180112671008e01b86ad0ac618b42ca8333082e10742d08003118e01ac01185d929424ce43a7806700c622bc46190c31fc6386401a89b91f8603e429382ef25223f9c84d8f5e8047)) (q (ReplayFast.packedGroup 6 0xe9c01b855109f202141c2927f041e095c3c38495019a035408a879b0f021d5c00d83d90afa4c0c008401b874e247c05a886b05a20c8a001c00501060ab40db80290bee00741d7829f00362bc413286ad183a0e0c0018fc31d120bbc10c90bd206e3862042c49300f5020e1d380fc80f7147422a40178a62005a035c6ad04cd00c635688dc804b0e943704023800a013400fc65f011d003631c8292800b008c012807f006200242f78029003e026ca138005010a1ab40064005800a005c03f801f00d6463c04c84a5004a509c04d8031001217bc014855f012e1e741d7809c80d7007c03f809700fe00c4004801f01360094a13823900fe027c04d80a901060262012c06b000a01fc012801f0126199c04d801700f60214037c853005b04b401e4025805a1b7a00fc5ef00fe001400b802900de10fc00f80bd0bea00c400485f3131a03343cd8757018200942d488d9004209bc02c40c1887e00c4004898d0f361e0422d92831cc209e4060823700b102ae31d8670805f00bc356803d257a0142041c5c300790106062804d0c4617a402090af010502a60548012804717d429d8bcf004502a605480c7231e143400283d7171e037c00b853b094603541ed80d70cbe02cc34580ab005217dc01540c7818e1e2c3ad80a9231e143400283d7171e037c00b853b094603541ed826f01ae197c05940c78152463c0028b8f002e14ec06a80c701be09e414080290bee033206fc03f0cbe0042063c50d07ae463c2bb857b01b600ac06b80c681b72e3c29d850d152a1cf425a8a6c81af001400b84a3009a188c06780910b3e2c3c02883af00ed035604a865f012d01ee11d8031074a0ec42fa84e7096100b603d823a8013002401640d38012131201ec0090079012e004804a81a3002449440cf801210f2066c00901c103260048bd4818f0024a3b40c58012245a061c009250d03060049494817f00243d740bd801231e205dc009154502e60048a78816f00240c140b3801220ea057c009130902b60048d0e814b002460340a38012320a04fc009199d02760048bda813700245c640998012334a04bc009189502560048ce48127002453a409180122a42047c00916ed02360048bca811700245f0408980122d4a043c009165502160048c1a8107002461440818012307a03bc00917e501ce0048a6280bf0024528405d80122b4202dc009149101660048ae6809f002453f4049801204ec8fc802c8053002464086f10e2a013c1d780090de21c540248a8f17e200a467b876b28561c043ad8005002e41549db84f923d20024018802d07b62e2c671402980121bc45f88715009e00148c78539002e3434252865f1a4e00c402f802d16a21e7402d8028809f00243788c2700922a3c0028093002d0126024853d00b2013c106855480b314f41078554809f00244bf88bc809300243d34045966e004a004c013166e0022016c045007a2ea40168a89025a31dc1018371000a005c9f083af1845011601e8ba9005a2a2463b820306e22fac0248d05029a0114161808d19e101265d4802d151200f45f583590e021b0437f8795025a31dc101800500ba463c00b81c31a4217bc2f9804f0a3e1f5468f4045825e3cf427e873e805b25a4a3a88a31a41007600d82988023002467c400180fe31944eb8001008a3172000c02d00221edc37d801d0d5a00045b580090a8202b4117908717f60e9c9238124805b011462e802d16d5011631e808b00ed00b600980730c7a176402c8ac5045e0e145df804524ea4fd41ec803f164200b2022c049261a011203bcb6b18ca0074356808118c617cc0358077009216bc58f8bfb0b4e16d2040c65b18c901fe3048012804f001400b401d80121ab452c807f16d60074013812d177e2fec82e801080ff00c4092401980322f9203ec0191e6101ee00c843080ef0064072406b80324b7a034c0190cc5019e00c86f280c7006484f4061803247aa02fc0190729013e0a0895d0d5a0e14779404380321962020c0190f8d001e18e80068073290c25740358032145a019c5d904bd00be00c80cc805317cc0704027875e013c00ec3330992204c19982e0803300a435680131afa00646b78d77005e0074316862b0c0e522c216842f1ae635c434980031aaa35742bd80271a41007600e802f80322702015c5a50105007601486ad1a5235f400c8d6f051a01ea00cc0190132007404e802f22aa3352010c00912b900663158387003200843568d7d00560352014c62b070d006631580210c5a00a400c85d680530084014801980320c42014c62d04861992010c10b0212036c31586ad004218bc0148009007900a631583871aa61fcc0be802903122082015c03301d20c4407380dd0be100a60148d488043008401c80190c9a1944315836f00561874486816726ce00d201cc62b06fe0dbc316862f0486357400485d68067260440a402180420744356802b0c5a18ac005890d26560ab401986ad0b2a137c315862f083a0e1c3f987ff1aa635dc6b98487172215ac2098d711a921cac0ad8681275e247441040358c5618b4019c579292100ae35680210c5a18ac03f40299a5205c46a940278c5e0022010c0190c9e2c12009c02b004e008401980a500523d4c8f28012804f009c61a402d82624d72015c02b005200c40aa865f0d5a1654010802d1771008605280290062) (q (ReplayFast.packedGroup 5 0x41c48039267220e493c400b800202e418b80cd06fe002c00b80258cbe017200bc0cd00ea0024a50803300a602c4064400b804e066c023803f01161c1c02c40078bba001403e86e100f1000e0008389001617642b28027267223cc2ea85fb01950006000802b006e009435680050006022402680150466001c04880710dd21bf405b8330800f009c002830b000600943568007005210fc01685fd00f6005a016c3af019a001400a804d06fe01dc13280b08007197c047865f010e000c012c0050175000e32f805d0006033401386ad000a0c2c2fb8029010a10fc00bd3d51f95000e036865f075e0232000c005004a0144014800100060ebc8c78023074a001406a801d004e1b8425285e70012157c00b865f0f1e023200bc077014618ec53d40038006001400b865f016d005e0118003005a01ca000c027000600a400085e7001200dc21f855f000a170406f879b0f3e128c1ed82790eae1d0c232826f0c06033a000c003075e008c1d280290086015400080170e021e7c21f80230b82185c06c40178046000c00283af074a010c000802900aa037c251843f0eb61dc48a1917f010a07c482a93b707b2289c00b800524ea1ab41bf85ff092a3f62000c005019e00040684055800a0254000809c804b00142ee802b00460e940128079008500962ee802480570014028401784de0022007c00f00c2194c009400f800a003c051918f002e02a4004801309ea003200bc65700272e3c009400f875e008c300918f0cbe037c059808d004e00042a886ad09f248aa000c53b0001001e18180828003008c00b83330a7a194c18a80010012001c0498029012e02cc01f843f094600ac06685630bfa003c03d836f06fe3bb2015c56119ea49b2000c0d5002e037c25185770a7a0f6c32f8055016600a49db938f0abe1d6c009802b0f5a036c00040938cbe003629e809501220044311804d019e005c42984a300a20ebc03b8b0f07b200341ed8008801b194c003802924ea03342b0800c80f3015400380090a7a197c00880bf01ad015600380090a7a025c29c80b3007e029c02e40078a7201e401180930ca6159429e800f00e602cc04b80a5000e20446ac8086800f001c2fb825f011a033402a805c8127008c03c86530126014432f80070bee01dc12f80cd00aa0052049c0230ca6159429e8539001e204432f80950122030c6ac808880f3008c1b780170a7214f404980790cbe01ca03cc0170a7201e406f4093812201e400840838006002e002800a806f001406a401d81a6000200dc65f010d000e1d780350006020c29e85510a260d7a001c0830d5a0184013853d0762002400185bf000a) (ReplayFast.packedGroup 4 0x1fc022802300060014000800f0039000600380030002001400e8195015213d40044007800200d40038027007a1ab4002805101be270c1eb4003800214ec0018554800f01a4024400389be000c28d8b8b0001000e10080010a76001c01e86ad000a000c010800b257a41843ae86af0d861c0c0c8814d0022072419880a100ae002402080010a760034033865f0149004602f83af00b5003600081c90142015c025865f075e0292005c0270d5a013c9f08081075e00ec0454003800200140018009005e037a003c6690001000e2f28063126d000600280030002463c051800d002500060038005000602b40058089009a00040088029000a000c057891a8023028c03280148017001400180270002013404a8623000e00641698029001210fc00590af132a1bfa005c0050006001c00c802905a600242af853d0146009c2528001009a0c5c057812b003600f409880ab002201dc45a80cd15e218dc83b83d91a7e1662003c003000a188c0138001009a024405b88528007001c00180010052005c004865f011e002c02e401b841e211a00bc2d3004e00041b780230cbe01bc039400b8b6601aa003c003003600a4000801f00620092001c6ad0bee008c00180070172000418b80cd0032009c002800b008e009403a800929420abc06e80df004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30791 : (runProg 6 (evenMask 217) (s30791,get4 s30791 0) p30791).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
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
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h36 h64 h76 h84 h90 h96 h104 h111 h112 h116 h123 h127
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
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
  have u119 := (R (R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127) u128 128)
  have u87 := (R u119 (R u95 (R u71 Z1175 71) 95) 119)
  have u31 := (R u95 Z1553 95)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s30791 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4055,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z758,(R Z4865 u76 76),Z758,Z758⟩,⟨Z1759,(R Z5516 u96 96),Z1759,Z1759⟩,⟨Z2878,Z6822,Z2878,Z2878⟩⟩,⟨⟨(R Z166 u36 36),(R (R Z4264 u90 90) u96 96),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z983,Z5026,Z983,Z983⟩,⟨(R Z1976 u104 104),(R Z5648 u96 96),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3373,Z6993,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z361 71),(R Z4472 u36 36),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1200,(R Z5198 u90 90),Z1200,Z1200⟩,⟨Z2258,Z5802,Z2258,Z2258⟩,⟨Z3569,Z7152,Z3569,Z3569⟩⟩,⟨⟨Z559,Z4722,Z559,Z559⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5357 u36 36) u90 90),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2584 u58 58),(R Z6622 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3763,(R Z7499 u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4104,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),(R (R Z4909 u36 36) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1814,Z5557,Z1814,Z1814⟩,⟨(R u121 Z2953 121),(R Z6867 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z247,(R Z4308 u90 90),Z247,Z247⟩,⟨Z1067,(R (R Z5073 u84 84) u90 90),Z1067,Z1067⟩,⟨(R u57 Z2086 57),(R Z5672 u36 36),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3424,(R Z7051 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z427 65),(R Z4507 u36 36),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),(R Z5239 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5860,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3633,Z7217,Z3633,Z3633⟩⟩,⟨⟨Z621,(R (R (R Z4755 u76 76) u84 84) u96 96),Z621,Z621⟩,⟨Z1490,(R Z5395 u90 90),Z1490,Z1490⟩,⟨(R u119 Z2658 119),Z6733,(R u119 Z2658 119),(R u119 Z2658 119)⟩,⟨Z3809,(R Z7585 u111 111),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4151 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4953 u96 96),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1893,(R Z5600 u96 96),Z1893,Z1893⟩,⟨(R u64 Z3089 64),Z6897,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z297,Z4412,Z297,Z297⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5115 u36 36) u84 84) u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2145,(R Z5699 u36 36),Z2145,Z2145⟩,⟨Z3456,Z7076,Z3456,Z3456⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4583,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1370,Z5280,Z1370,Z1370⟩,⟨(R u126 Z2393 126),Z6114,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3675,(R Z7278 u104 104),Z3675,Z3675⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4793 u76 76) u90 90),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u1 Z1666 1),(R Z5435 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z6758,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,⟨Z3868,Z7646,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4204 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z4988 u96 96),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1931,(R Z5621 u96 96),Z1931,Z1931⟩,⟨Z3317,Z6934,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z326 71),(R Z4440 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1124,(R (R Z5136 u36 36) u84 84),Z1124,Z1124⟩,⟨Z2194,Z5745,Z2194,Z2194⟩,⟨Z3519,Z7112,Z3519,Z3519⟩⟩,⟨⟨(R Z541 u76 76),Z4680,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1401,(R Z5337 u90 90),Z1401,Z1401⟩,⟨(R u57 Z2518 57),Z6374,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3726,(R Z7375 u116 116),Z3726,Z3726⟩⟩,⟨⟨Z702,(R (R Z4836 u76 76) u96 96),Z702,Z702⟩,⟨(R Z1738 u36 36),Z5471,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u126 Z2812 126),(R Z6791 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R (R Z4004 u36 36) u76 76),(R Z7757 u116 116),(R (R Z4004 u36 36) u76 76),(R (R Z4004 u36 36) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4063,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z782 u48 48),(R Z4872 u76 76),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1763,(R Z5521 u36 36),Z1763,Z1763⟩,⟨(R u64 Z2898 64),Z6832,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4274 u90 90),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z987,Z5045,Z987,Z987⟩,⟨(R u7 Z1986 7),(R Z5655 u36 36),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3380,(R Z6999 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z366 71),(R Z4477 u36 36),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R Z5206 u90 90),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨(R u112 Z2269 112),Z5808,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3579,(R Z7158 u104 104),Z3579,Z3579⟩⟩,⟨⟨Z563,(R Z4734 u76 76),Z563,Z563⟩,⟨Z1447,(R Z5367 u90 90),Z1447,Z1447⟩,⟨Z2605,Z6714,Z2605,Z2605⟩,⟨Z3780,Z7512,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4123 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),(R Z4924 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1846,Z5584,Z1846,Z1846⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z6884,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z270,Z4358,Z270,Z270⟩,⟨Z1074,(R (R Z5080 u84 84) u90 90),Z1074,Z1074⟩,⟨(R u57 Z2102 57),(R Z5677 u36 36),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3430,Z7056,Z3430,Z3430⟩⟩,⟨⟨Z436,Z4535,Z436,Z436⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5244 u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2342 u111 111) u125 125),Z5990,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3642,Z7232,Z3642,Z3642⟩⟩,⟨⟨Z635,(R (R Z4766 u76 76) u84 84),Z635,Z635⟩,⟨(R u126 Z1546 126),(R Z5406 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2670,Z6741,Z2670,Z2670⟩,⟨Z3835,Z7591,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4170 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z915 u90 90),Z4964,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1899,(R Z5605 u96 96),Z1899,Z1899⟩,⟨(R (R Z3120 u123 123) u128 128),Z6902,(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4422 u36 36) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1107,(R (R Z5121 u84 84) u96 96),Z1107,Z1107⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5705 u36 36),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3471,Z7082,Z3471,Z3471⟩⟩,⟨⟨Z493,Z4610,Z493,Z493⟩,⟨(R u95 Z1378 95),Z5290,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R (R Z2425 u48 48) u63 63),Z6194,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3690,Z7293,Z3690,Z3690⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4800 u76 76) u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R Z5440 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2745 u55 55) u61 61),Z6764,(R (R Z2745 u55 55) u61 61),(R (R Z2745 u55 55) u61 61)⟩,⟨Z3966,Z7689,Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4231,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z971,(R Z4993 u36 36),Z971,Z971⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5627 u96 96),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3322,Z6940,Z3322,Z3322⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4451 u96 96),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1128,(R Z5162 u84 84),Z1128,Z1128⟩,⟨Z2219,Z5759,Z2219,Z2219⟩,⟨Z3530,Z7129,Z3530,Z3530⟩⟩,⟨⟨Z547,Z4688,Z547,Z547⟩,⟨Z1405,(R (R Z5342 u90 90) u96 96),Z1405,Z1405⟩,⟨(R u121 Z2542 121),(R Z6394 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3733,(R Z7421 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4841 u36 36) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1744,Z5496,Z1744,Z1744⟩,⟨(R u126 Z2818 126),Z6796,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4012 u76 76),(R Z7801 u116 116),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4074 u36 36),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z805 u76 76) u96 96),(R Z4889 u76 76),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R Z1788 u36 36),(R Z5526 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2940 57),(R Z6837 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4291 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z992,Z5054,Z992,Z992⟩,⟨(R u71 Z2016 71),(R Z5661 u36 36),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3386,Z7038,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z389 1),(R Z4491 u36 36),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),Z5220,(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨Z2276,Z5826,Z2276,Z2276⟩,⟨Z3594,(R (R Z7170 u111 111) u116 116),Z3594,Z3594⟩⟩,⟨⟨Z569,(R Z4740 u76 76),Z569,Z569⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5377 u90 90),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2611,Z6719,Z2611,Z2611⟩,⟨Z3793,(R Z7526 u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4136 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z873,Z4935,Z873,Z873⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5590 u36 36) u96 96),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u57 Z3020 57),Z6888,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z288,(R Z4371 u96 96),Z288,Z288⟩,⟨Z1079,(R (R Z5086 u84 84) u90 90),Z1079,Z1079⟩,⟨(R u121 Z2119 121),(R Z5683 u36 36),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3441,(R Z7063 u104 104),Z3441,Z3441⟩⟩,⟨⟨Z456,Z4548,Z456,Z456⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5255 u36 36),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6046,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3649,Z7251,Z3649,Z3649⟩⟩,⟨⟨Z647,(R Z4779 u76 76),Z647,Z647⟩,⟨(R u127 (R u95 Z1595 95) 127),(R Z5412 u90 90),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨Z2677,(R Z6745 u111 111),Z2677,Z2677⟩,⟨Z3841,(R Z7595 u116 116),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4179 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z926,Z4977,Z926,Z926⟩,⟨Z1919,(R Z5611 u96 96),Z1919,Z1919⟩,⟨(R u126 Z3206 126),(R Z6915 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4428 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1112,(R (R Z5125 u84 84) u96 96),Z1112,Z1112⟩,⟨Z2177,Z5720,Z2177,Z2177⟩,⟨Z3498,Z7096,Z3498,Z3498⟩⟩,⟨⟨Z515,Z4631,Z515,Z515⟩,⟨(R Z1391 u123 123),Z5308,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),Z6294,(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128)⟩,⟨Z3696,Z7297,Z3696,Z3696⟩⟩,⟨⟨Z682,(R (R (R Z4826 u36 36) u76 76) u96 96),Z682,Z682⟩,⟨(R u65 Z1701 65),(R Z5448 u36 36),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u119 Z2761 119),Z6773,(R u119 Z2761 119),(R u119 Z2761 119)⟩,⟨(R (R Z3980 u76 76) u84 84),(R (R Z7730 u111 111) u116 116),(R (R Z3980 u76 76) u84 84),(R (R Z3980 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4242,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z975,(R Z5000 u36 36),Z975,Z975⟩,⟨Z1960,(R Z5638 u96 96),Z1960,Z1960⟩,⟨Z3339,Z6953,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z337 7),(R Z4456 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,(R Z5178 u84 84),Z1182,Z1182⟩,⟨(R (R Z2238 u111 111) u123 123),Z5777,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨Z3545,Z7133,Z3545,Z3545⟩⟩,⟨⟨Z551,Z4703,Z551,Z551⟩,⟨Z1409,(R (R Z5347 u90 90) u96 96),Z1409,Z1409⟩,⟨(R u121 Z2550 121),Z6538,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3739,Z7449,Z3739,Z3739⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4846 u36 36) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1751,Z5504,Z1751,Z1751⟩,⟨(R u119 Z2854 119),Z6807,(R u119 Z2854 119),(R u119 Z2854 119)⟩,⟨(R Z4032 u76 76),(R (R Z7825 u104 104) u116 116),(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4084,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R Z4896 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1796,(R Z5530 u36 36),Z1796,Z1796⟩,⟨(R u57 Z2947 57),(R Z6846 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4299 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1044,(R Z5062 u84 84),Z1044,Z1044⟩,⟨(R Z2053 u36 36),(R Z5667 u36 36),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3413,Z7045,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z418 65),(R Z4499 u36 36),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1244 57),(R (R Z5235 u36 36) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u112 Z2285 112),Z5835,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3615,Z7198,Z3615,Z3615⟩⟩,⟨⟨Z602,(R Z4748 u76 76),Z602,Z602⟩,⟨(R u95 Z1476 95),(R Z5386 u90 90),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R Z2634 u55 55),Z6724,(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3803,Z7567,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4142 u36 36) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z882,(R Z4946 u90 90),Z882,Z882⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5595 u36 36) u96 96),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u57 Z3033 57),Z6893,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z293,Z4391,Z293,Z293⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5102 u84 84) u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2126 121),(R Z5694 u36 36),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3449,Z7070,Z3449,Z3449⟩⟩,⟨⟨Z473,Z4572,Z473,Z473⟩,⟨(R Z1364 u31 31),Z5266,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6070,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3665,(R Z7255 u116 116),Z3665,Z3665⟩⟩,⟨⟨Z653,(R (R Z4785 u76 76) u90 90),Z653,Z653⟩,⟨(R u64 Z1626 64),(R (R Z5431 u36 36) u96 96),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R Z2689 u36 36),Z6752,(R Z2689 u36 36),(R Z2689 u36 36)⟩,⟨Z3861,Z7636,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4184 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z942,(R Z4982 u96 96),Z942,Z942⟩,⟨Z1923,(R Z5615 u96 96),Z1923,Z1923⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z6925,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4434 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1118,(R (R Z5132 u36 36) u84 84),Z1118,Z1118⟩,⟨Z2186,Z5740,Z2186,Z2186⟩,⟨Z3505,(R Z7105 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z532,Z4644,Z532,Z532⟩,⟨Z1397,(R Z5324 u90 90),Z1397,Z1397⟩,⟨(R (R u112 (R Z2506 u104 104) 112) u128 128),Z6350,(R (R u112 (R Z2506 u104 104) 112) u128 128),(R (R u112 (R Z2506 u104 104) 112) u128 128)⟩,⟨Z3712,Z7322,Z3712,Z3712⟩⟩,⟨⟨Z693,(R (R Z4832 u76 76) u96 96),Z693,Z693⟩,⟨Z1712,Z5460,Z1712,Z1712⟩,⟨(R u126 Z2803 126),Z6783,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨(R Z3995 u76 76),Z7748,(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩⟩,⟨⟨⟨Z162,Z4247,Z162,Z162⟩,⟨Z979,Z5016,Z979,Z979⟩,⟨(R Z1972 u104 104),(R Z5643 u96 96),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3355,Z6976,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z341 7),(R Z4462 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1191,(R Z5185 u84 84),Z1191,Z1191⟩,⟨Z2242,Z5786,Z2242,Z2242⟩,⟨Z3563,Z7146,Z3563,Z3563⟩⟩,⟨⟨Z555,Z4712,Z555,Z555⟩,⟨Z1413,(R (R Z5352 u36 36) u90 90),Z1413,Z1413⟩,⟨Z2563,Z6554,Z2563,Z2563⟩,⟨Z3753,(R (R Z7486 u111 111) u116 116),Z3753,Z3753⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z4857 u76 76),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1755,(R Z5511 u96 96),Z1755,Z1755⟩,⟨(R u119 Z2863 119),(R Z6815 u111 111),(R u119 Z2863 119),(R u119 Z2863 119)⟩,(R Z4043 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4058 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z770,(R Z4866 u76 76),Z770,Z770⟩,⟨Z1760,(R Z5517 u96 96),Z1760,Z1760⟩,⟨(R u64 Z2895 64),Z6823,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4266 u36 36) u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z984,Z5027,Z984,Z984⟩,⟨Z1977,(R Z5650 u96 96),Z1977,Z1977⟩,⟨Z3375,Z6994,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z362 71),(R Z4474 u36 36),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1205,(R Z5203 u90 90),Z1205,Z1205⟩,⟨(R (R Z2264 u36 36) u48 48),Z5804,(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,⟨Z3570,(R Z7153 u104 104),Z3570,Z3570⟩⟩,⟨⟨Z560,Z4723,Z560,Z560⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5359 u36 36) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6666 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3775,Z7502,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4111,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R Z4918 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1815,Z5575,Z1815,Z1815⟩,⟨(R u121 Z2961 121),(R Z6869 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z267,(R Z4318 u96 96),Z267,Z267⟩,⟨(R Z1070 u87 87),(R (R Z5074 u84 84) u90 90),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u57 Z2089 57),(R Z5674 u36 36),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3425,Z7053,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z428 65),(R Z4508 u36 36),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),(R Z5241 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5864,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3635,Z7223,Z3635,Z3635⟩⟩,⟨⟨Z625,(R (R (R Z4756 u36 36) u76 76) u84 84),Z625,Z625⟩,⟨(R Z1498 u125 125),(R Z5403 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2663 u116 116) u123 123),Z6735,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,⟨Z3823,(R Z7586 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4152 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z4955,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1894,(R Z5602 u96 96),Z1894,Z1894⟩,⟨(R Z3095 u58 58),(R Z6898 u111 111),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z298,Z4414,Z298,Z298⟩,⟨Z1103,(R (R Z5117 u84 84) u96 96),Z1103,Z1103⟩,⟨Z2151,(R Z5700 u36 36),Z2151,Z2151⟩,⟨Z3458,(R Z7077 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4584,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u95 Z1372 95),Z5282,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u126 Z2394 126),Z6130,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3677,(R Z7281 u116 116),Z3677,Z3677⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4794 u76 76) u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R Z5437 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z6759 u104 104),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,⟨Z3875,(R Z7650 u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4207 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z967 u84 84),(R Z4989 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1937,(R Z5622 u96 96),Z1937,Z1937⟩,⟨Z3318,Z6935,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z327 71),(R Z4447 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1125,(R Z5146 u84 84),Z1125,Z1125⟩,⟨Z2196,Z5748,Z2196,Z2196⟩,⟨Z3521,Z7118,Z3521,Z3521⟩⟩,⟨⟨(R Z543 u76 76),Z4683,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1402,(R Z5338 u90 90),Z1402,Z1402⟩,⟨(R u121 Z2535 121),Z6378,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3727,Z7398,Z3727,Z3727⟩⟩,⟨⟨Z703,(R (R Z4838 u36 36) u76 76),Z703,Z703⟩,⟨Z1740,Z5485,Z1740,Z1740⟩,⟨(R u126 Z2813 126),Z6793,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4008 u76 76),(R (R Z7761 u104 104) u116 116),(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4067,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z783 u48 48),(R Z4873 u76 76),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1764,(R Z5522 u36 36),Z1764,Z1764⟩,⟨(R u119 Z2908 119),Z6833,(R u119 Z2908 119),(R u119 Z2908 119)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4275 u90 90),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z988,Z5047,Z988,Z988⟩,⟨(R u7 Z1990 7),(R Z5658 u36 36),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3382,(R Z7020 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z368 71),(R Z4480 u36 36),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),(R Z5209 u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨Z2270,Z5809,Z2270,Z2270⟩,⟨Z3589,(R Z7161 u116 116),Z3589,Z3589⟩⟩,⟨⟨Z564,(R (R Z4735 u76 76) u90 90),Z564,Z564⟩,⟨Z1464,(R Z5369 u90 90),Z1464,Z1464⟩,⟨(R Z2607 u116 116),Z6715,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3782,Z7516,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4124 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),Z4926,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1848,(R (R Z5587 u36 36) u96 96),Z1848,Z1848⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6885,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z271,Z4362,Z271,Z271⟩,⟨(R Z1075 u87 87),(R (R Z5082 u84 84) u90 90),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u121 Z2112 121),(R Z5678 u36 36),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3433,Z7058,Z3433,Z3433⟩⟩,⟨⟨Z440,Z4539,Z440,Z440⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5245 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2344 u111 111) u125 125),Z6002,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3644,Z7238,Z3644,Z3644⟩⟩,⟨⟨Z641,(R (R Z4768 u76 76) u90 90),Z641,Z641⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5408 u90 90),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2671,Z6742,Z2671,Z2671⟩,⟨Z3837,(R Z7592 u104 104),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4171 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4966 u96 96),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1902,(R Z5606 u96 96),Z1902,Z1902⟩,⟨(R (R Z3123 u116 116) u128 128),Z6909,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4423 u36 36) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1108,(R (R Z5122 u84 84) u96 96),Z1108,Z1108⟩,⟨(R (R Z2162 u46 46) u58 58),Z5711,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3472,Z7083,Z3472,Z3472⟩⟩,⟨⟨Z499,Z4611,Z499,Z499⟩,⟨(R u95 Z1379 95),Z5298,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R (R Z2426 u48 48) u63 63),Z6238,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3691,Z7294,Z3691,Z3691⟩⟩,⟨⟨Z679,(R Z4811 u76 76),Z679,Z679⟩,⟨(R u65 Z1695 65),(R Z5441 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u119 Z2748 119),Z6766,(R u119 Z2748 119),(R u119 Z2748 119)⟩,⟨(R Z3974 u76 76),Z7691,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4232,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z972,(R Z4996 u36 36),Z972,Z972⟩,⟨Z1956,(R Z5628 u96 96),Z1956,Z1956⟩,⟨Z3323,(R Z6944 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z334,(R Z4452 u96 96),Z334,Z334⟩,⟨(R u7 Z1132 7),(R Z5163 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2224,Z5765,Z2224,Z2224⟩,⟨Z3531,Z7130,Z3531,Z3531⟩⟩,⟨⟨Z548,Z4695,Z548,Z548⟩,⟨Z1406,(R (R Z5343 u90 90) u96 96),Z1406,Z1406⟩,⟨(R u121 Z2544 121),Z6410,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3735,Z7428,Z3735,Z3735⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4843 u36 36) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1746,Z5497,Z1746,Z1746⟩,⟨Z2821,Z6799,Z2821,Z2821⟩,⟨(R Z4020 u76 76),(R Z7806 u116 116),(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4076 u36 36),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z811,(R Z4891 u76 76),Z811,Z811⟩,⟨(R Z1790 u36 36),(R Z5527 u36 36),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u57 Z2941 57),Z6841,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4292 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,(R (R Z5057 u84 84) u90 90),Z1023,Z1023⟩,⟨(R u119 (R u71 Z2019 71) 119),(R Z5663 u36 36),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨Z3388,Z7040,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z392 1),(R Z4492 u36 36),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,(R Z5223 u36 36),Z1235,Z1235⟩,⟨(R u112 Z2279 112),Z5830,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3595,Z7188,Z3595,Z3595⟩⟩,⟨⟨Z570,(R Z4741 u76 76),Z570,Z570⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5379 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2612 u116 116),Z6720,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3799,(R Z7529 u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4138 u84 84) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,(R (R Z4939 u90 90) u96 96),Z875,Z875⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5592 u36 36) u96 96),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u57 Z3021 57),Z6889,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z289,(R Z4372 u96 96),Z289,Z289⟩,⟨Z1082,(R (R Z5089 u84 84) u96 96),Z1082,Z1082⟩,⟨(R u121 Z2121 121),(R Z5684 u36 36),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3443,Z7064,Z3443,Z3443⟩⟩,⟨⟨Z459,Z4555,Z459,Z459⟩,⟨Z1341,(R Z5256 u36 36),Z1341,Z1341⟩,⟨(R u126 Z2380 126),Z6050,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3651,(R Z7252 u104 104),Z3651,Z3651⟩⟩,⟨⟨Z649,(R Z4781 u76 76),Z649,Z649⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z5413 u90 90),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨Z2679,(R Z6746 u116 116),Z2679,Z2679⟩,⟨Z3854,(R Z7616 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4180 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z935,(R (R Z4979 u36 36) u96 96),Z935,Z935⟩,⟨Z1920,(R Z5612 u96 96),Z1920,Z1920⟩,⟨(R u126 Z3207 126),Z6919,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4430 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1113,(R (R Z5127 u36 36) u84 84),Z1113,Z1113⟩,⟨Z2180,Z5723,Z2180,Z2180⟩,⟨Z3500,Z7097,Z3500,Z3500⟩⟩,⟨⟨Z518,Z4639,Z518,Z518⟩,⟨Z1394,Z5310,Z1394,Z1394⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),Z6310,(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,⟨Z3707,Z7300,Z3707,Z3707⟩⟩,⟨⟨Z683,(R (R Z4827 u76 76) u96 96),Z683,Z683⟩,⟨(R u65 Z1703 65),(R Z5451 u36 36),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2764,Z6779,Z2764,Z2764⟩,⟨(R Z3983 u76 76),Z7742,(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4243,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,Z5008,Z976,Z976⟩,⟨Z1968,(R Z5639 u96 96),Z1968,Z1968⟩,⟨Z3351,(R Z6957 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z338 7),(R Z4458 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1183,(R Z5180 u84 84),Z1183,Z1183⟩,⟨(R Z2239 u123 123),Z5781,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3547,(R Z7134 u111 111),Z3547,Z3547⟩⟩,⟨⟨Z552,Z4704,Z552,Z552⟩,⟨Z1410,(R (R Z5348 u90 90) u96 96),Z1410,Z1410⟩,⟨(R u121 Z2551 121),Z6542,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3741,(R Z7451 u116 116),Z3741,Z3741⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4847 u36 36) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1752,Z5506,Z1752,Z1752⟩,⟨(R u127 (R u119 Z2856 119) 127),Z6808,(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩,⟨(R Z4036 u76 76),(R (R Z7840 u111 111) u116 116),(R Z4036 u76 76),(R Z4036 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4091,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z840 65),(R Z4899 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1797,Z5540,Z1797,Z1797⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6857,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4303 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1046,(R Z5067 u84 84),Z1046,Z1046⟩,⟨(R Z2054 u48 48),(R Z5668 u36 36),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z3415,Z7046,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z421 65),(R Z4502 u36 36),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),(R Z5236 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2292 u76 76),Z5854,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3619,(R Z7200 u116 116),Z3619,Z3619⟩⟩,⟨⟨Z609,(R Z4749 u76 76),Z609,Z609⟩,⟨(R u95 Z1484 95),(R Z5387 u90 90),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u119 Z2651 119),Z6725,(R u119 Z2651 119),(R u119 Z2651 119)⟩,⟨Z3805,Z7568,Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4144 u36 36) u84 84),Z35,Z35⟩,⟨Z887,(R Z4947 u90 90),Z887,Z887⟩,⟨Z1871,(R (R Z5596 u36 36) u96 96),Z1871,Z1871⟩,⟨(R u57 Z3034 57),Z6894,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z294,Z4400,Z294,Z294⟩,⟨(R Z1099 u54 54),(R (R Z5103 u36 36) u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u121 Z2128 121),(R Z5695 u36 36),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3451,Z7071,Z3451,Z3451⟩⟩,⟨⟨Z484,Z4575,Z484,Z484⟩,⟨Z1365,Z5273,Z1365,Z1365⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z6082 u104 104),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3670,Z7266,Z3670,Z3670⟩⟩,⟨⟨Z654,(R (R (R Z4786 u76 76) u90 90) u96 96),Z654,Z654⟩,⟨(R (R Z1627 u30 30) u31 31),(R Z5432 u96 96),(R (R Z1627 u30 30) u31 31),(R (R Z1627 u30 30) u31 31)⟩,⟨(R Z2690 u36 36),Z6753,(R Z2690 u36 36),(R Z2690 u36 36)⟩,⟨Z3862,(R Z7640 u111 111),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4191 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z943,(R Z4985 u96 96),Z943,Z943⟩,⟨Z1924,(R Z5617 u96 96),Z1924,Z1924⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6926,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4435 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1119,(R (R Z5133 u36 36) u84 84),Z1119,Z1119⟩,⟨Z2187,Z5741,Z2187,Z2187⟩,⟨Z3506,Z7107,Z3506,Z3506⟩⟩,⟨⟨Z535,Z4675,Z535,Z535⟩,⟨Z1398,(R Z5325 u90 90),Z1398,Z1398⟩,⟨Z2507,Z6354,Z2507,Z2507⟩,⟨Z3713,Z7337,Z3713,Z3713⟩⟩,⟨⟨Z699,(R (R Z4833 u76 76) u96 96),Z699,Z699⟩,⟨Z1729,Z5462,Z1729,Z1729⟩,⟨(R u126 Z2806 126),Z6786,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨(R (R Z3999 u76 76) u96 96),(R Z7752 u116 116),(R (R Z3999 u76 76) u96 96),(R (R Z3999 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4248,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z980,Z5017,Z980,Z980⟩,⟨(R Z1973 u104 104),(R Z5644 u96 96),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3357,(R Z6980 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z342 7),(R Z4463 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1193,(R Z5188 u84 84),Z1193,Z1193⟩,⟨Z2245,Z5791,Z2245,Z2245⟩,⟨Z3564,(R Z7147 u104 104),Z3564,Z3564⟩⟩,⟨⟨Z556,Z4714,Z556,Z556⟩,⟨Z1414,(R (R Z5353 u36 36) u90 90),Z1414,Z1414⟩,⟨Z2576,(R Z6558 u111 111),Z2576,Z2576⟩,⟨Z3754,Z7490,Z3754,Z3754⟩⟩,⟨⟨(R u71 Z742 71),(R Z4859 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1756,(R Z5512 u96 96),Z1756,Z1756⟩,⟨(R u127 (R u119 Z2865 119) 127),(R Z6816 u116 116),(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩,(R Z4044 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4059 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z779,(R Z4868 u76 76),Z779,Z779⟩,⟨Z1761,(R Z5518 u96 96),Z1761,Z1761⟩,⟨(R u64 Z2896 64),(R Z6826 u111 111),(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4267 u36 36) u90 90),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z985,Z5034,Z985,Z985⟩,⟨(R u7 Z1981 7),(R Z5653 u36 36),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3376,Z6995,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z363 71),(R Z4475 u36 36),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1207,(R Z5204 u90 90),Z1207,Z1207⟩,⟨(R (R Z2267 u36 36) u48 48),Z5805,(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,⟨Z3572,(R Z7155 u111 111),Z3572,Z3572⟩⟩,⟨⟨Z561,Z4724,Z561,Z561⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5360 u36 36) u90 90),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z6702 u111 111) u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3776,Z7506,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4115,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z851 65),(R Z4919 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1816,Z5579,Z1816,Z1816⟩,⟨(R u121 Z2962 121),(R Z6871 u111 111),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z268,Z4339,Z268,Z268⟩,⟨(R Z1072 u87 87),(R (R (R Z5075 u84 84) u90 90) u96 96),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u57 Z2095 57),(R Z5675 u36 36),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3427,Z7054,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z430 65),Z4531,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),(R Z5242 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5866,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3637,(R Z7225 u116 116),Z3637,Z3637⟩⟩,⟨⟨Z631,(R (R Z4762 u76 76) u84 84),Z631,Z631⟩,⟨(R u126 Z1535 126),(R Z5404 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2667,Z6737,Z2667,Z2667⟩,⟨Z3830,Z7589,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4167 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z913 u84 84),Z4956,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1895,(R Z5603 u96 96),Z1895,Z1895⟩,⟨(R (R (R Z3118 u116 116) u123 123) u128 128),(R Z6899 u116 116),(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z302 7),Z4415,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1104,(R (R Z5118 u84 84) u96 96),Z1104,Z1104⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5702 u36 36),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3469,Z7078,Z3469,Z3469⟩⟩,⟨⟨(R Z491 u90 90),Z4603,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u95 Z1373 95),Z5283,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R (R Z2422 u48 48) u63 63),Z6138,(R (R Z2422 u48 48) u63 63),(R (R Z2422 u48 48) u63 63)⟩,⟨Z3679,(R (R Z7285 u104 104) u116 116),Z3679,Z3679⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4796 u76 76) u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R Z5438 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z6760,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,⟨Z3881,(R Z7665 u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z87,Z4211,Z87,Z87⟩,⟨(R (R Z968 u84 84) u87 87),(R Z4991 u36 36),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5623 u96 96),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3319,Z6936,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z329 71),(R Z4448 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1126,(R Z5154 u84 84),Z1126,Z1126⟩,⟨Z2207,Z5750,Z2207,Z2207⟩,⟨Z3524,Z7121,Z3524,Z3524⟩⟩,⟨⟨(R Z544 u76 76),Z4686,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1403,(R (R (R Z5340 u36 36) u90 90) u96 96),Z1403,Z1403⟩,⟨(R u121 Z2538 121),(R Z6382 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3729,Z7412,Z3729,Z3729⟩⟩,⟨⟨Z704,(R (R Z4839 u36 36) u76 76),Z704,Z704⟩,⟨Z1741,Z5486,Z1741,Z1741⟩,⟨(R u126 Z2815 126),Z6794,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4010 u76 76),(R Z7764 u116 116),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4071 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u112 Z788 112),(R Z4874 u76 76),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1765,(R Z5523 u36 36),Z1765,Z1765⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6835,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4276 u90 90),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z989,Z5049,Z989,Z989⟩,⟨(R u7 Z1992 7),(R Z5659 u36 36),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3384,(R Z7025 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R Z386 u104 104),(R Z4482 u36 36),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5213,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u112 Z2273 112),Z5812,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3591,(R (R Z7164 u104 104) u111 111),Z3591,Z3591⟩⟩,⟨⟨Z565,(R (R Z4738 u76 76) u96 96),Z565,Z565⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5371 u90 90),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R Z2608 u116 116),Z6716,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3783,(R Z7520 u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4127 u84 84) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z859,Z4927,Z859,Z859⟩,⟨Z1853,(R (R Z5588 u36 36) u96 96),Z1853,Z1853⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6886,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z285,Z4364,Z285,Z285⟩,⟨Z1076,(R (R Z5083 u84 84) u90 90),Z1076,Z1076⟩,⟨(R u121 Z2115 121),(R Z5681 u36 36),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3437,Z7061,Z3437,Z3437⟩⟩,⟨⟨Z452,Z4543,Z452,Z452⟩,⟨(R Z1312 u58 58),(R Z5247 u36 36),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R Z2345 u111 111) u125 125),Z6030,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3645,Z7244,Z3645,Z3645⟩⟩,⟨⟨Z644,(R (R Z4771 u76 76) u96 96),Z644,Z644⟩,⟨(R u95 Z1591 95),(R Z5409 u90 90),(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨Z2673,(R Z6743 u104 104),Z2673,Z2673⟩,⟨Z3839,Z7593,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4172 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z921,Z4969,Z921,Z921⟩,⟨Z1905,(R Z5608 u96 96),Z1905,Z1905⟩,⟨(R u126 Z3204 126),Z6911,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4424 u36 36) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1109,(R (R Z5123 u84 84) u96 96),Z1109,Z1109⟩,⟨Z2164,Z5713,Z2164,Z2164⟩,⟨Z3475,Z7084,Z3475,Z3475⟩⟩,⟨⟨Z503,Z4614,Z503,Z503⟩,⟨Z1381,Z5301,Z1381,Z1381⟩,⟨(R Z2427 u63 63),Z6254,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3692,Z7295,Z3692,Z3692⟩⟩,⟨⟨Z680,(R (R Z4813 u76 76) u96 96),Z680,Z680⟩,⟨(R u65 Z1698 65),(R Z5444 u36 36),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u119 Z2757 119),Z6767,(R u119 Z2757 119),(R u119 Z2757 119)⟩,⟨(R Z3975 u76 76),(R Z7695 u116 116),(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4235,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,(R Z4997 u36 36),Z973,Z973⟩,⟨Z1957,(R Z5629 u96 96),Z1957,Z1957⟩,⟨Z3326,Z6947,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z335 7),(R Z4454 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),(R Z5169 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2230,Z5766,Z2230,Z2230⟩,⟨Z3533,Z7131,Z3533,Z3533⟩⟩,⟨⟨Z549,Z4699,Z549,Z549⟩,⟨Z1407,(R (R Z5344 u90 90) u96 96),Z1407,Z1407⟩,⟨(R u121 Z2547 121),Z6454,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3737,(R Z7442 u116 116),Z3737,Z3737⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4844 u36 36) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1749,Z5500,Z1749,Z1749⟩,⟨(R u119 Z2852 119),(R Z6804 u116 116),(R u119 Z2852 119),(R u119 Z2852 119)⟩,⟨(R Z4027 u76 76),(R (R Z7815 u111 111) u116 116),(R Z4027 u76 76),(R Z4027 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4082,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),(R Z4892 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,(R Z5528 u36 36),Z1791,Z1791⟩,⟨(R u57 Z2945 57),(R Z6843 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4295 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1032,(R (R Z5060 u84 84) u96 96),Z1032,Z1032⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z5664 u36 36),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨Z3390,Z7042,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z398 1),(R Z4496 u36 36),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),Z5230,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 Z2280 112),Z5832,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3596,Z7192,Z3596,Z3596⟩⟩,⟨⟨Z572,(R Z4745 u76 76),Z572,Z572⟩,⟨(R u95 Z1474 95),(R Z5380 u90 90),(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨Z2613,Z6721,Z2613,Z2613⟩,⟨Z3800,(R Z7550 u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4139 u84 84) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z877,(R (R Z4940 u36 36) u90 90),Z877,Z877⟩,⟨(R Z1868 u116 116),(R (R Z5593 u36 36) u96 96),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z3022 57),Z6890,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z290,(R Z4376 u36 36),Z290,Z290⟩,⟨Z1088,(R Z5099 u84 84),Z1088,Z1088⟩,⟨(R u121 Z2123 121),(R Z5685 u36 36),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3445,Z7068,Z3445,Z3445⟩⟩,⟨⟨Z461,Z4559,Z461,Z461⟩,⟨Z1349,Z5263,Z1349,Z1349⟩,⟨(R u126 Z2382 126),Z6054,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3661,Z7253,Z3661,Z3661⟩⟩,⟨⟨Z651,(R Z4782 u76 76),Z651,Z651⟩,⟨(R (R u95 (R Z1600 u87 87) 95) u96 96),(R Z5415 u90 90),(R (R u95 (R Z1600 u87 87) 95) u96 96),(R (R u95 (R Z1600 u87 87) 95) u96 96)⟩,⟨Z2681,Z6749,Z2681,Z2681⟩,⟨Z3858,(R (R Z7630 u111 111) u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4182 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z938,(R Z4980 u96 96),Z938,Z938⟩,⟨Z1921,(R Z5613 u96 96),Z1921,Z1921⟩,⟨(R u126 Z3208 126),Z6920,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4431 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1114,(R (R Z5128 u36 36) u84 84),Z1114,Z1114⟩,⟨Z2183,Z5730,Z2183,Z2183⟩,⟨Z3501,Z7100,Z3501,Z3501⟩⟩,⟨⟨Z519,Z4642,Z519,Z519⟩,⟨Z1395,(R (R Z5314 u90 90) u96 96),Z1395,Z1395⟩,⟨(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),Z6318,(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128)⟩,⟨Z3708,Z7301,Z3708,Z3708⟩⟩,⟨⟨Z689,(R (R Z4828 u76 76) u96 96),Z689,Z689⟩,⟨(R u65 Z1704 65),(R Z5452 u36 36),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2770 u125 125),Z6780,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨(R (R Z3986 u76 76) u90 90),(R Z7743 u104 104),(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4244,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z977,Z5010,Z977,Z977⟩,⟨Z1969,(R Z5640 u96 96),Z1969,Z1969⟩,⟨Z3352,Z6961,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z339 7),(R Z4459 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1184,(R Z5181 u84 84),Z1184,Z1184⟩,⟨(R (R Z2240 u111 111) u123 123),Z5783,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨Z3550,(R Z7135 u116 116),Z3550,Z3550⟩⟩,⟨⟨Z553,Z4710,Z553,Z553⟩,⟨Z1411,(R (R Z5349 u90 90) u96 96),Z1411,Z1411⟩,⟨Z2556,Z6546,Z2556,Z2556⟩,⟨Z3750,(R Z7472 u116 116),Z3750,Z3750⟩⟩,⟨⟨(R u71 Z733 71),(R Z4850 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1753,(R (R Z5509 u36 36) u96 96),Z1753,Z1753⟩,⟨(R u127 (R u119 Z2859 119) 127),Z6811,(R u127 (R u119 Z2859 119) 127),(R u127 (R u119 Z2859 119) 127)⟩,⟨(R Z4039 u76 76),(R (R (R Z7846 u104 104) u111 111) u116 116),(R Z4039 u76 76),(R Z4039 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4100,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),(R Z4901 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1799,Z5548,Z1799,Z1799⟩,⟨(R u121 Z2951 121),(R Z6858 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4306 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1056,(R Z5070 u84 84),Z1056,Z1056⟩,⟨(R (R Z2055 u36 36) u48 48),(R Z5669 u36 36),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨Z3420,(R Z7048 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z422 65),(R Z4503 u36 36),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1274 121),(R Z5237 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2295,Z5855,Z2295,Z2295⟩,⟨Z3620,Z7205,Z3620,Z3620⟩⟩,⟨⟨Z618,(R (R (R Z4752 u76 76) u84 84) u90 90),Z618,Z618⟩,⟨(R u95 Z1485 95),(R Z5388 u90 90),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u119 Z2652 119),(R Z6726 u104 104),(R u119 Z2652 119),(R u119 Z2652 119)⟩,⟨Z3806,Z7578,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4147 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z897,(R Z4949 u90 90),Z897,Z897⟩,⟨Z1873,(R Z5598 u96 96),Z1873,Z1873⟩,⟨Z3071,Z6895,Z3071,Z3071⟩⟩,⟨⟨Z295,Z4403,Z295,Z295⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5112 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2131,(R Z5696 u36 36),Z2131,Z2131⟩,⟨Z3454,Z7072,Z3454,Z3454⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4579,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u95 Z1368 95),Z5274,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z6090 u111 111),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3671,(R Z7267 u104 104),Z3671,Z3671⟩⟩,⟨⟨Z657,(R (R (R Z4787 u36 36) u76 76) u90 90),Z657,Z657⟩,⟨Z1659,(R Z5433 u96 96),Z1659,Z1659⟩,⟨(R Z2692 u36 36),Z6754,(R Z2692 u36 36),(R Z2692 u36 36)⟩,⟨Z3864,(R Z7641 u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4202 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z958,(R Z4986 u96 96),Z958,Z958⟩,⟨Z1925,(R Z5619 u96 96),Z1925,Z1925⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z6929 u111 111),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4436 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1121,(R (R Z5134 u36 36) u84 84),Z1121,Z1121⟩,⟨Z2188,Z5743,Z2188,Z2188⟩,⟨Z3512,Z7108,Z3512,Z3512⟩⟩,⟨⟨Z538,Z4676,Z538,Z538⟩,⟨Z1399,(R (R Z5327 u90 90) u96 96),Z1399,Z1399⟩,⟨(R u57 Z2509 57),Z6362,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3715,Z7356,Z3715,Z3715⟩⟩,⟨⟨Z700,(R (R Z4834 u76 76) u96 96),Z700,Z700⟩,⟨(R Z1734 u36 36),Z5469,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u126 Z2807 126),Z6787,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨(R (R Z4000 u76 76) u96 96),(R Z7754 u104 104),(R (R Z4000 u76 76) u96 96),(R (R Z4000 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4262 u90 90) u96 96),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z981,Z5018,Z981,Z981⟩,⟨(R Z1974 u104 104),(R Z5645 u96 96),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3359,Z6982,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z343 7),(R Z4464 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1195,(R Z5190 u84 84),Z1195,Z1195⟩,⟨Z2246,Z5793,Z2246,Z2246⟩,⟨Z3566,(R Z7149 u111 111),Z3566,Z3566⟩⟩,⟨⟨Z557,Z4715,Z557,Z557⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R Z5354 u36 36) u90 90),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6562 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3756,Z7491,Z3756,Z3756⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z4862 u76 76),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1757,(R Z5513 u96 96),Z1757,Z1757⟩,⟨(R u127 (R u119 Z2868 119) 127),Z6818,(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩,(R Z4051 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4060 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z780 u48 48),(R Z4870 u76 76),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1762,(R Z5519 u96 96),Z1762,Z1762⟩,⟨Z2897,Z6829,Z2897,Z2897⟩⟩,⟨⟨(R Z190 u84 84),(R Z4271 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z986,Z5043,Z986,Z986⟩,⟨(R u7 Z1984 7),(R Z5654 u36 36),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3378,(R Z6996 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z365 71),(R Z4476 u36 36),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1224,(R Z5205 u90 90),Z1224,Z1224⟩,⟨(R (R Z2268 u36 36) u48 48),Z5807,(R (R Z2268 u36 36) u48 48),(R (R Z2268 u36 36) u48 48)⟩,⟨Z3574,(R Z7156 u116 116),Z3574,Z3574⟩⟩,⟨⟨Z562,(R (R Z4733 u76 76) u84 84),Z562,Z562⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R Z5361 u36 36) u90 90),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨Z2596,Z6713,Z2596,Z2596⟩,⟨Z3778,(R Z7510 u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4116,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z853 65),(R Z4921 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1817,Z5582,Z1817,Z1817⟩,⟨(R u121 Z2963 121),(R (R Z6881 u111 111) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z269,Z4352,Z269,Z269⟩,⟨(R Z1073 u87 87),(R (R (R Z5076 u36 36) u84 84) u90 90),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R u57 Z2100 57),(R Z5676 u36 36),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3428,Z7055,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z431 65),Z4532,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1282 u90 90),(R Z5243 u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2339,Z5869,Z2339,Z2339⟩,⟨Z3641,Z7227,Z3641,Z3641⟩⟩,⟨⟨Z632,(R (R Z4765 u76 76) u84 84),Z632,Z632⟩,⟨(R u126 Z1536 126),(R Z5405 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2668,Z6738,Z2668,Z2668⟩,⟨Z3833,Z7590,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4168 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4962,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1897,(R Z5604 u96 96),Z1897,Z1897⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),Z6901,(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z303 7),Z4416,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1105,(R (R Z5119 u84 84) u96 96),Z1105,Z1105⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5703 u36 36),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3470,(R Z7080 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4604,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1375,Z5289,Z1375,Z1375⟩,⟨(R Z2423 u48 48),(R Z6150 u104 104),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3689,(R (R Z7290 u111 111) u116 116),Z3689,Z3689⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4797 u76 76) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),(R Z5439 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6762 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3955,(R Z7676 u116 116),Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4215,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z969 u87 87),(R Z4992 u36 36),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5626 u96 96),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3321,Z6939,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z331 71),(R Z4450 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1127,(R Z5155 u84 84),Z1127,Z1127⟩,⟨Z2217,Z5758,Z2217,Z2217⟩,⟨Z3527,(R Z7126 u116 116),Z3527,Z3527⟩⟩,⟨⟨Z545,Z4687,Z545,Z545⟩,⟨Z1404,(R (R Z5341 u90 90) u96 96),Z1404,Z1404⟩,⟨(R u121 Z2541 121),(R Z6390 u111 111),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3732,Z7413,Z3732,Z3732⟩⟩,⟨⟨Z705,(R (R Z4840 u36 36) u76 76),Z705,Z705⟩,⟨Z1743,Z5494,Z1743,Z1743⟩,⟨(R u126 Z2816 126),Z6795,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4011 u76 76),(R (R Z7766 u111 111) u116 116),(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4072 u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u112 Z799 112),(R Z4881 u76 76),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R Z1787 u36 36),(R Z5524 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2939 57),(R Z6836 u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z194,(R Z4283 u90 90),Z194,Z194⟩,⟨Z990,Z5052,Z990,Z990⟩,⟨(R u7 Z1995 7),(R Z5660 u36 36),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3385,(R (R Z7034 u111 111) u116 116),Z3385,Z3385⟩⟩,⟨⟨Z387,(R Z4484 u36 36),Z387,Z387⟩,⟨(R (R Z1232 u87 87) u96 96),Z5216,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u112 Z2274 112),Z5814,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3593,(R (R Z7165 u104 104) u116 116),Z3593,Z3593⟩⟩,⟨⟨Z566,(R (R Z4739 u36 36) u76 76),Z566,Z566⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5376 u90 90),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R Z2610 u116 116),Z6717,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3787,Z7523,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4128 u84 84) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z864,Z4933,Z864,Z864⟩,⟨Z1859,(R (R Z5589 u36 36) u96 96),Z1859,Z1859⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6887,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z287,(R Z4370 u96 96),Z287,Z287⟩,⟨Z1077,(R (R Z5085 u84 84) u90 90),Z1077,Z1077⟩,⟨(R u121 Z2117 121),(R Z5682 u36 36),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3439,Z7062,Z3439,Z3439⟩⟩,⟨⟨Z453,Z4547,Z453,Z453⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5249 u36 36),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2346 u125 125),Z6042,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3647,Z7250,Z3647,Z3647⟩⟩,⟨⟨Z646,(R Z4774 u76 76),Z646,Z646⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z5410 u90 90),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨Z2675,Z6744,Z2675,Z2675⟩,⟨Z3840,(R Z7594 u111 111),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4176 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z924,Z4976,Z924,Z924⟩,⟨Z1914,(R Z5609 u96 96),Z1914,Z1914⟩,⟨(R u126 Z3205 126),(R Z6912 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4427 u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1110,(R (R Z5124 u84 84) u96 96),Z1110,Z1110⟩,⟨Z2171,Z5715,Z2171,Z2171⟩,⟨Z3495,Z7085,Z3495,Z3495⟩⟩,⟨⟨Z514,Z4615,Z514,Z514⟩,⟨(R u95 Z1384 95),Z5305,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u112 Z2493 112),(R Z6286 u116 116),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3694,Z7296,Z3694,Z3694⟩⟩,⟨⟨Z681,(R Z4824 u76 76),Z681,Z681⟩,⟨(R u65 Z1700 65),(R Z5445 u36 36),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u119 Z2758 119),Z6772,(R u119 Z2758 119),(R u119 Z2758 119)⟩,⟨(R Z3976 u76 76),(R Z7716 u116 116),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4239,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z974,(R Z4999 u36 36),Z974,Z974⟩,⟨Z1959,(R Z5630 u96 96),Z1959,Z1959⟩,⟨Z3337,Z6949,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z336 7),(R Z4455 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R Z5170 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2236 u111 111) u123 123),Z5775,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨Z3534,(R Z7132 u104 104),Z3534,Z3534⟩⟩,⟨⟨Z550,Z4702,Z550,Z550⟩,⟨Z1408,(R (R Z5346 u90 90) u96 96),Z1408,Z1408⟩,⟨(R u121 Z2548 121),Z6494,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3738,Z7446,Z3738,Z3738⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4845 u36 36) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1750,Z5501,Z1750,Z1750⟩,⟨(R u127 (R u119 Z2853 119) 127),Z6806,(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩,⟨(R Z4028 u76 76),(R Z7821 u116 116),(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4083,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),(R Z4895 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1794,(R Z5529 u36 36),Z1794,Z1794⟩,⟨(R u57 Z2946 57),Z6844,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4296 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1038,(R (R Z5061 u36 36) u84 84),Z1038,Z1038⟩,⟨(R (R Z2052 u36 36) u48 48),(R Z5666 u36 36),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨Z3412,Z7043,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z415 65),(R Z4498 u36 36),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),Z5233,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2282,Z5833,Z2282,Z2282⟩,⟨Z3613,Z7195,Z3613,Z3613⟩⟩,⟨⟨Z599,(R Z4746 u76 76),Z599,Z599⟩,⟨(R u95 Z1475 95),(R Z5384 u90 90),(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨Z2623,Z6723,Z2623,Z2623⟩,⟨Z3801,(R (R Z7564 u111 111) u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4140 u84 84) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z879,(R Z4942 u90 90),Z879,Z879⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5594 u36 36) u96 96),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u57 Z3032 57),Z6891,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z292,Z4383,Z292,Z292⟩,⟨(R Z1097 u30 30),(R Z5100 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2125 121),(R Z5693 u36 36),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3446,Z7069,Z3446,Z3446⟩⟩,⟨⟨Z462,Z4571,Z462,Z462⟩,⟨(R Z1363 u31 31),Z5265,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u126 Z2384 126),Z6062,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3663,(R Z7254 u111 111),Z3663,Z3663⟩⟩,⟨⟨Z652,(R (R Z4784 u76 76) u90 90),Z652,Z652⟩,⟨Z1623,(R Z5418 u96 96),Z1623,Z1623⟩,⟨Z2684,Z6751,Z2684,Z2684⟩,⟨Z3859,Z7633,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4183 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z940,(R Z4981 u96 96),Z940,Z940⟩,⟨Z1922,(R Z5614 u96 96),Z1922,Z1922⟩,⟨(R u126 Z3209 126),Z6922,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4432 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1115,(R (R Z5130 u36 36) u84 84),Z1115,Z1115⟩,⟨Z2185,Z5738,Z2185,Z2185⟩,⟨Z3503,Z7101,Z3503,Z3503⟩⟩,⟨⟨Z531,Z4643,Z531,Z531⟩,⟨Z1396,(R Z5318 u90 90),Z1396,Z1396⟩,⟨(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128),(R Z6330 u104 104),(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128)⟩,⟨Z3710,Z7308,Z3710,Z3710⟩⟩,⟨⟨Z692,(R (R Z4829 u76 76) u96 96),Z692,Z692⟩,⟨Z1706,Z5458,Z1706,Z1706⟩,⟨(R u126 Z2800 126),Z6782,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨(R (R Z3988 u76 76) u90 90),(R Z7746 u116 116),(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨Z141,Z4246,Z141,Z141⟩,⟨Z978,Z5015,Z978,Z978⟩,⟨(R Z1971 u104 104),(R Z5641 u96 96),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3353,Z6972,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z340 7),(R Z4460 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1187,(R Z5184 u84 84),Z1187,Z1187⟩,⟨(R (R Z2241 u111 111) u123 123),Z5784,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3551,Z7145,Z3551,Z3551⟩⟩,⟨⟨Z554,Z4711,Z554,Z554⟩,⟨Z1412,(R (R Z5350 u90 90) u96 96),Z1412,Z1412⟩,⟨Z2560,(R Z6550 u104 104),Z2560,Z2560⟩,⟨Z3752,(R Z7477 u116 116),Z3752,Z3752⟩⟩,⟨⟨(R u71 Z736 71),(R Z4853 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1754,(R Z5510 u96 96),Z1754,Z1754⟩,⟨(R u127 (R u119 Z2862 119) 127),Z6812,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩,(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4103,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),(R (R Z4908 u84 84) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1813,Z5549,Z1813,Z1813⟩,⟨(R u121 Z2952 121),Z6863,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4307 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1058,(R Z5071 u84 84),Z1058,Z1058⟩,⟨Z2083,(R Z5670 u36 36),Z2083,Z2083⟩,⟨Z3422,Z7049,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z424 65),(R Z4506 u36 36),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),(R Z5238 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,Z5858,Z2310,Z2310⟩,⟨Z3632,(R Z7213 u116 116),Z3632,Z3632⟩⟩,⟨⟨Z620,(R (R Z4753 u76 76) u84 84),Z620,Z620⟩,⟨(R u95 Z1487 95),(R Z5394 u90 90),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2655,Z6731,Z2655,Z2655⟩,⟨Z3808,Z7581,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4148 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z909,(R Z4950 u90 90),Z909,Z909⟩,⟨Z1879,(R Z5599 u96 96),Z1879,Z1879⟩,⟨(R u64 Z3088 64),(R Z6896 u104 104),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z296,Z4411,Z296,Z296⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5113 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2136,(R Z5698 u36 36),Z2136,Z2136⟩,⟨Z3455,Z7075,Z3455,Z3455⟩⟩,⟨⟨(R Z488 u76 76),Z4582,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1369,Z5275,Z1369,Z1369⟩,⟨(R u126 Z2391 126),(R Z6094 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3674,(R Z7270 u116 116),Z3674,Z3674⟩⟩,⟨⟨Z663,(R (R Z4788 u76 76) u90 90),Z663,Z663⟩,⟨(R u1 Z1663 1),(R Z5434 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2719,Z6757,Z2719,Z2719⟩,⟨Z3866,Z7645,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4203 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z4987 u96 96),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1928,(R Z5620 u96 96),Z1928,Z1928⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6932,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4439 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1123,(R (R Z5135 u36 36) u84 84),Z1123,Z1123⟩,⟨Z2189,Z5744,Z2189,Z2189⟩,⟨Z3517,Z7111,Z3517,Z3517⟩⟩,⟨⟨(R Z540 u76 76),Z4679,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1400,(R Z5335 u90 90),Z1400,Z1400⟩,⟨(R u57 Z2512 57),Z6370,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3725,(R Z7360 u116 116),Z3725,Z3725⟩⟩,⟨⟨Z701,(R (R Z4835 u76 76) u96 96),Z701,Z701⟩,⟨(R Z1735 u36 36),Z5470,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u126 Z2809 126),Z6789,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R (R Z4002 u36 36) u76 76),Z7755,(R (R Z4002 u36 36) u76 76),(R (R Z4002 u36 36) u76 76)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4263 u90 90) u96 96),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z982,Z5019,Z982,Z982⟩,⟨Z1975,(R Z5647 u96 96),Z1975,Z1975⟩,⟨Z3372,(R Z6990 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z344 7),(R Z4470 u36 36),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1197,(R (R Z5195 u90 90) u96 96),Z1197,Z1197⟩,⟨Z2252,Z5794,Z2252,Z2252⟩,⟨Z3568,(R Z7150 u116 116),Z3568,Z3568⟩⟩,⟨⟨Z558,Z4716,Z558,Z558⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5355 u36 36) u90 90),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6610 u104 104),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3757,Z7495,Z3757,Z3757⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4863 u76 76),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1758,(R Z5515 u96 96),Z1758,Z1758⟩,⟨(R u119 (R Z2874 u87 87) 119),Z6819,(R u119 (R Z2874 u87 87) 119),(R u119 (R Z2874 u87 87) 119)⟩,(R Z4052 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30791 ok30791)
