import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s28489 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1138746) (lf 90117) (lf 90117)) (node (lf 2617548809) (lf 125358553464916) (lf 2617548809) (lf 2617548809)) (node (lf 1712209) (lf 8486529211176512684116) (lf 1712209) (lf 1712209)) (node (lf 140203907735727) (lf 891813891356016662) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9887797105876965343236) (lf 126452897726528) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959873587) (lf 1080989262411497516) (lf 3959873587) (lf 3959873587)) (node (lf 135804116066455) (lf 101164465094664) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712122584) (lf 7010528451209908797478) (lf 16712122584) (lf 16712122584))) (node (node (lf 10182981044251920580612) (lf 1080992562758418538) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 175926223028272) (lf 1026937269984591930) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690034775) (lf 972867685371379720) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260711) (lf 972881979425620030) (lf 3260711) (lf 3260711))) (node (node (lf 981871590588432522) (lf 9150566928849641881624) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4899528713) (lf 1080980466318344264) (lf 4899528713) (lf 4899528713)) (node (lf 1108016365720617126) (lf 5682263784414951669772) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3318163))) (node (node (node (lf 1597573) (lf 15301640203) (lf 1597573) (lf 1597573)) (node (lf 1053937981793255562) (lf 139653010145376) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 132506252353681) (lf 9372026971011221946454) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856716849) (lf 891813891624452122) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433745) (lf 128652189450312) (lf 1433745) (lf 1433745)) (node (lf 1499191) (lf 100060390490166) (lf 1499191) (lf 1499191)) (node (lf 48934106505241) (lf 936830091722391560) (lf 48934106505241) (lf 48934106505241)) (node (lf 17114775790) (lf 7305766428382346068006) (lf 17114775790) (lf 17114775790))) (node (node (lf 84023517546408279781031942) (lf 131951596797976) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14161633475) (lf 1144040757645852730) (lf 14161633475) (lf 14161633475)) (node (lf 12986944728738600517664) (lf 855777391849848840) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3473723)) (node (node (lf 12819095707) (lf 16643981356) (lf 12819095707) (lf 12819095707)) (node (lf 99740291233317385855918090) (lf 1117015860944044104) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 925769) (lf 6125012663782550487052) (lf 925769) (lf 925769)) (lf 3424627))) (node (node (node (lf 1409392645) (lf 100064886734902) (lf 1409392645) (lf 1409392645)) (node (lf 4228259887) (lf 119852807749676) (lf 4228259887) (lf 4228259887)) (node (lf 14430134419) (lf 9372063005305799114848) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 882806692772347936) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 1008923973604081750) (lf 5435957261) (lf 5435957261)) (node (lf 135801968320663) (lf 9150539923744552026166) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509781) (lf 720660604922314760) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227913) (lf 7453340383171314171946) (lf 3227913) (lf 3227913))) (node (node (lf 48929945346069) (lf 83567716073496) (lf 48929945346069) (lf 48929945346069)) (node (lf 125907840311429) (lf 1026937269984591936) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789603) (lf 108863999754248) (lf 15369789603) (lf 15369789603)) (lf 3293511)) (node (node (lf 2617548835) (lf 15033172026) (lf 2617548835) (lf 2617548835)) (node (lf 44535388921869) (lf 8412670172889455689804) (lf 44535388921869) (lf 44535388921869)) (node (lf 129207784521898) (lf 6493974571253223391252) (lf 129207784521898) (lf 129207784521898)) (lf 3473789))) (node (node (node (lf 1368199) (lf 119856096297018) (lf 1368199) (lf 1368199)) (node (lf 16040452263) (lf 1080976068271767596) (lf 16040452263) (lf 16040452263)) (node (lf 118761551593620) (lf 855771897982861344) (lf 118761551593620) (lf 118761551593620)) (node (lf 7986798647) (lf 7453232293481722200100) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 1117015861950873696) (lf 1812111379) (lf 1812111379)) (node (lf 1564735) (lf 116553870213178) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 855771894291628040) (lf 1794139) (lf 1794139)) (node (lf 3227925) (lf 936856486981271620) (lf 3227925) (lf 3227925))) (node (node (lf 119309428007061) (lf 7896125281440327368728) (lf 119309428007061) (lf 119309428007061)) (node (lf 127008023044291) (lf 1144040757645852736) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892455) (lf 107758448312328) (lf 1892455) (lf 1892455)) (lf 3391829)) (node (node (lf 15369281669) (lf 15033172040) (lf 15369281669) (lf 15369281669)) (node (lf 5436465227) (lf 8855491109851092566092) (lf 5436465227) (lf 5436465227)) (node (lf 62129856897071) (lf 6125012669280108625942) (lf 62129856897071) (lf 62129856897071)) (lf 83567715745803)))) (node (node (node (node (lf 155655) (lf 1105992) (lf 155655) (lf 155655)) (node (lf 319497) (lf 136353669906516) (lf 319497) (lf 319497)) (node (lf 62128917192781) (lf 9150666041026793046100) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773485231) (lf 7305766419586253045782) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 918813498284261508) (lf 112159514787912) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12282388643) (lf 1080992560946429996) (lf 12282388643) (lf 12282388643)) (node (lf 9076770979996205891734) (lf 909804095508938760) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1040507) (lf 7305703377987562766374) (lf 1040507) (lf 1040507))) (node (node (lf 117108257235091) (lf 1144050654123114616) (lf 117108257235091) (lf 117108257235091)) (node (lf 175926222913568) (lf 1026940568519524410) (lf 175926222913568) (lf 175926222913568)) (node (lf 69825498701855) (lf 792724797103849480) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195179) (lf 891820484667686980) (lf 3195179) (lf 3195179))) (node (node (lf 4228128799) (lf 8855446045267516456984) (lf 4228128799) (lf 4228128799)) (node (lf 5973286981) (lf 1008923970718318664) (lf 5973286981) (lf 5973286981)) (node (lf 925799) (lf 6272559594774731063308) (lf 925799) (lf 925799)) (lf 3490145))) (node (node (node (lf 1597575) (lf 15704612970) (lf 1597575) (lf 1597575)) (node (lf 26941055131685) (lf 136354877866086) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080987069898670224) (lf 9371954915616207143002) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16175186096) (lf 738678306127511584) (lf 16175186096) (lf 16175186096))) (node (node (lf 1695883) (lf 954875280248963148) (lf 1695883) (lf 1695883)) (node (lf 101717107957927) (lf 1026920777310011446) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332377) (lf 720658405899026440) (lf 53332287332377) (lf 53332287332377)) (node (lf 140204243271870) (lf 7453376409769309945894) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 118208171548823) (lf 954846689523761176) (lf 118208171548823) (lf 118208171548823)) (node (lf 55530505183301) (lf 1144050653250650170) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101264080) (lf 972870983906312200) (lf 15101264080) (lf 15101264080)) (lf 3375425)) (node (node (lf 10625612834976808763408) (lf 112162400469046) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 129206375243971) (lf 1080989262411497544) (lf 129206375243971) (lf 129206375243971)) (node (lf 59930565173291) (lf 7010528436916257636364) (lf 59930565173291) (lf 59930565173291)) (lf 3408249))) (node (node (node (lf 11074117765) (lf 963870384875814966) (lf 11074117765) (lf 11074117765)) (node (lf 7449468971) (lf 116553870278700) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 9150639028225121796196) (lf 1744981) (lf 1744981)) (node (lf 991349) (lf 1071957877122252832) (lf 991349) (lf 991349))) (node (node (lf 3288604689) (lf 1080981567642140758) (lf 3288604689) (lf 3288604689)) (node (lf 9076626847213796245654) (lf 9371909859828724056118) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509721) (lf 101165404733448) (lf 123709622509721) (lf 123709622509721)) (node (lf 3195149) (lf 891813893100847152) (lf 3195149) (lf 3195149))) (node (node (lf 18143619751945) (lf 1143997876692058136) (lf 18143619751945) (lf 18143619751945)) (node (lf 1026932878448541828) (lf 1144030862041055296) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15772442819) (lf 12348801032) (lf 15772442819) (lf 15772442819)) (lf 3162443)) (node (node (lf 11476967587) (lf 14227767360) (lf 11476967587) (lf 11476967587)) (node (lf 59928820162573) (lf 9371900864724097204300) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742797) (lf 7305658332095684329492) (lf 7315742797) (lf 7315742797)) (lf 3383707))) (node (node (node (lf 79791760533807327459983364) (lf 126453166161978) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719405) (lf 1026937269984591916) (lf 3288719405) (lf 3288719405)) (node (lf 48934106488855) (lf 909818392448942118) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130775) (lf 8781397866791225835556) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 1035953267949748324) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956079) (lf 126450682822714) (lf 69823350956079) (lf 69823350956079)) (node (lf 120410684874907) (lf 936836688792256520) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227927) (lf 972886383511928902) (lf 3227927) (lf 3227927))) (node (node (lf 972878684850667668) (lf 9150503878454858579992) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1035945575395639430) (lf 954875276826345544) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 61029808136231) (lf 108857959956488) (lf 61029808136231) (lf 61029808136231)) (lf 3490135)) (node (node (lf 6912663591) (lf 16107044936) (lf 6912663591) (lf 6912663591)) (node (lf 5302214727) (lf 8412679184486756958292) (lf 5302214727) (lf 5302214727)) (node (lf 69826438291535) (lf 6493974572352735019030) (lf 69826438291535) (lf 69826438291535)) (lf 981868290710913048)))) (node (node (node (node (lf 286739) (lf 14228185172) (lf 286739) (lf 286739)) (node (lf 401417) (lf 125358956118106) (lf 401417) (lf 401417)) (node (lf 101553901283135817486237712) (lf 9150566962934502342742) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9372026984762366017710) (lf 6272640667264605274138) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 385041) (lf 123151745351687) (lf 385041) (lf 385041)) (node (lf 12416606357) (lf 100060390441014) (lf 12416606357) (lf 12416606357)) (node (lf 53332287348821) (lf 693635708220506120) (lf 53332287348821) (lf 53332287348821)) (node (lf 893021) (lf 855785095410728998) (lf 893021) (lf 893021))) (node (node (lf 14295441557) (lf 10201071640) (lf 14295441557) (lf 14295441557)) (node (lf 5033746499) (lf 1144034160575987770) (lf 5033746499) (lf 5033746499)) (node (lf 105785658228184424395685918) (lf 891803990382395400) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3391789) (lf 936857580453101638) (lf 3391789) (lf 3391789))) (node (node (lf 6375596059) (lf 9150620972045170425880) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852041) (lf 1080981565829988424) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121098341) (lf 7231790286609372577804) (lf 8121098341) (lf 8121098341)) (lf 3391851))) (node (node (node (lf 1335443) (lf 17046790270) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 100060390408236) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 9371999951612480929882) (lf 6107603027) (lf 6107603027)) (node (lf 974965) (lf 7674593220167616217120) (lf 974965) (lf 974965))) (node (node (lf 1433759) (lf 963886877550231636) (lf 1433759) (lf 1433759)) (node (lf 135802505339063) (lf 963870381587365942) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526963769417) (lf 792716001010696200) (lf 66526963769417) (lf 66526963769417)) (node (lf 3318163) (lf 909818390502785062) (lf 3318163) (lf 3318163))) (node (node (lf 6715326495144419672198) (lf 819738699897421848) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 97926681079912863791333380) (lf 125351037042752) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709555343520) (lf 882802288551657480) (lf 123709555343520) (lf 123709555343520)) (lf 3522881)) (node (node (lf 123705863954585) (lf 136351656640566) (lf 123705863954585) (lf 123705863954585)) (node (lf 129207314768067) (lf 1117019159478976584) (lf 129207314768067) (lf 129207314768067)) (node (lf 109412288167125515646877738) (lf 882806691430170636) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3506553))) (node (node (node (lf 13221798021) (lf 1035927978913873974) (lf 13221798021) (lf 13221798021)) (node (lf 11879702699) (lf 126450682888236) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530437) (lf 9150666050922397696102) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523817079) (lf 855771896439357472) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456909) (lf 1144031961552699403) (lf 11879456909) (lf 11879456909)) (node (lf 16711622839) (lf 9371954895824997842998) (lf 16711622839) (lf 16711622839)) (node (lf 136903762026649) (lf 909811792090447880) (lf 136903762026649) (lf 136903762026649)) (node (lf 3162383) (lf 8781623053369664536624) (lf 3162383) (lf 3162383))) (node (node (lf 88520954929301) (lf 981868287690866712) (lf 88520954929301) (lf 88520954929301)) (node (lf 47833655337027) (lf 1117012562409111616) (lf 47833655337027) (lf 47833655337027)) (node (lf 6778560549) (lf 936853181466918920) (lf 6778560549) (lf 6778560549)) (lf 3293515)) (node (node (lf 12013854883) (lf 15435874368) (lf 12013854883) (lf 12013854883)) (node (lf 112713566560397) (lf 9150548943038434689100) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194605) (lf 891813891221798932) (lf 7584194605) (lf 7584194605)) (lf 3506559))) (node (node (node (lf 352267) (lf 9060286528) (lf 352267) (lf 352267)) (node (lf 62126769446957) (lf 1117010363385823276) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511432038939215151174) (lf 936845487368699952) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783927) (lf 7010555471708161441828) (lf 17114783927) (lf 17114783927))) (node (node (lf 10403111059) (lf 1144039658134208523) (lf 10403111059) (lf 10403111059)) (node (lf 140200551833759) (lf 117653516124218) (lf 140200551833759) (lf 140200551833759)) (node (lf 120410617757850) (lf 747687700647411720) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195163) (lf 118759604600920) (lf 3195163) (lf 3195163))) (node (node (lf 10404224882845061103626) (lf 8043744270026546003992) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 48933166964805) (lf 1053954470104891464) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805726941383) (lf 111056983244808) (lf 135805726941383) (lf 135805726941383)) (lf 3359067)) (node (node (lf 127005875298467) (lf 119860458373196) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731143) (lf 8486484175180238897236) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090855) (lf 6125057705276382412822) (lf 132507192090855) (lf 132507192090855)) (lf 1080947482513244184)))) (node (node (node (node (lf 1106053) (lf 14630871130) (lf 1106053) (lf 1106053)) (node (lf 58827831894059) (lf 126458870415456) (lf 58827831894059) (lf 58827831894059)) (node (lf 132506252353743) (lf 8855464093750886432854) (lf 132506252353743) (lf 132506252353743)) (node (lf 9372022478413690945710) (lf 7453232287984164061210) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 81605370723245044590002182) (lf 125353386082376) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1515669) (lf 1008906378532044854) (lf 1515669) (lf 1515669)) (node (lf 53332287348809) (lf 101165002031112) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826438225983) (lf 936849888703545382) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 47832447000599) (lf 119856968712216) (lf 47832447000599) (lf 47832447000599)) (node (lf 15235326147) (lf 1144037459110920250) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018337) (lf 91265773649928) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424567) (lf 1071975465952723032) (lf 3424567) (lf 3424567))) (node (node (lf 10805829787) (lf 14227767340) (lf 10805829787) (lf 10805829787)) (node (lf 1663051) (lf 1035947767908483144) (lf 1663051) (lf 1663051)) (node (lf 991333) (lf 7969660049559096819724) (lf 991333) (lf 991333)) (lf 3309935))) (node (node (node (lf 872488965) (lf 128652189450284) (lf 872488965) (lf 872488965)) (node (lf 11068532859376786243596) (lf 4832313388) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14295916739) (lf 8486529217773582450784) (lf 14295916739) (lf 14295916739)) (node (lf 111830139851395718072385586) (lf 7969759139746015428640) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187857) (lf 1035944471588290644) (lf 1187857) (lf 1187857)) (node (lf 105015642841239) (lf 1144014369366540342) (lf 105015642841239) (lf 105015642841239)) (node (lf 103971162662587912732344344) (lf 891795194289242120) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3547567) (lf 7969786166841337839658) (lf 3547567) (lf 3547567))) (node (node (lf 7896026205551422750854) (lf 83567716024344) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 125907840311491) (lf 139646433034304) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181492323) (lf 972874282441244680) (lf 7181492323) (lf 7181492323)) (lf 3162439)) (node (node (lf 123156108132504) (lf 13690830906) (lf 123156108132504) (lf 123156108132504)) (node (lf 8634058123378647646346) (lf 1144042956669141064) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 129207851638955) (lf 6493929535256949604372) (lf 129207851638955) (lf 129207851638955)) (lf 3375485))) (node (node (node (lf 188423) (lf 1116992772475125814) (lf 188423) (lf 188423)) (node (lf 11745452199) (lf 954875276826345516) (lf 11745452199) (lf 11745452199)) (node (lf 118761551708356) (lf 87969184874504) (lf 118761551708356) (lf 118761551708356)) (node (lf 8523800679) (lf 8781623044573571514400) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027202705) (lf 1144034161448697946) (lf 14027202705) (lf 14027202705)) (node (lf 34638576050203) (lf 9371981917422762115126) (lf 34638576050203) (lf 34638576050203)) (node (lf 9150593986187843240088) (lf 738678302235164680) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3293455) (lf 936853188446388286) (lf 3293455) (lf 3293455))) (node (node (lf 119307817394327) (lf 1053925882802536472) (lf 119307817394327) (lf 119307817394327)) (node (lf 98531217785703672605851654) (lf 1117018059967332416) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369781444) (lf 891820483057057800) (lf 15369781444) (lf 15369781444)) (lf 3244369)) (node (node (lf 8338730055520019054755) (lf 13690830920) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114362968260748) (lf 9150593979034708475980) (lf 114362968260748) (lf 114362968260748)) (node (lf 1957999) (lf 7969885233938512265236) (lf 1957999) (lf 1957999)) (lf 10200743947))) (node (node (node (lf 1400971) (lf 117656804573248) (lf 1400971) (lf 1400971)) (node (lf 131953275027600) (lf 1117012562409111596) (lf 131953275027600) (lf 131953275027600)) (node (lf 135804250415303) (lf 720652908340805640) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372063017957162926262) (lf 891813892295540772) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14161240211) (lf 1117019160485757030) (lf 14161240211) (lf 14161240211)) (node (lf 139650795946142) (lf 131948912115770) (lf 139650795946142) (lf 139650795946142)) (node (lf 6241869901) (lf 855774093314916360) (lf 6241869901) (lf 6241869901)) (node (lf 3211553) (lf 7674737351848366751806) (lf 3211553) (lf 3211553))) (node (node (lf 120407194820755) (lf 9150548914451132366872) (lf 120407194820755) (lf 120407194820755)) (node (lf 5436416071) (lf 1008922871206674504) (lf 5436416071) (lf 5436416071)) (node (lf 1108016365720846534) (lf 118753564753928) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3162463)) (node (node (lf 1035927981061849222) (lf 136353133035596) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040730831) (lf 8412724220483030745172) (lf 16040730831) (lf 16040730831)) (node (lf 140203907735783) (lf 7969741119849947774998) (lf 140203907735783) (lf 140203907735783)) (lf 1138732))))) (node (node (node (node (node (lf 155653) (lf 1105984) (lf 155653) (lf 155653)) (node (lf 319525) (lf 126458065109076) (lf 319525) (lf 319525)) (node (lf 53331750412365) (lf 9150611997831264501844) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773485287) (lf 909828289865531414) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 81000834017446539126980612) (lf 126453166161984) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1499315) (lf 1117018059967332396) (lf 1499315) (lf 1499315)) (node (lf 1108004270019068102) (lf 855760899175186440) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16712122552) (lf 7453250308979743342630) (lf 16712122552) (lf 16712122552))) (node (node (lf 1243039678052057092) (lf 1117021359777448042) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 175926223028256) (lf 1117009263874179130) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690034767) (lf 90166262005768) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309863) (lf 7453376426261984362564) (lf 3309863) (lf 3309863))) (node (node (lf 1302559) (lf 9371927857734559154200) (lf 1302559) (lf 1302559)) (node (lf 48933703852101) (lf 1117009263874179144) (lf 48933703852101) (lf 48933703852101)) (node (lf 6913040457) (lf 5903624713299868942348) (lf 6913040457) (lf 6913040457)) (lf 3342687))) (node (node (node (lf 1138823) (lf 15436144742) (lf 1138823) (lf 1138823)) (node (lf 128654538793098) (lf 128658162139236) (lf 128654538793098) (lf 128654538793098)) (node (lf 1080987069898670284) (lf 9372062999808240975958) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 7583965233) (lf 101165405290522) (lf 7583965233) (lf 7583965233))) (node (node (lf 1695889) (lf 131950724382792) (lf 1695889) (lf 1695889)) (node (lf 34638307581975) (lf 954863182198341686) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882073) (lf 972858889278226440) (lf 66526426882073) (lf 66526426882073)) (node (lf 140204243271870) (lf 7453340380972290916390) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 100615582834835) (lf 136349643374616) (lf 100615582834835) (lf 100615582834835)) (node (lf 15235375299) (lf 1117021358502264890) (lf 15235375299) (lf 15235375299)) (node (lf 12986944728738332016672) (lf 882798990016725000) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3522875)) (node (node (lf 12819095703) (lf 12214288438) (lf 12819095703) (lf 12819095703)) (node (lf 99740291233317385788735498) (lf 1144037459110920264) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 991305) (lf 7010501415318493364236) (lf 991305) (lf 991305)) (lf 3506547))) (node (node (node (lf 2483134469) (lf 100064618348598) (lf 2483134469) (lf 2483134469)) (node (lf 7449485359) (lf 131948912050220) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 8855473108646722584676) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 891813892027105312) (lf 1859763) (lf 1859763))) (node (node (lf 2214731785) (lf 1026938371845161046) (lf 2214731785) (lf 2214731785)) (node (lf 7010591510958326464662) (lf 9371900852629469298742) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136903762043093) (lf 747682203089190920) (lf 136903762043093) (lf 136903762043093)) (node (lf 3260681) (lf 7969849217236121141290) (lf 3260681) (lf 3260681))) (node (node (lf 18143619768329) (lf 954846689523925016) (lf 18143619768329) (lf 18143619768329)) (node (lf 125908377182341) (lf 1035944469373550656) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772475619) (lf 111063023042568) (lf 15772475619) (lf 15772475619)) (lf 3342663)) (node (node (lf 2885984291) (lf 16643981370) (lf 2885984291) (lf 2885984291)) (node (lf 42336231399437) (lf 8486457149184428113996) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071985919098699946) (lf 828750302298767380) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3506557))) (node (node (node (lf 1630343) (lf 123154631229498) (lf 1630343) (lf 1630343)) (node (lf 16040583343) (lf 1117004865827602476) (lf 16040583343) (lf 16040583343)) (node (lf 1761367) (lf 101166210785318) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 7674593222366639472676) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812127763) (lf 1117015862219309152) (lf 1812127763) (lf 1812127763)) (node (lf 35738356244535) (lf 117653516058682) (lf 35738356244535) (lf 35738356244535)) (node (lf 51133398212635) (lf 882793492458504200) (lf 51133398212635) (lf 51133398212635)) (node (lf 3277077) (lf 972885284000301124) (lf 3277077) (lf 3277077))) (node (node (lf 119309428072601) (lf 8265060162915189489688) (lf 119309428072601) (lf 119309428072601)) (node (lf 127008023109831) (lf 1117021358502264896) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449927751) (lf 909835981346619400) (lf 7449927751) (lf 7449927751)) (lf 3424597)) (node (node (lf 125355399856260) (lf 15301640264) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436465223) (lf 9150639015030982262860) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574767) (lf 7010456384819777716246) (lf 69826572574767) (lf 69826572574767)) (lf 918817895927611416)))) (node (node (node (node (lf 155659) (lf 589835) (lf 155659) (lf 155659)) (node (lf 3288637449) (lf 139652204838996) (lf 3288637449) (lf 3288637449)) (node (lf 62128917192777) (lf 9372062998708729348180) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773452495) (lf 7969849206241004863510) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 112159850864778) (lf 117653516124167) (lf 112159850864778) (lf 112159850864778)) (node (lf 12282388627) (lf 1117021358502264876) (lf 12282388627) (lf 12282388627)) (node (lf 1108004270018969750) (lf 936825693675814920) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1007723) (lf 7453277330577507614758) (lf 1007723) (lf 1007723))) (node (node (lf 14295408787) (lf 10200907800) (lf 14295408787) (lf 14295408787)) (node (lf 1597507) (lf 1053962166686400570) (lf 1597507) (lf 1597507)) (node (lf 69825364451415) (lf 101166210138120) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244331) (lf 7969930296323065118788) (lf 3244331) (lf 3244331))) (node (node (lf 6375612447) (lf 9150593950447406153752) (lf 6375612447) (lf 6375612447)) (node (lf 48933166948361) (lf 1026938369496236104) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121016393) (lf 6493920523659648335884) (lf 8121016393) (lf 8121016393)) (lf 3514795))) (node (node (node (lf 1204363) (lf 16643981323) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 136355146301546) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080987069898653840) (lf 9371981937213971415130) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507124760752) (lf 6494001599448057430048) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1302663) (lf 963882479503720524) (lf 1302663) (lf 1302663)) (node (lf 101717107957911) (lf 1035927976698970166) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426865737) (lf 738672804676943880) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162371) (lf 891803991993270310) (lf 3162371) (lf 3162371))) (node (node (lf 118209782161559) (lf 1116976278525018136) (lf 118209782161559) (lf 118209782161559)) (node (lf 55531042054213) (lf 116553870278720) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101264032) (lf 93464796938248) (lf 15101264032) (lf 15101264032)) (lf 3408193)) (node (node (lf 10625756950164884619280) (lf 116560447045686) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 129207314784459) (lf 1117018059967332424) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076604459) (lf 7453250294686092181516) (lf 61030076604459) (lf 61030076604459)) (lf 3424633))) (node (node (node (lf 13221601413) (lf 981884783653765174) (lf 13221601413) (lf 13221601413)) (node (lf 4228243495) (lf 117653516124204) (lf 4228243495) (lf 4228243495)) (node (lf 48933972254741) (lf 9150666049822886068324) (lf 48933972254741) (lf 48933972254741)) (node (lf 958565) (lf 7231979448788838760480) (lf 958565) (lf 958565))) (node (node (lf 5436088337) (lf 1117010364392734806) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651826838) (lf 8855419040162426601526) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136903762043033) (lf 855768595756695560) (lf 136903762043033) (lf 136903762043033)) (node (lf 3244301) (lf 909828291610361904) (lf 3244301) (lf 3244301))) (node (node (lf 48930482233365) (lf 918817891968155672) (lf 48930482233365) (lf 48930482233365)) (node (lf 1026937276495052932) (lf 1117010363385823296) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15772442787) (lf 882809985133166600) (lf 15772442787) (lf 15772442787)) (lf 3195211)) (node (node (lf 12013838499) (lf 14630469696) (lf 12013838499) (lf 12013838499)) (node (lf 100344827939109294114947140) (lf 8265105227498765598796) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742765) (lf 7453232284685629177876) (lf 7315742765) (lf 7315742765)) (lf 3408255))) (node (node (node (lf 1138699) (lf 136348770959418) (lf 1138699) (lf 1138699)) (node (lf 4362477615) (lf 1053958868151468076) (lf 4362477615) (lf 4362477615)) (node (lf 52232641372183) (lf 101166881873968) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130743) (lf 7010528450110397169700) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 1053967666459263076) (lf 10403094675) (lf 10403094675)) (node (lf 69823216705591) (lf 136347495432250) (lf 69823216705591) (lf 69823216705591)) (node (lf 14698561738) (lf 972865486348091400) (lf 14698561738) (lf 14698561738)) (node (lf 3277079) (lf 108863999950918) (lf 3277079) (lf 3277079))) (node (node (lf 972878685320454294) (lf 7896161310237346398232) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1035945575865442438) (lf 963882476215304264) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407143526599) (lf 1071965570347876360) (lf 131407143526599) (lf 131407143526599)) (lf 3178841)) (node (node (lf 30239724199971) (lf 16643981384) (lf 30239724199971) (lf 30239724199971)) (node (lf 6375989323) (lf 8634040113371674230868) (lf 6375989323) (lf 6375989323)) (node (lf 69826438291503) (lf 828750302432985110) (lf 69826438291503) (lf 69826438291503)) (lf 1008889888475185176)))) (node (node (node (node (lf 548883) (lf 14227767307) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 131956025983066) (lf 1400875) (lf 1400875)) (node (lf 101553901350691461298454544) (lf 8412724221582542372950) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8855513644349823500462) (lf 828753601236353050) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 647185) (lf 123154362794056) (lf 647185) (lf 647185)) (node (lf 1466533) (lf 954863182198292534) (lf 1466533) (lf 1466533)) (node (lf 48934106603593) (lf 720657306387382280) (lf 48934106603593) (lf 48934106603593)) (node (lf 1711434936395595868) (lf 882806693175001126) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 14295408773) (lf 10201137176) (lf 14295408773) (lf 14295408773)) (node (lf 13356277955) (lf 1026943867054456890) (lf 13356277955) (lf 13356277955)) (node (lf 105785658223678075989245982) (lf 909818389160312840) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3522861) (lf 972886377472131142) (lf 3522861) (lf 3522861))) (node (node (lf 4228112407) (lf 9150638986443679940632) (lf 4228112407) (lf 4228112407)) (node (lf 5436416009) (lf 1117010363385823304) (lf 5436416009) (lf 5436416009)) (node (lf 7584129097) (lf 7305577262904345001996) (lf 7584129097) (lf 7584129097)) (lf 3441003))) (node (node (node (lf 1597587) (lf 100064886702124) (lf 1597587) (lf 1597587)) (node (lf 11068262641749675245580) (lf 981884780365135916) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107619411) (lf 9150666044325327929434) (lf 6107619411) (lf 6107619411)) (node (lf 958515) (lf 7969741125347505913888) (lf 958515) (lf 958515))) (node (node (lf 1695903) (lf 963886877818667092) (lf 1695903) (lf 1695903)) (node (lf 101717107859607) (lf 1008906378532159542) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287234073) (lf 101165136265224) (lf 53332287234073) (lf 53332287234073)) (node (lf 3350935) (lf 8781559997477323096102) (lf 3350935) (lf 3350935))) (node (node (lf 7895918115861830975622) (lf 9150404799263056248856) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 97926681115941660810297348) (lf 126450682888256) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859683) (lf 891809487940616200) (lf 1859683) (lf 1859683)) (lf 3547567)) (node (node (lf 123705863905425) (lf 139650191573046) (lf 123705863905425) (lf 123705863905425)) (node (lf 8043708269824413548682) (lf 1144040757645852744) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411962059) (lf 891813890684928012) (lf 131407411962059) (lf 131407411962059)) (lf 3539321))) (node (node (node (lf 882795696851353733) (lf 1035927979182309430) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 11879702695) (lf 128649974579244) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530389) (lf 9150666053121420951658) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147495) (lf 7969876233336327274528) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940557) (lf 1144031962425442390) (lf 14026940557) (lf 14026940557)) (node (lf 136901614297241) (lf 8486529194683838267446) (lf 136901614297241) (lf 136901614297241)) (node (lf 136904298930329) (lf 936833390257324040) (lf 136904298930329) (lf 136904298930329)) (node (lf 3211535) (lf 882809992917844030) (lf 3211535) (lf 3211535))) (node (node (lf 101715094462613) (lf 1008889885857742872) (lf 101715094462613) (lf 101715094462613)) (node (lf 47834058006599) (lf 1144034160575987776) (lf 47834058006599) (lf 47834058006599)) (node (lf 59930162274341) (lf 972881979022753800) (lf 59930162274341) (lf 59930162274341)) (lf 3457357)) (node (node (lf 15235080355) (lf 16107044928) (lf 15235080355) (lf 15235080355)) (node (lf 114912724033677) (lf 8855419052257054507084) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693645) (lf 972878684514615316) (lf 7315693645) (lf 7315693645)) (lf 3539327))) (node (node (node (lf 614411) (lf 4832362507) (lf 614411) (lf 614411)) (node (lf 7583834161) (lf 1035947767908483116) (lf 7583834161) (lf 7583834161)) (node (lf 103367511432038939215151126) (lf 666609712007053320) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781975) (lf 7305703376888051138596) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 1144039659006836836) (lf 12013723795) (lf 12013723795)) (node (lf 105015575691422) (lf 119852807815226) (lf 105015575691422) (lf 105015575691422)) (node (lf 120410617757850) (lf 765702099425329160) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244315) (lf 7305793463174249873470) (lf 3244315) (lf 3244315))) (node (node (lf 10404368998033136959498) (lf 8265105198911463276568) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 4899528773) (lf 1117004865827602504) (lf 4899528773) (lf 4899528773)) (node (lf 135805726941351) (lf 1071967769371164680) (lf 135805726941351) (lf 135805726941351)) (lf 3391835)) (node (node (lf 127005875364007) (lf 123158993305676) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449862223) (lf 8855419056655101018196) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735787) (lf 6272640665065582018582) (lf 140203907735787) (lf 140203907735787)) (lf 1116976279532273688)))) (node (node (node (node (lf 1138821) (lf 15033491552) (lf 1138821) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 128657893703776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 132506252353741) (lf 8634112172065223917654) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974385) (lf 747682206847385626) (lf 1974385) (lf 1974385))) (node (node (lf 1187979) (lf 125353654517832) (lf 1187979) (lf 1187979)) (node (lf 12416491669) (lf 1026920777309962294) (lf 12416491669) (lf 12416491669)) (node (lf 66526963769431) (lf 882786895388639240) (lf 66526963769431) (lf 66526963769431)) (node (lf 14093884496544902529118) (lf 972878685722574886) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 84022336846697872777953286) (lf 125354526933016) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 13624729795) (lf 1035953265466703930) (lf 13624729795) (lf 13624729795)) (node (lf 53332689952801) (lf 1071947978161569800) (lf 53332689952801) (lf 53332689952801)) (lf 3522871)) (node (node (lf 10805829783) (lf 15033172012) (lf 10805829783) (lf 10805829783)) (node (lf 58829979623499) (lf 1144034160575987784) (lf 58829979623499) (lf 58829979623499)) (node (lf 827465) (lf 666609716973174796) (lf 827465) (lf 827465)) (lf 3342703))) (node (node (node (lf 1409359877) (lf 131950724382764) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 131948912001068) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 8855464099248444571744) (lf 14295916691) (lf 14295916691)) (node (lf 2023651) (lf 7010555469509138186272) (lf 2023651) (lf 2023651))) (node (node (lf 1140957193) (lf 1117009265149542484) (lf 1140957193) (lf 1140957193)) (node (lf 100617327796375) (lf 8486421108292781178934) (lf 100617327796375) (lf 100617327796375)) (node (lf 103972048106303450790821912) (lf 909809593067159560) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3383707) (lf 855785095679164458) (lf 3383707) (lf 3383707))) (node (node (lf 1253401) (lf 1026904284635545624) (lf 1253401) (lf 1253401)) (node (lf 125908377182403) (lf 1080976068271767616) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504023779) (lf 96763331870728) (lf 15504023779) (lf 15504023779)) (lf 3211591)) (node (node (lf 123156108132496) (lf 14227767354) (lf 123156108132496) (lf 123156108132496)) (node (lf 8634058124478159274122) (lf 1117024657037197384) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 130857656139978) (lf 828744804740546580) (lf 130857656139978) (lf 130857656139978)) (lf 3391869))) (node (node (node (lf 319495) (lf 1144014369366392843) (lf 319495) (lf 319495)) (node (lf 12819226795) (lf 1026932871938015276) (lf 12819226795) (lf 12819226795)) (node (lf 118761551708308) (lf 111058526748680) (lf 118761551708308) (lf 118761551708308)) (node (lf 8523800663) (lf 6494001601647080685604) (lf 8523800663) (lf 8523800663))) (node (node (lf 936845490254913676) (lf 1026943869403299936) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 11585104751532957909034) (lf 9150666024534118629430) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1117012018962530456) (lf 747685501624123400) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3326223) (lf 972881985465417790) (lf 3326223) (lf 3326223))) (node (node (lf 119309428007063) (lf 1080947480969412632) (lf 119309428007063) (lf 119309428007063)) (node (lf 98531217821735768226848774) (lf 1144039658134208576) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15369781412) (lf 909834881834975240) (lf 15369781412) (lf 15369781412)) (lf 3260753)) (node (node (lf 1351717) (lf 14227767368) (lf 1351717) (lf 1351717)) (node (lf 112713499443340) (lf 8634103159368411021388) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129856929895) (lf 891794096388620308) (lf 62129856929895) (lf 62129856929895)) (lf 10201686040))) (node (node (node (lf 1663115) (lf 119856096297024) (lf 1663115) (lf 1663115)) (node (lf 131953275027600) (lf 1144034160575987756) (lf 131953275027600) (lf 131953275027600)) (node (lf 119311441649815) (lf 747674506507681800) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 7969849213937586257956) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 1117019160754192486) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1144019320927797406) (lf 136347495497786) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6510321749) (lf 891802890870751240) (lf 6510321749) (lf 6510321749)) (node (lf 3244321) (lf 7969885257028256448574) (lf 3244321) (lf 3244321))) (node (node (lf 86871821664394) (lf 9371909843336049639448) (lf 86871821664394) (lf 86871821664394)) (node (lf 44535120453641) (lf 1026937269984591944) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108016365720846502) (lf 1071975465952673800) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3211615)) (node (node (lf 1035927981531652230) (lf 117661971955796) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893198023) (lf 8855446078252865290324) (lf 13893198023) (lf 13893198023)) (node (lf 132507192058063) (lf 747680007824130070) (lf 132507192058063) (lf 132507192058063)) (lf 12214255627))))) (node (node (node (node (node (lf 286725) (lf 524299) (lf 286725) (lf 286725)) (node (lf 3288653833) (lf 128657088397396) (lf 3288653833) (lf 3288653833)) (node (lf 53331750395977) (lf 9150621005030519259220) (lf 53331750395977) (lf 53331750395977)) (node (lf 131407411994799) (lf 972878684648833046) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 9887797121270329483274) (lf 136348770959424) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1466531) (lf 1080990361923141676) (lf 1466531) (lf 1466531)) (node (lf 972895731106496662) (lf 882782497342062600) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 136905708208312) (lf 765703202426667046) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1243039678253408260) (lf 1117024658043895920) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1441187619047604256) (lf 1144030862041055290) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 69825498701915) (lf 1071946878649925640) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326247) (lf 7674737355146901635140) (lf 3326247) (lf 3326247))) (node (node (lf 2214846491) (lf 8412724187497681911832) (lf 2214846491) (lf 2214846491)) (node (lf 5436416069) (lf 1144030862041055304) (lf 5436416069) (lf 5436416069)) (node (lf 843877) (lf 6051198665889813790732) (lf 843877) (lf 843877)) (lf 3375457))) (node (node (node (lf 1204359) (lf 15435874315) (lf 1204359) (lf 1204359)) (node (lf 128654337392778) (lf 136354743648356) (lf 128654337392778) (lf 128654337392778)) (node (lf 1008921229322190992) (lf 8855446081551400173658) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 132507191877809) (lf 855768597904474138) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1302667) (lf 136348770959432) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503578662) (lf 963870381587300406) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287332425) (lf 81370168852488) (lf 53332287332425) (lf 53332287332425)) (node (lf 17114775742) (lf 7969849215037097885734) (lf 17114775742) (lf 17114775742))) (node (node (lf 118207768879251) (lf 139648178307096) (lf 118207768879251) (lf 118207768879251)) (node (lf 1613893) (lf 1144042956669141050) (lf 1613893) (lf 1613893)) (node (lf 12986944727638820388896) (lf 891806189405683720) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3277119)) (node (node (lf 1318945) (lf 12214337590) (lf 1318945) (lf 1318945)) (node (lf 120410416455883) (lf 1035953265466703944) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925227) (lf 828753600296828940) (lf 1925227) (lf 1925227)) (lf 3252619))) (node (node (node (lf 4630683653) (lf 100064618414134) (lf 4630683653) (lf 4630683653)) (node (lf 3154468903) (lf 136347495432236) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 9150621013826612281444) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 972878685319921696) (lf 1728691) (lf 1728691))) (node (node (lf 3288473609) (lf 1026938372113596502) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925158) (lf 8486466144289054965814) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441764505) (lf 765696601867108360) (lf 119311441764505) (lf 119311441764505)) (node (lf 3326217) (lf 7969885246033140170794) (lf 3326217) (lf 3326217))) (node (node (lf 48930482233367) (lf 963853888912883736) (lf 48930482233367) (lf 48930482233367)) (node (lf 1026937276964839618) (lf 1080980466318344256) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15504007363) (lf 114361557975048) (lf 15504007363) (lf 15504007363)) (lf 3375433)) (node (node (lf 2886000675) (lf 17046683706) (lf 2886000675) (lf 2886000675)) (node (lf 44535388872717) (lf 8634031101774372962380) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194667) (lf 7969714097152671875092) (lf 7584194667) (lf 7584194667)) (lf 3539325))) (node (node (node (lf 1677860873) (lf 125351036928011) (lf 1677860873) (lf 1677860873)) (node (lf 8781505959783715651750) (lf 981901273039798316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232775721031) (lf 101166210834470) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114800375) (lf 7969741127546529169444) (lf 17114800375) (lf 17114800375))) (node (node (lf 5570224147) (lf 1144037459983581280) (lf 5570224147) (lf 5570224147)) (node (lf 69823350956091) (lf 123151745286202) (lf 69823350956091) (lf 69823350956091)) (node (lf 52232909840411) (lf 891800691847462920) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 1071964475802632260) (lf 3162391) (lf 3162391))) (node (node (lf 828750302635278484) (lf 8486421091800106762264) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 963883583311200390) (lf 1117024657037197376) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449927719) (lf 936857579513495560) (lf 7449927719) (lf 7449927719)) (lf 3490133)) (node (node (lf 1368103) (lf 15435874376) (lf 1368103) (lf 1368103)) (node (lf 6376005711) (lf 9150666036628746534988) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324327) (lf 693636812295585814) (lf 69826438324327) (lf 69826438324327)) (lf 954846692946640920)))) (node (node (node (node (lf 286731) (lf 1138760) (lf 286731) (lf 286731)) (node (lf 401445) (lf 136353804124246) (lf 401445) (lf 401445)) (node (lf 53331750363153) (lf 8486484176279750525014) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773452463) (lf 855766398881218582) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 139275) (lf 117656804573256) (lf 139275) (lf 139275)) (node (lf 1515699) (lf 1117024657037197356) (lf 1515699) (lf 1515699)) (node (lf 1108003719927611542) (lf 76972122275848) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1007707) (lf 7969786164642314584102) (lf 1007707) (lf 1007707))) (node (node (lf 10268876933) (lf 100065759117336) (lf 10268876933) (lf 10268876933)) (node (lf 4765294659) (lf 1080983764853276730) (lf 4765294659) (lf 4765294659)) (node (lf 105784551419033653416149022) (lf 855775192826560520) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260715) (lf 8781560015069509140550) (lf 3260715) (lf 3260715))) (node (node (lf 2080595991) (lf 9371954879332323426328) (lf 2080595991) (lf 2080595991)) (node (lf 4899512329) (lf 1035945568885194824) (lf 4899512329) (lf 4899512329)) (node (lf 991335) (lf 828743704692031500) (lf 991335) (lf 991335)) (lf 3539297))) (node (node (node (lf 1335435) (lf 16644137080) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 136355548954736) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 8855491117547673960538) (lf 1728595) (lf 1728595)) (node (lf 132507124760752) (lf 828753601639006240) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1433735) (lf 1026932874287022156) (lf 1433735) (lf 1433735)) (node (lf 105015777091751) (lf 1116992771199598646) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972287513) (lf 747680004065902600) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195139) (lf 7674755353052736733222) (lf 3195139) (lf 3195139))) (node (node (lf 118209782145171) (lf 819738698957897752) (lf 118209782145171) (lf 118209782145171)) (node (lf 55531042086981) (lf 117653516124224) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101198496) (lf 101166881308680) (lf 15101198496) (lf 15101198496)) (lf 3440961)) (node (node (lf 10625756967207516225560) (lf 123157516910646) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 129206509461699) (lf 1053968763756265544) (lf 129206509461699) (lf 129206509461699)) (node (lf 109412288176133265261609034) (lf 7010555458514021908492) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3449251))) (node (node (node (lf 11074183301) (lf 1008906381149601846) (lf 11074183301) (lf 11074183301)) (node (lf 7449468967) (lf 123151745351724) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400632900) (lf 9372026978707803340900) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958549) (lf 7453340377673756033056) (lf 958549) (lf 958549))) (node (node (lf 5436219409) (lf 1117010364661170262) (lf 5436219409) (lf 5436219409)) (node (lf 9076653868811560468630) (lf 9150566945342316298294) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930389) (lf 882790193923571720) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293453) (lf 972878686393663536) (lf 3293453) (lf 3293453))) (node (node (lf 48929945329673) (lf 954846689523990552) (lf 48929945329673) (lf 48929945329673)) (node (lf 1026937276964839556) (lf 1144031961552699456) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 8634112179769926238370) (lf 891817184522125320) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244363)) (node (node (lf 15235063971) (lf 15033172032) (lf 15235063971) (lf 15235063971)) (node (lf 114912724082885) (lf 8412679180088710447180) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194661) (lf 7453250299084138692628) (lf 7584194661) (lf 7584194661)) (lf 3441023))) (node (node (node (lf 106507) (lf 139646432919563) (lf 106507) (lf 106507)) (node (lf 4362477613) (lf 1117009263874179116) (lf 4362477613) (lf 4362477613)) (node (lf 65427317907479) (lf 101166881923120) (lf 65427317907479) (lf 65427317907479)) (node (lf 17114783975) (lf 7453250307880231714852) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013707411) (lf 1080989264223535204) (lf 12013707411) (lf 12013707411)) (node (lf 96114251522628260181950494) (lf 112155286896698) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14698561690) (lf 87967238717448) (lf 14698561690) (lf 14698561690)) (node (lf 3326231) (lf 1071965575314260038) (lf 3326231) (lf 3326231))) (node (node (lf 972878685320454292) (lf 8265096191712208519192) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 8486466157489704943750) (lf 1026932871938015304) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143526567) (lf 936859778536783880) (lf 131407143526567) (lf 131407143526567)) (lf 3277145)) (node (node (lf 88859811120685952352403462) (lf 17046683720) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 8855401042256591503444) (lf 7449731147) (lf 7449731147)) (node (lf 110620845065368920025317422) (lf 7969714098252183502870) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1026904286984699928)))) (node (node (node (node (lf 548899) (lf 14228217940) (lf 548899) (lf 548899)) (node (lf 32438747504683) (lf 136354072559706) (lf 32438747504683) (lf 32438747504683)) (node (lf 123709085573325) (lf 8855446079352376918102) (lf 123709085573325) (lf 123709085573325)) (node (lf 9372026984762365821102) (lf 7010510430214329516058) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 385055) (lf 123151745351691) (lf 385055) (lf 385055)) (node (lf 12013838485) (lf 963870381587251254) (lf 12013838485) (lf 12013838485)) (node (lf 66526426882133) (lf 747678904554258440) (lf 66526426882133) (lf 66526426882133)) (node (lf 2089087) (lf 891813892429758502) (lf 2089087) (lf 2089087))) (node (node (lf 954846693886673028) (lf 112160387203096) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 13624713411) (lf 1035951066443415610) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 936839987327189000) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 972891875030270032) (lf 3359031) (lf 3359031))) (node (node (lf 6375596055) (lf 9150666008041444212760) (lf 6375596055) (lf 6375596055)) (node (lf 5973286921) (lf 1144031961552699464) (lf 5973286921) (lf 5973286921)) (node (lf 925797) (lf 7453151215494289850380) (lf 925797) (lf 925797)) (lf 3457387))) (node (node (node (lf 1597603) (lf 3892674571) (lf 1597603) (lf 1597603)) (node (lf 11068532859376786292772) (lf 1080963973643681836) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14430150867) (lf 9372026973210245202010) (lf 14430150867) (lf 14430150867)) (node (lf 974931) (lf 747685505382268960) (lf 974931) (lf 974931))) (node (node (lf 1695919) (lf 1008922874092453972) (lf 1695919) (lf 1695919)) (node (lf 135802102669479) (lf 1053942375476953142) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769369) (lf 855766396733407240) (lf 66526963769369) (lf 66526963769369)) (node (lf 3449251) (lf 972868785286086694) (lf 3449251) (lf 3449251))) (node (node (lf 7896026202252887867526) (lf 9371765728147973521432) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 97926681115943860034904068) (lf 131948912115776) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6913040483) (lf 909823886718533640) (lf 6913040483) (lf 6913040483)) (lf 3178821)) (node (node (lf 88521290481808) (lf 524346) (lf 88521290481808) (lf 88521290481808)) (node (lf 8634004080183119200394) (lf 1080992560946430024) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411962027) (lf 5903633724897170210836) (lf 131407411962027) (lf 131407411962027)) (lf 3187075))) (node (node (node (lf 1105927) (lf 1053942377691824182) (lf 1105927) (lf 1105927)) (node (lf 12819243183) (lf 131948912115756) (lf 12819243183) (lf 12819243183)) (node (lf 117112149942421) (lf 9372063014101892137072) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147479) (lf 7969885240535582031904) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879587985) (lf 1008926172627337306) (lf 11879587985) (lf 11879587985)) (node (lf 16711622809) (lf 9150611981338590085174) (lf 16711622809) (lf 16711622809)) (node (lf 1117015867454570708) (lf 84668703784968) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244303) (lf 891817192172601406) (lf 3244303) (lf 3244303))) (node (node (lf 119307280507029) (lf 1026904284635660312) (lf 119307280507029) (lf 119307280507029)) (node (lf 56630687899719) (lf 1117015860944044096) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076771388835266596) (lf 104459913379848) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178833)) (node (node (lf 12013887651) (lf 16643981376) (lf 12013887651) (lf 12013887651)) (node (lf 114362968260804) (lf 9150566957436944203852) (lf 114362968260804) (lf 114362968260804)) (node (lf 7315693613) (lf 7231979442191768993812) (lf 7315693613) (lf 7315693613)) (lf 136348770959367))) (node (node (node (lf 1155211) (lf 9328721984) (lf 1155211) (lf 1155211)) (node (lf 11879694480) (lf 1053962166686400556) (lf 11879694480) (lf 11879694480)) (node (lf 119311441748167) (lf 675616911396012040) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781943) (lf 7969786163542802956324) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 1053968765970890854) (lf 14161207443) (lf 14161207443)) (node (lf 139650796011694) (lf 123151745351738) (lf 139650796011694) (lf 139650796011694)) (node (lf 6510321755) (lf 792723697592205320) (lf 6510321755) (lf 6510321755)) (node (lf 3277083) (lf 7969876249829001691198) (lf 3277083) (lf 3277083))) (node (node (lf 10404369013426501148682) (lf 8486466127796380549144) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 40136939708425) (lf 1144026463994478664) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143297191) (lf 972891874627551240) (lf 131407143297191) (lf 131407143297191)) (lf 3473755)) (node (node (lf 819750800901554310) (lf 125358016593996) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027448523) (lf 9150566961834990714964) (lf 14027448523) (lf 14027448523)) (node (lf 132507192090831) (lf 828753600967917590) (lf 132507192090831) (lf 132507192090831)) (lf 1143997877296545816)))) (node (node (node (node (lf 1204357) (lf 15033171979) (lf 1204357) (lf 1204357)) (node (lf 90068884532267569981440010) (lf 131956428636256) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709085556881) (lf 9150639020528540401750) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584211025) (lf 855785094605422618) (lf 7584211025) (lf 7584211025))) (node (node (lf 1187975) (lf 126452897726536) (lf 1187975) (lf 1187975)) (node (lf 1351829) (lf 1035927976698921014) (lf 1351829) (lf 1351829)) (node (lf 53332287348761) (lf 891794094777597960) (lf 53332287348761) (lf 53332287348761)) (node (lf 14093884496544902529086) (lf 101166210596902) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 84023517438318590189256710) (lf 126454038577176) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 14161600707) (lf 1117018059967332410) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 792726996127137800) (lf 53332287299617) (lf 53332287299617)) (lf 3359035)) (node (node (lf 12819112095) (lf 15301640236) (lf 12819112095) (lf 12819112095)) (node (lf 99739700883462732043010058) (lf 1026943867054456904) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121098313) (lf 8781316788803793485836) (lf 8121098313) (lf 8121098313)) (lf 3482023))) (node (node (node (lf 2483101701) (lf 136348770959404) (lf 2483101701) (lf 2483101701)) (node (lf 3288719403) (lf 136347495383084) (lf 3288719403) (lf 3288719403)) (node (lf 14698602707) (lf 9150666047623862812768) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 7969786161343779700768) (lf 2023635) (lf 2023635))) (node (node (lf 2214731789) (lf 981902375839809622) (lf 2214731789) (lf 2214731789)) (node (lf 105015642742935) (lf 8265096208204882935862) (lf 105015642742935) (lf 105015642742935)) (node (lf 103972048137830297584074776) (lf 972859988789870600) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3178761) (lf 909828291207708714) (lf 3178761) (lf 3178761))) (node (node (lf 18143619768341) (lf 1116976278525132824) (lf 18143619768341) (lf 18143619768341)) (node (lf 125908377247941) (lf 963886874261880896) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772459235) (lf 104465953177608) (lf 15772459235) (lf 15772459235)) (lf 3227975)) (node (node (lf 1008894837821472912) (lf 14362001466) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1679437) (lf 1144046255204073544) (lf 1679437) (lf 1679437)) (node (lf 130857656139946) (lf 7969669061156398088212) (lf 130857656139946) (lf 130857656139946)) (lf 3416479))) (node (node (node (lf 581639) (lf 9328656442) (lf 581639) (lf 581639)) (node (lf 16040452267) (lf 1035940071326973996) (lf 16040452267) (lf 16040452267)) (node (lf 972894631594852500) (lf 111058929401864) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8523800631) (lf 828753601907441700) (lf 8523800631) (lf 8523800631))) (node (node (lf 1204243) (lf 1035951068658057312) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957909018) (lf 9372062982216054931510) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1117015867454570648) (lf 792721498568917000) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3178773) (lf 104465953439806) (lf 3178773) (lf 3178773))) (node (node (lf 101715631349909) (lf 1116976278525247512) (lf 101715631349909) (lf 101715631349909)) (node (lf 98531217821735768159698950) (lf 1080990361923141696) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 125909249589412) (lf 936856480001851400) (lf 125909249589412) (lf 125909249589412)) (lf 3342673)) (node (node (lf 6778363941) (lf 14362001480) (lf 6778363941) (lf 6778363941)) (node (lf 114362968211596) (lf 9150611993433217990732) (lf 114362968211596) (lf 114362968211596)) (node (lf 69826572574827) (lf 7674755343157132083220) (lf 69826572574827) (lf 69826572574827)) (lf 83571943931928))) (node (node (node (lf 1155085) (lf 125353386082368) (lf 1155085) (lf 1155085)) (node (lf 131953275027600) (lf 1117015860944044076) (lf 131953275027600) (lf 131953275027600)) (node (lf 135804250415255) (lf 765688905285599240) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693419988264583256) (lf 855774095462613028) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1220629) (lf 1144040758250029158) (lf 1220629) (lf 1220629)) (node (lf 1144019320927797406) (lf 139646433034298) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6510321741) (lf 909817289648668680) (lf 6510321741) (lf 6510321741)) (node (lf 3277089) (lf 891817186132803646) (lf 3277089) (lf 3277089))) (node (node (lf 119857371897994) (lf 8265123213309972791320) (lf 119857371897994) (lf 119857371897994)) (node (lf 5973286983) (lf 1035944469373550664) (lf 5973286983) (lf 5973286983)) (node (lf 1071983720075411622) (lf 130849266450440) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3244383)) (node (node (lf 8486322024707295297670) (lf 119860995244116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714443) (lf 9150593983432754987092) (lf 16040714443) (lf 16040714443)) (node (lf 132507192058031) (lf 7453250300183650320406) (lf 132507192058031) (lf 132507192058031)) (lf 12214951990))))) (node (node (node (node (node (lf 548869) (lf 1138752) (lf 548869) (lf 548869)) (node (lf 401447) (lf 131955623329876) (lf 401447) (lf 401447)) (node (lf 62127843418185) (lf 9150639019429028773972) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773485263) (lf 101165136855062) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 79174300680324) (lf 112159246352456) (lf 79174300680324) (lf 79174300680324)) (node (lf 1466515) (lf 1117019159478976556) (lf 1466515) (lf 1466515)) (node (lf 1108004270019068054) (lf 891789696731021320) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16711876792) (lf 828759099599880230) (lf 16711876792) (lf 16711876792))) (node (node (lf 10268876947) (lf 1117024658312331376) (lf 10268876947) (lf 10268876947)) (node (lf 1441187619047604256) (lf 1144031961552699450) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 69825498701911) (lf 765703198936973320) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162411) (lf 7969885260326791331908) (lf 3162411) (lf 3162411))) (node (node (lf 2214846487) (lf 8634085116382599184408) (lf 2214846487) (lf 2214846487)) (node (lf 44535120437257) (lf 981902372551442504) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584145481) (lf 6124985642184786214924) (lf 7584145481) (lf 7584145481)) (lf 3408225))) (node (node (node (lf 1335431) (lf 15704342539) (lf 1335431) (lf 1335431)) (node (lf 1053937981793255562) (lf 139653278580836) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1080978823360118928) (lf 9150593986731289870426) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16175186128) (lf 6125057710773940551712) (lf 16175186128) (lf 16175186128))) (node (node (lf 1433739) (lf 139647037456456) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578646) (lf 1008906378532094006) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769429) (lf 693636807732150280) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114710206) (lf 855775194974240806) (lf 17114710206) (lf 17114710206))) (node (node (lf 100615985504407) (lf 83567715909656) (lf 100615985504407) (lf 100615985504407)) (node (lf 46734412161093) (lf 1117024657037197370) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709622460577) (lf 909820588183601160) (lf 123709622460577) (lf 123709622460577)) (lf 3350935)) (node (node (lf 53330676293657) (lf 12214403126) (lf 53330676293657) (lf 53330676293657)) (node (lf 120410282221763) (lf 1053967664244621384) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030211084363) (lf 7453232280287582666764) (lf 61030211084363) (lf 61030211084363)) (lf 3375481))) (node (node (node (lf 10000375941) (lf 954863185621057590) (lf 10000375941) (lf 10000375941)) (node (lf 4228243499) (lf 112155286896684) (lf 4228243499) (lf 4228243499)) (node (lf 8043744303020015894674) (lf 8855491123045232099428) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 135255098540210) (lf 101165807943712) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5435957257) (lf 1035945571099918422) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925142) (lf 9150548930943806783542) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930391) (lf 792718200033984520) (lf 136904298930391) (lf 136904298930391)) (node (lf 3178765) (lf 882806693846089776) (lf 3178765) (lf 3178765))) (node (node (lf 48929945346057) (lf 1026904284635594776) (lf 48929945346057) (lf 48929945346057)) (node (lf 954875284410613892) (lf 1117009263874179136) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15504007331) (lf 118759604551688) (lf 15504007331) (lf 15504007331)) (lf 3457353)) (node (node (lf 11208532131) (lf 589888) (lf 11208532131) (lf 11208532131)) (node (lf 51132727140365) (lf 9150539935839179931724) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315742821) (lf 828753600833699860) (lf 7315742821) (lf 7315742821)) (lf 3359103))) (node (node (node (lf 4899151881) (lf 125353654517818) (lf 4899151881) (lf 4899151881)) (node (lf 1450033) (lf 1008922871206674476) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 909818392046288934) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130791) (lf 747687704405524516) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570256915) (lf 1035953267681312868) (lf 5570256915) (lf 5570256915)) (node (lf 69823350956087) (lf 125351036977210) (lf 69823350956087) (lf 69823350956087)) (node (lf 104576584825608357357961290) (lf 909815090625380360) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211543) (lf 936857586492899398) (lf 3211543) (lf 3211543))) (node (node (lf 972865490711134356) (lf 8855355973274968883224) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1035941177349128326) (lf 1144050653250650176) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6912794663) (lf 972886377069330440) (lf 6912794663) (lf 6912794663)) (lf 3359063)) (node (node (lf 3691372583) (lf 15704342600) (lf 3691372583) (lf 3691372583)) (node (lf 7449747535) (lf 8265105231896812109908) (lf 7449747535) (lf 7449747535)) (node (lf 61030076833839) (lf 6125039690877872898070) (lf 61030076833839) (lf 61030076833839)) (lf 963853892201398296)))) (node (node (node (node (lf 548875) (lf 13691314252) (lf 548875) (lf 548875)) (node (lf 303113) (lf 123159932829786) (lf 303113) (lf 303113)) (node (lf 101553310987325458780586000) (lf 8855419057754612645974) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9372026984762366017742) (lf 891795195900248086) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 253969) (lf 119856096297032) (lf 253969) (lf 253969)) (node (lf 12416606373) (lf 1144050653250650156) (lf 12416606373) (lf 12416606373)) (node (lf 1777753) (lf 675621309442588680) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 792724800190939174) (lf 1007675) (lf 1007675))) (node (node (lf 117108257235077) (lf 10201022488) (lf 117108257235077) (lf 117108257235077)) (node (lf 5033730115) (lf 1117012562409111610) (lf 5033730115) (lf 5033730115)) (node (lf 105785658228184424664121374) (lf 882796790993436680) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309867) (lf 7969930297422576746566) (lf 3309867) (lf 3309867))) (node (node (lf 4228112411) (lf 8634112137980363456536) (lf 4228112411) (lf 4228112411)) (node (lf 5973352521) (lf 1053959967663112264) (lf 5973352521) (lf 5973352521)) (node (lf 843849) (lf 7010429357724455305228) (lf 843849) (lf 843849)) (lf 3457381))) (node (node (node (lf 1597579) (lf 17046683659) (lf 1597579) (lf 1597579)) (node (lf 59926403964941) (lf 139654620758136) (lf 59926403964941) (lf 59926403964941)) (node (lf 5839167571) (lf 9150639022727563657306) (lf 5839167571) (lf 5839167571)) (node (lf 16174940336) (lf 7453232291282698944544) (lf 16174940336) (lf 16174940336))) (node (node (lf 1695879) (lf 1117004867103031372) (lf 1695879) (lf 1695879)) (node (lf 105015777091735) (lf 954863182198407222) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865689) (lf 765694402843820040) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227907) (lf 7969903258232626429990) (lf 3227907) (lf 3227907))) (node (node (lf 118209782210711) (lf 819738699360550936) (lf 118209782210711) (lf 118209782210711)) (node (lf 97926090784102505085681668) (lf 123151745351744) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709555343520) (lf 855780690384781320) (lf 123709555343520) (lf 123709555343520)) (lf 3506497)) (node (node (lf 87046201075363972919787536) (lf 126456051843126) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 129207314800843) (lf 1080990361923141704) (lf 129207314800843) (lf 129207314800843)) (node (lf 109412288176133265261609002) (lf 855785093665898508) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3473785))) (node (node (node (lf 13221666949) (lf 1026920779927552054) (lf 13221666949) (lf 13221666949)) (node (lf 7449600047) (lf 125351037042732) (lf 7449600047) (lf 7449600047)) (node (lf 102762974726248130400632852) (lf 9150639029324633423974) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 7969849211738563002400) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 1144031962157006934) (lf 10805715085) (lf 10805715085)) (node (lf 12416639129) (lf 9150593966940080570422) (lf 12416639129) (lf 12416639129)) (node (lf 123709622493337) (lf 891797393312530440) (lf 123709622493337) (lf 123709622493337)) (node (lf 3326221) (lf 7969930285327948841008) (lf 3326221) (lf 3326221))) (node (node (lf 48930482233353) (lf 963853888912949272) (lf 48930482233353) (lf 48930482233353)) (node (lf 1630279) (lf 1080983764853276736) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 909831583300042760) (lf 1876069) (lf 1876069)) (lf 3260747)) (node (node (lf 11476983971) (lf 15301640256) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082829) (lf 8486466156383682871372) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194637) (lf 882806691967041556) (lf 7584194637) (lf 7584194637)) (lf 3473791))) (node (node (node (lf 221195) (lf 139647305891898) (lf 221195) (lf 221195)) (node (lf 7583703085) (lf 1026938369496236076) (lf 7583703085) (lf 7583703085)) (node (lf 65426780905495) (lf 855780694075883568) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783959) (lf 828759099465662500) (lf 17114783959) (lf 17114783959))) (node (node (lf 14161191059) (lf 1117018061242564708) (lf 14161191059) (lf 14161191059)) (node (lf 140200551833775) (lf 116553870278714) (lf 140200551833775) (lf 140200551833775)) (node (lf 14698496154) (lf 1071944679626637320) (lf 14698496154) (lf 14698496154)) (node (lf 3162395) (lf 972888582535184458) (lf 3162395) (lf 3162395))) (node (node (lf 1269787) (lf 9150539907251877609496) (lf 1269787) (lf 1269787)) (node (lf 44535120453701) (lf 1035940071326974024) (lf 44535120453701) (lf 44535120453701)) (node (lf 127008828350631) (lf 972888576092618760) (lf 127008828350631) (lf 127008828350631)) (lf 3342681)) (node (node (lf 100617059360931) (lf 116561923440716) (lf 100617059360931) (lf 100617059360931)) (node (lf 6375989319) (lf 9150548947436481200212) (lf 6375989319) (lf 6375989319)) (node (lf 110621361578709332299202606) (lf 720658410059857942) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 1035911486239457304)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14362402902) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827831877675) (lf 125359358771296) (lf 58827831877675) (lf 58827831877675)) (node (lf 132505178595533) (lf 9150593984532266614870) (lf 132505178595533) (lf 132505178595533)) (node (lf 9372026984762097385646) (lf 7305658335394219212826) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 647215) (lf 123154631229512) (lf 647215) (lf 647215)) (node (lf 1515685) (lf 981884780365168694) (lf 1515685) (lf 1515685)) (node (lf 48934106603545) (lf 792714901499052040) (lf 48934106603545) (lf 48934106603545)) (node (lf 69826975096895) (lf 909828290939273254) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1237015) (lf 116558433779736) (lf 1237015) (lf 1237015)) (node (lf 14161584323) (lf 1117015860944044090) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018385) (lf 972868784883023880) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408183) (lf 8781623070961850581072) (lf 3408183) (lf 3408183))) (node (node (lf 6375858207) (lf 589868) (lf 6375858207) (lf 6375858207)) (node (lf 99135164195684672269221896) (lf 1008926169741606984) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8121000009) (lf 7674512144379207122956) (lf 8121000009) (lf 8121000009)) (lf 3285391))) (node (node (node (lf 7158066364012550996100) (lf 9328721964) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532859376786292748) (lf 1116992771199516716) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698586323) (lf 9372063002007264231514) (lf 14698586323) (lf 14698586323)) (node (lf 974899) (lf 7453250305681208459296) (lf 974899) (lf 974899))) (node (node (lf 7600842271574581133446) (lf 1026937272333533268) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802102669463) (lf 1116992771199664182) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426767385) (lf 882787994900283400) (lf 66526426767385) (lf 66526426767385)) (node (lf 3514795) (lf 7010555475006696325162) (lf 3514795) (lf 3514795))) (node (node (lf 7896026205551489900678) (lf 83567179153432) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 117111747289283) (lf 136347495497792) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181475939) (lf 936845484885409800) (lf 7181475939) (lf 7181475939)) (lf 3195205)) (node (node (lf 1008894837821472912) (lf 589882) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8634058124478226456714) (lf 1117021358502264904) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411765419) (lf 6124994653782087483412) (lf 131407411765419) (lf 131407411765419)) (lf 3219847))) (node (node (node (lf 73735) (lf 1080963973643681803) (lf 73735) (lf 73735)) (node (lf 16040468655) (lf 136347495497772) (lf 16040468655) (lf 16040468655)) (node (lf 119311307415701) (lf 87968782221320) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147447) (lf 972865486751203360) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027071633) (lf 1117012563684425818) (lf 14027071633) (lf 14027071633)) (node (lf 136351858475160) (lf 9371972910223507357750) (lf 136351858475160) (lf 136351858475160)) (node (lf 1008925627905638552) (lf 1071941381091704840) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3260687) (lf 909831590682116158) (lf 3260687) (lf 3260687))) (node (node (lf 101715631349911) (lf 1035911484024619032) (lf 101715631349911) (lf 101715631349911)) (node (lf 98530627489893313900199942) (lf 1144037459110920256) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 125909316706469) (lf 1071961172301299720) (lf 125909316706469) (lf 125909316706469)) (lf 3211601)) (node (node (lf 15235113123) (lf 17046683712) (lf 15235113123) (lf 15235113123)) (node (lf 936861435992506508) (lf 9371927886321861476428) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7315497005) (lf 855765299369590804) (lf 7315497005) (lf 7315497005)) (lf 10201653272))) (node (node (node (lf 1269899) (lf 116557561364544) (lf 1269899) (lf 1269899)) (node (lf 16107577518) (lf 1080983764853276716) (lf 16107577518) (lf 16107577518)) (node (lf 119311441748119) (lf 693631310173929480) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577650871) (lf 882806693040783396) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 1080990363735162982) (lf 12013756563) (lf 12013756563)) (node (lf 139650796011678) (lf 125351037042746) (lf 139650796011678) (lf 139650796011678)) (node (lf 6241869909) (lf 101166075904008) (lf 6241869909) (lf 6241869909)) (node (lf 3178785) (lf 882809986878046270) (lf 3178785) (lf 3178785))) (node (node (lf 85232590957989897410068490) (lf 8634040080386325397528) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 48933703852103) (lf 963886874261880904) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805189808295) (lf 114355518177288) (lf 135805189808295) (lf 135805189808295)) (lf 3490139)) (node (node (lf 1035923583015338118) (lf 131955086458956) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027448519) (lf 9371927890719907987540) (lf 14027448519) (lf 14027448519)) (node (lf 132507192090799) (lf 7453232285785140805654) (lf 132507192090799) (lf 132507192090799)) (lf 360459)))) (node (node (node (node (lf 1335429) (lf 15033524320) (lf 1335429) (lf 1335429)) (node (lf 95668988559498) (lf 136354475212896) (lf 95668988559498) (lf 95668988559498)) (node (lf 132505178579089) (lf 9150666042126304673878) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584210993) (lf 882806692369694746) (lf 7584210993) (lf 7584210993))) (node (node (lf 1302673) (lf 126453166161992) (lf 1302673) (lf 1302673)) (node (lf 101167016476820) (lf 1116992771199549494) (lf 101167016476820) (lf 101167016476820)) (node (lf 66526426882121) (lf 909808493555515400) (lf 66526426882121) (lf 66526426882121)) (node (lf 14093884496544902398014) (lf 1071957877524906022) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 84023517546408279848181766) (lf 128653061865496) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 15235342531) (lf 1144039658134208570) (lf 15235342531) (lf 15235342531)) (node (lf 12986944728738600517712) (lf 101166478606344) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391803)) (node (node (lf 10671579287) (lf 15704342572) (lf 10671579287) (lf 10671579287)) (node (lf 99740291179273090748661770) (lf 1053965465221333064) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 991345) (lf 6124994649384040972300) (lf 991345) (lf 991345)) (lf 3391859))) (node (node (node (lf 4630585349) (lf 139646432804875) (lf 4630585349) (lf 4630585349)) (node (lf 3288719399) (lf 4832362540) (lf 3288719399) (lf 3288719399)) (node (lf 14430134467) (lf 9372026976508780085344) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 855785095008075808) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 1008923973335646294) (lf 3288473613) (lf 3288473613)) (node (lf 135802505322663) (lf 8486457137089800208438) (lf 135802505322663) (lf 135802505322663)) (node (lf 103972048137830297449857048) (lf 82469680496648) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3211529) (lf 972878685991010346) (lf 3211529) (lf 3211529))) (node (node (lf 13745439023113) (lf 1143997876692008984) (lf 13745439023113) (lf 13745439023113)) (node (lf 117111747289221) (lf 1008922871206674496) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789635) (lf 107764488110088) (lf 15369789635) (lf 15369789635)) (lf 3260743)) (node (node (lf 123156108083344) (lf 14630469690) (lf 123156108083344) (lf 123156108083344)) (node (lf 44535388921925) (lf 1144050653250650184) (lf 44535388921925) (lf 44535388921925)) (node (lf 130857655943338) (lf 6125039689778361270292) (lf 130857655943338) (lf 130857655943338)) (lf 3441021))) (node (node (node (lf 1237127) (lf 9328721978) (lf 1237127) (lf 1237127)) (node (lf 12819226791) (lf 1053954470104891436) (lf 12819226791) (lf 12819226791)) (node (lf 117112082825364) (lf 972859990736568342) (lf 117112082825364) (lf 117112082825364)) (node (lf 7986798679) (lf 7305658340891777351716) (lf 7986798679) (lf 7986798679))) (node (node (lf 1543675923) (lf 1080987064931844192) (lf 1543675923) (lf 1543675923)) (node (lf 11585104751532957843482) (lf 4832362554) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1117015867454554264) (lf 101165807435784) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3195157) (lf 891820490707484740) (lf 3195157) (lf 3195157))) (node (node (lf 119307817394325) (lf 1143997876692123672) (lf 119307817394325) (lf 119307817394325)) (node (lf 118211393151171) (lf 1117019159478976576) (lf 118211393151171) (lf 118211393151171)) (node (lf 15369535652) (lf 972885277557686280) (lf 15369535652) (lf 15369535652)) (lf 3375445)) (node (node (lf 15369281699) (lf 14630469704) (lf 15369281699) (lf 15369281699)) (node (lf 1695823) (lf 9150621000632472748108) (lf 1695823) (lf 1695823)) (node (lf 69826572574823) (lf 1071938082557378580) (lf 69826572574823) (lf 69826572574823)) (lf 83571943997464))) (node (node (node (lf 9887652990688889487364) (lf 125353654517824) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16107577488) (lf 1053967664244621356) (lf 16107577488) (lf 16107577488)) (node (lf 118211661586583) (lf 792710503452475400) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775325369) (lf 828755801064947750) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1243006692703223812) (lf 1144040758518464614) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 35738356162593) (lf 1026932871938015290) (lf 35738356162593) (lf 35738356162593)) (node (lf 6241820749) (lf 936838887815544840) (lf 6241820749) (lf 6241820749)) (node (lf 3227943) (lf 936853182406590526) (lf 3227943) (lf 3227943))) (node (node (lf 119857170497674) (lf 8486484142194890063896) (lf 119857170497674) (lf 119857170497674)) (node (lf 48933166964745) (lf 1053958868151468104) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108012517094375590) (lf 5534689831825006821388) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3277151)) (node (node (lf 3288653861) (lf 123159530176596) (lf 3288653861) (lf 3288653861)) (node (lf 16040714439) (lf 9371954912317672259668) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735759) (lf 7010555464011580047382) (lf 140203907735759) (lf 140203907735759)) (lf 475147))))))
set_option maxRecDepth 524288 in
private def p28489 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a4a3d1c7c10d251abe3df86928c731e8c31c40178d5e005a356c6ad002d1aae35580169f4f038c02c8fa69fb301847ec4f8b8cd23e2a7b8c0791ee13dce03c8f729ecb01e47b24f3780c63cda1d9c07b076507d603081f4876b01ec1da43b980f60ee20fec06103f907e603081f883ef01840fb41fb80c207ea10fc079043d088603c8220844701e41114f2b80f23caa112c07904490d9e03183668263017c098413780be04da09cc05f0271022603a8088811701d4045413580be04d2099c05f026505ee03b817a82ff01dc0bf436980c60da21b5c06306d50d9603183649ff3054c7fc50318cce1a027aac31b1ea940be1318fce8e03066c02f81510e0140b62a48036a0230a6c736408780ea021a387c6690d011b3603882d9043a1c3c3c086cd0d2e000c03f469780e2063c16c869702e11bc603886fd0df21e5c3db870d0de240427f6c18f00b60a8c7f6502b8a4e06e2810c06f204140a614d8e60a04f0124812c075019e021a7e8cfd11b95408e293842886db018c1b6502182ee1a5e37a821c8cfb1a5c33e501f887a13c27f0c5f30d4d1bd67f086f49c073a5c1518e028ddf1ed4377501d81be04f408d500781d600da7dec19b016d3cb60e381e2936b0de47de47098e12087236bc0791e59026636b80988de7016c37949a381b20fdc05b46e993460b9c4da46e38f2e1b8a36ac0570132015c36a87a50dd2401c08d41a985fe06a280dc7390d7940667d2873a8e971edc3a543b780f60eda7d8c0d5036d1cf604c8fb102391b4604c86d10daa1ed43d286bd0e7a01a40038356a02f0af417e43bb80f60eea80ac06104a602da809c387081d404610e801102e1403e051827c810700e4041500b87c2015c188900aa01b015c805c37b06b11b6e36d8098a013015c0a1811ca00f0a840fa50058d821d62801c6d101311e7e3de879f0c71400616782c69fff015c01f838d00d13ff628d8412952f0b9454b47258f2e1c92379c0e3031a01c416c82a302e23fb47d986f2844f01e41134ffb84ae18627fcc0e91f411d0e39387428da71b4c04c4fa385b202647d181709fef095c3134ff58076015c06180691fe71b7c07f4fdb9fb60c227d6c1c71f593fc602b80bb00fe01a47f7c6c10d953fb6071811a9f2301847c84feb84aa0be27f4c26d06113f9e17283009fcb1f2c38fc7bd0e3d3f8e7d986fa9fc31e5c3864fdf8e1e1e043664fdd81a209d27e2c07501a23f127edc7ab0e593f6612981f49faf1a4c3d487bd0f753e461298f908ee71ef43b94fd584e60c027e9cfb30e151eae3d687aa8db31b6404c47618f7a1d8238ec3010d771aec38e4fd1819e3e4a36fc6df0f6e1afa7e7c3f9016d3e8602f81a3055e04c2384c0991f421c22383c7b50e0d1bfe3d286fe9f9b1bec360c7a50d813f2e02c80991f6204823e4c7c90e393f2606b8fc78a4e06f2797c0b305f91b263db86c88f8f1a4c79787c69f8b01240434fc38f6e1c227e0c1850132020436887b50d8d1ace3a180990d661b6a7dfc6d501313ef604c83590daa3eee3d2873c9f730c44235835c9f6f01ec7dac3f5016d3ebe7d780989f671e943744fb18dd21e9436a4faf8dae3d6408d4f9380ea3e4a372c7b50dc93eb612f8fab80c20ab40fa4fa98f2e1bd27d3c18d02353e963db86f0844f072411347398f6a1ce27d1c6f11f431edc3694f9f8dee06aa0bec07702f93e7604f82748e0303a409846eb8dd61e5c3804f9b8dca1ed435e4f9981fe3e5e37c8f958f6e1b7a381c0791f291ac635887028f231f2c3de87909f2b096c1114f93808e021a7c8c1c703e93e3e168868285ef018412f81c703ed060603b818085eb0bdc05882f49f1b02cc17c471b8bf21a8a35cc6b90e353e2e261868483a307440e986469f1304ac16444718cbe0d54238472f8cd60b4434246b78f121adc39783029f0f072c01b46bb8d761ca27c2c27315011a7e32e869e9f071ca438ac7c90e293e06344869e9eff192433e4f7d82320a9a3d0c7a10c711d8e3d687629ef7199435147718f921dc27bcc0d504e91ad635a8719054d3dde238875f0ecf1f243b34f758c8e00c4019854c88e7198c24e811908e53dce12d821e9ee309641104f6f867a0f527b6c4cd0d0110ae1d583d48847108c051842a9ed7197417382a49ed31934249842f08993d9e00e8033068d3d960e4821e9e870c6c7a14f6380f60fec18d83ba9ec32f1c2cc8bc09ebf3d7c6ba83791acd3d7e1c7837d1ac93d7603183670ce60d927adc73f1eb31e5c3754f57815202bc01b41cb8396073432344858ce6121403183fb06cd3d5603183fb06c93d4e07784469ea318ec32084869e9f0c5c18c82950c8d3d360af84de8ef31ed43bc4f4b82a203a408a41bf813a02ac0dd41b9837e027c0dc4f49816206ea7a3c0d504f93d1620787390f6a1d527a1c07b07f60eca245c48b0c7a12127a0c487090a19cc79f4f3980f60c5479c4f3f87ee3cf6031831306cd3cee1fb84289e730f341fa83b29e6f0fdc1b24f358d260c043dd87bd0e553cce0f081df006d3cc627386930ee23cbe3e487b89e5b09741114f2b839e087a794c7a71e4f1f243e34f2589a61a12791c6410c7a15fc2bc826103e92fee7918bfb092a3052791c49b094e2fb2790c6490cae19f278fc439087600da78ec68f05020b8c16d4f1b89ea1a34280843309cd2f66203840b17b1) (ReplayFast.packedGroup 6 0x1bc612a80b904e906b60738fbd035a322405e8ce6835b3ef47e9815d01ce024c04780911a6a339c6a181c51a9e0b6410e870d0efe1c2c37f8fbb0d2e004c3788fa701d2054c0d681ed0aca35cc6b7c2571fb906b615081e9026a118c6b8835d1ac611ec6b78519035a0b9c2884fbd82ba039c6a1809101723ef27e9c15d038a0b2e6a782cb193d3ef662d8fa7838a353c65d82d91fda3f4c10e40e782ba039c7d38fbd1d79404e2ff86a09fdf10c42734fbd84020a5c7364f9d81623e727d3c0e71a4d3e7e1f287489e630c4c23d8f369cc319bc3524e4d80720e1c1e2806918d33fbc04040e781ce3176104815c98b7066c82a46f59f060c02073c15d1a6a039c37a8cd09053181c35047078b8220a237ad065013e035406c8ce71ada100c0c28255048a01c402d82f305423e9c7ac90470131100e65d84031a851bce00c80868ddf1b947cf46cd8a7a1562201c1a304aa412210ac5f30b7d039e0ae8245038a01c402d8d3501ce034406a80d919a2353c6738c890dde35b416c86f10dea087438381ab00063f0c36386d308060202073ccd102ba09140e2807100b634d410a86f30dde316c62e8d4f19ce0b6434b86cd0e0e1bc410e800301ce08bc36381ab0e1a3f0c04084fd1f521b4c3dc901302e91bce12281c500e2016c6a782d9031e0b2c379821d193e32ec385870d1f861c0437f87250da60a840f682ed0bd235cc281c25704e908560ae8245038a01c402d82150dde353c67382d90de208740d5870d1f863ea436981750a0635c210ac21502ba09140e2807100b6353c64482d9031e01d410e870b1f863ecc3698fed07be32ec633c05f1f79085610a815c8ddf063c0c28e4c842b34d412b8245038a01c402d8d4f1ae635c416c818f07e61c220aecd3518ce38646348e831a2639846d380390176057412a90731c5e061483a907101b23ab41c980690f4a1af435f86c3045e085437786c90dfa05c40ba80810356039c27c851b1e6141c61248eb3030a02ec01c8c6918ce41c435e86bf0d861bbc36486fd00fe02040d5822f042a13f413d817102ea1ee431280e70ee23ab428d84e6a0eb34d470c8d131cc2369c8398e2f030a02ec01c805700de41d406c8ead072601a435e86bf0d861d2436486fd0102100c0d550759a6a41940ae50739a6a41bc0ae507180d209f431283931d5941be12a8f789c0709247df415d9a2639846d380bb00723a0c70c8d351d46091c16c818f0e0e1bc436386bd010201a41de83931d5a057406c8e2f0356145413a821b816a10920aecd3501aa38647418e611b4e344c01c8ea30176086c6e5827501aa3a8c0c782d9048e015c05882571d6641bc0da815d02a2380c17686991d6141be751818f048e01bc392809904ae3acc1f98eb084370384383821a9cc3344c69a8fc5041e3982383c2d9048e1bbc383906f00220872837c2d9031e05c2836c6170c2a150c2e0506b8a3a103a834c30d06ad419e2fa80b6a0cb095413a506381d204e2830c051068d40be0d1805f205d417e0d580810d921be282ecff50695416e29e85c0a0071b843654fcd8a8615fa745cfcd0355010e11680429a6b400c74582091a6941661478646a0af0fdc212505582ae06d2829c0490f85400e1039002a0a30c4c1a3504f806a0d22826c1cb03c53f8e28c846703563f8c08e504b88d604827cccf990355412615782f2a08f0f946b85041a0820bca37ac1710dea087279ec3ff1e79411614d8cfca0870bd4179866f2083098c350503f861a0d6281ec0e9026140ee3988692a0730ffc05b50378b9a1e2a81ac755081d40ce3b4863884371b7407f400580fe001410d501d8d961b8407f50138ee2140c273500d86260d22804c0d307a602227efc3130695010e02181c300fe3f7c10d50039a26082c73082971d2d3ff6349873106053fd618c83170c8d3fc60c887489f8306740da4fb98cde1a824d1c0d708491f063e081328f8b050c7d347c381a6021a3e0c67705890b2e070869685870b0c31f82ca8dab018436a46cd848e1b323dec0bd1f81121624284868d2f091c34b467d8c9219f23ddc0c720251ede1f28ffc8f6b0fac7dc47ad81c23fd23d2c06d1fe11e860c3901c8f3b018c4d1479b830e40223ccc3e32019020e03680828d3f1a2434f406980ae01a22d8c68b0b6116be34585ae8b5b1a2c2d644e78d1a139a2aac64b0aa905c60378170843701c410d417380de05ca0bbc06f02ed0d6602e835880ff01b403f439f80e60e7a1abc05d06ad0d7602e835c86b701741ad417580de05d20f6c05b03d9048602c8120823b016408e411f80b2047a08dc05902350e76039839c874301cc1d0408180da0202042c06d0109113e326844e843b01c410e43a380e60e8a34dc6890d350b6e34782da85bf1a3c16f42dd8d1e0b72226c64d08991a76344869c8f2f1eb43d047198f5a1c623c5c7bd0f751c463de8710802f1e9400b46e18f4a1b823a4c7b520051aae3da86aa8e671ed43a447318e661cc2391c7330e451c4e39987128f131e2c3c447778f161dda3b4c78b0ed11d963c587648f2b1e743ca47538f3a1d4a3a3c79d0e8d1e3e3ce878e8e4f1c9c3cd47838e4e1e0a3b7c7270edd1d76393875c8f031e043cc477f8f2e1dfa3b6c7970ed91bf63cb86fc8d5b1edc35647378f6e1cda349c7c50d251efe3e186928f771eec34947b98f72)) (q (ReplayFast.packedGroup 6 0x8ac738480180f601d420d83d88ffb01ec03b84ee8f930e6c273470780f601dc38347c78cc63df2390c21707361c84760479f8d1e428a390cdfd05463a0a383c43709e1054e0a9802b014a04c409c870705aa20b2383d11110591ad626590ae8b531e5439045338f8e1a72153c2a71202174441c42a78b8a172c41d422f8d1e1f220a9c7fd1002029401581390262054c15384c5045d0a9e01580a50272407c40c4153814a00ac09c901f10320294015813902a6420c40087fd045f045c32b82810c921a3c03d8079102a201c21884f705c60a9c38b871f0f3e1e2c78e85330b521c1a0a9c0a5014e0bcc01580a50272407c40c81530d6a20cc03d80790b96175488b885482a700ac052813102a6200408b822e8d6b029401586b502611fe621483d8845f201c32b82810c921a3c03d807500f201dc1718e1d054e3aec6d78ed70e32138c357822f0ff11ad608880a5005604e480f881910021ff4324868f022e0a0432b8815100e13dc17186b50d5d407e03d8077203d445e82d884ea22b19a43425055a0aa1aba889d0a30899444633484cb0d09443e12c81cf03ed3e6e7ff8f9b0235443612991088f93172c10b87b90f920b6a0eac1d503ae191a885c071047a1b62884c1c703ed441e071873ca20b01cc1f58748a20702fc0648c78a203169411050ff8cb21a7287ec0d521f7067405b50f987fe0daa87bc2511ec943d601990cf1e3e0452877c05f21dd22b629b85549133014482e48879132221c19588ac91330cb41938898a1e709c479a4dcd9b9a0d5a878cd99028e35fa36fc0ff0dbe01a23b7c4bd0ede1b12877c063091543b61ff86a0a1d7035c0678d96a1d30c7c350856b06cd439e01c83c1010143961bd835aa1c713941ce4171831a038c0b850e184be0bca86fc7890f7d437612f81f4a1b7112c25c50d58716112c86a8068a1b3037c0718d80a1af095417950d58dbe0402869c19d05e51cf602c873ca1a3014401b50cf8a8a433633a8646a1970fc42b18358a193067c0788138a1670fec85950c78342096c17950c589820d1a13fc0d1011109de13f80a104ed430e213852ca18310bc248844ea17f1e243e850bd8cd61a0a85dc43d09d942e63208558a16f10dc22c50b584ba3d92859c31b06cd42c614c8684a15f19a484f434d853a3f0a1a2c34500420d32856c0d3011142ae18a8346a1531a04853c63b0ab5429614b855aa1471d943df50a1834a14aa84fc2d50d09427621b845aa1370eac1655099883614b284bc43708bd425617282dea12710dc848c33d08bd423e095908d8cee1232845c677058d422621a845ca10f1d8c22650858c82156c2ac8051062e0d1a841c43508b54206141829ea0ff0cf42ae507d81d605ea83dc41b0a6141e633b812b058d41de29e85baa0eb0eac27550738a7e15623c3c7870a3d41c62a08036a0ab1d8c22750498ca23dfa823c25b05f141162a0853f006d40b621b84eaa05318f427550218836189a808c1a102f53fe630080b69fdb0eac7e8c4ef1fa213aa7ebc2630c253f4e7eb8f7e9fa318f435281a101cd3f1e2f986a09f8714f42ad47538ea61dd27e0c3fd0c253e8e33786a89d6301d406780b69d5f0c4c1b24ead80960222176c2d905d937961db83bb062a0f726f1cde3031a3ab26f1cde51bc606547124de58326063c0cb8de49d5b06440c78e0c9cdb016423587b51eb6048271bc6e50d8d38be2a185ba9bef00fc1ba83591b9b406c0344dab804a060269ac19f01e205ea62dc5430c291c3607b817a8e17064c151811a859710f4275421d81d606b60cc817a81cf05ec0be80f909d500163648fc30009010e69a80e700863a0c69381ad1c6e052475e821d1b9906b675e8d27035a08761009010835b349c6e6813f1bfa035462d404381ce010c0328cd1043a010c0d680e71a6a0b2c05c8ce7017a3e4c64442cb838a0b2a10ecd4319a2010c05c8c5b0086023c05c81ad01ce04ec65d8fc101c609140e28d4f1ae20b64151821d20421c2c3868fb30e4a048428582ec808706b410480429ae7189421446978a9640b22f4c2571b4d15c62b585710c8d100e2a68646856f04ec0aec0d50369016e05881b4808706b40e280e71a6a0adc6688ce70596350c668824500b6010c6a7405b8d2e09140c281c500b604ec16c815d0806087465d870b0e1a1bfc39281c5048a03a42f480d91ae20fcc6b98da78c4a09f22f4c0b104ae04c46b982a103da17a417646979a8635b434b8d4f048a010e83280d11912010c8224697830a071402d904702b9100e0e280e30d2d0b2e6738c9f027a100c1654c5d8ce21a8215bcd3501ce04ec0e1c0d5036a02c413a41ad81ce04ec70c8d1300ae070c71780c30292053c0a18e971b963abc6fb80e91ff23a8c75881ad07be0fbc754847b026a0d9415582b70e130c7c18e8646835b38bc0c2815d002206b20e1cd1301ce34d40e180c701763ab46d38fd101aa04ec09f814d1bee3abc0cd8fc683873a5c69a80e71a26070c75680d5027606e462d85271bee051c75741c39a2634d4073813b1c32015c3848dcb01aa3f047519029031e070c0ae83e51d611c2606a813f1d2e316c6fb41ad80e2091c7d1415d80e2091c16c870881cf34d40ae80e7035a349c05d8dab04023f1473641ad98ba06b27decff5068d1bc61fb8366835b33440738d350de206b27d3c43508b1) (ReplayFast.packedGroup 6 0x37222bec5810c7615f23b3c1630ecd42461c08dd0a0070e541c08ee89d9b08147664ef186ea3b8275ac3811d57018c03082091d293a26055907c9cbf0de4719c3931a811bce04e86f29c6310d48484e2b8ca21a6a703c3ab0b7537ee0318d689b5706dc67248fd8b2e0cf43f647dd8cda1f7246dc29908bd224e0c69106910302ac6d54871815a02ac17d480385463eba3efc08120060402183cdef1a8106fe0df8307015602743ef813b037a200c26188db1102224c8ab887091b702ac04e813b037a0e4c45388db027a379c40d488d80c60de46a0481b80c60de464e48038fbe38ac401881b0232381a40dce2b1119200e40d8e2b015602743ef813b037a200c030805f11f9206e71580ab013a1f7c09d81bd00be206c4018ca8903738ac3ef881b0232223240dc0ab013a1f7c09d81bd19da1f7c6fd881a9c57227418348db80c6017c1bc8cb8914f018c1bc8ce4908b163c46e47df860e227405680ab0fbe452c46d82fb114e211471588708fbf0b543ef4e0f807e01a419887370d7d381e6fd88449bf3017c7184def86f60e1c76f489d80c621261bc83931ad106fe6fd80ab1bde02740de8df9037e1f7c44e88489bf306fc18380631af20dec7894df7885e11326f7c1bf05aa3bc20dfc05f1bde0b540df816a9bdf37dc18383911bf237bc0a387de9bf719ac16891489bdf02ac04e81bd00be37ba6fcc51d029e1faa6fbc30701560274031805f1a920b540de8df7197232a41bb88029bef0c1c055809d037a37dc3f5851d19d937de055809d037a05146764d39861a37da655c06300c2344472f820b1d112276818889c919f07fc1008d3890f3080c655484980c2017c68b8df9028638ca3c2c785109222fc259888c9093127425088928f0b1fac3ef84990fcd0c1e183887900c23ad43c28209109121e6183878510f2212402f80611c1d21e63c28469060e2124030806304123aaa424c06300be35e465f84691ad11e1602f830700c6122c70380ad015622fc8aa8dfb119e21e48ab87e705a60bec3c28848a2af02ac04e813b034e06f46764c5b8afe316c2c048cf80be0c1c031848b22aa233c45f8e07015a02ac43c915722b21f9c16982fb10920b9c70651598156027402f813b034e06f46f7515780be0c1c031848b10f2381c45f80ab013a0b540de87e7034e051c72b4dfb80be018c24588cf015a02ac0308eb51a3237ec0a387e705a621e417d884905ce3a9a8aac30722a719943404e07860e017c031848b00c23bc47758e071d3a11a434286670cd6231c0f48848a2a3351c0a28cb29c63370c7188c9900be38d609e8cb29c63017c6e18cde9bcf009400c81149b87370c0a181491b75370e6e1813f1bd523f61048de6916307b43758120860f0c1c47e813b0ece22c414c88509163018402f88b11c1f08246fd48fd860e04ec02f87671a92381c0a18e46910304ec44088b1828638d2440c06300be383c6f783811005214602f8cbf19da04f4652478580be32fc1518d548ecf02ac04e81bc860f1f5c16a84cb09a20c1c24788db11b21e143b388508f0b0c1c46c88db0156132c268848f015a38c417d8edd110222c433083550f0922c645382e710e1220644082e711f91e1646788bf118e22c427d851f0f0a3c9c2b1869a9c63018c7754e2b85ce3b7246dc0ad0156018402f82f9058521f6173869f109b0c04421c7310fa5206e42681a71085200e44987df034e21c23eec06300c217e42c04307a28e123c1834523a28a0d2a183c3071006148c3eb478d8fde45143f64523834e206a183c0ab013a06f433280af00c6018471884290a460c1c43887dd00ce339466d85670b3622048a2887c8a47236c3f543079c62148c3c68731060d236e03180611126019c6728cdb0ace166c46e914511b50c1e0308e2b19b6081c1838cdc9c5708447158307860e18941708f7a9c5708241088e2a9c6b018471a820919d938c60308ce9041238c2731ce63041233fa8a7c7ef0fbe0d543f3514d840a0804737514b8cca1a0a44ec84503d222728a4c06100be0a0c16451478cca211e16a86828ecf211442688490ece211a8a2c06300c240ce29d857e88e3197c81984708ecf13ec21784710a3e1d9c3c25143803e07d28a0c6c30e7e0dec1ab800700d144fe2db85b90af13e0e7c18302a27b0c341b88356a2773d5c1b3513987fe0d9a80bc25f202d44de18a83b2a26b03840b951338ce21a8a3a8c1d103e917b61cf85ed0f021d420bbc4e502ed44c60c680e3024144be21f912d8646191a895c151026544a612281eca24f064c0904dad87fa16cc19183b48ad734d424342b99f723984260883b0a5636b42948701057210d424184591e7e15ac3235125942613dc50347758f2a1dd2891c06103ee00b405b51218bf2447e33686a0a23b10d488dc6770c8d446621e84eb2166123285ac53d20b642d42dd511787560f6a888c55b0ab2014485550af8cee120a11cc5d503ba09b411c50a385ce0c0a7bec4cf21393b5e6858e9306ea3a52472ce7f1d2e16ac74f48d380f601e431d85c08e3719b438d48bd917a230428288d291b3199c34148d591ca235428388d891cb140428588e49c3b029c6fec02d03e9148686f85209b5f131c88a4dad886a368e337848690ab19042ad46398eca18e241dc4c1210520e61f688338bde1e0436c4229845a08a46d648079b46))) (q (q (ReplayFast.packedGroup 6 0x3dcc6a54dd98de637626fcc18701be015437d86f71f6601c403787a11a46333415090c69973037c39e874908c61b7465c46f78df61bdc7d9874906a70d4c08e4de780c238cc6874ddb86e6338a6d5c0af013a00a400c8425099e0d1a65cccb902013396270839c9973112426a4cab8ec21132446c4470c8d205e13d8381102e0df413d481784f643bc6bc846b102d1d163a2816101fa37e409d86f88e8b321c3a2888d1a89328641d84cf0fcd1ebe26781b48e8b321c13d915f02c2017c6438cb301be09ec3f88c81008232ac1de83cd1a860fa418887af0dce32840c6874519911ebe0308d0b015a0154013874b0f5e0e7c8808d1e9943321c0b0805f196609ec06f8ca10239005e020806d01be061c3c280bd0d961b1c7d980170e9207ac08d4cab990e09ec0b080fd015e027402f8029003210941a3883b1956149c6a381691a9211943f34cab80be321c659827b02c203f40b287e7194311ac6a44c87870209ea482c46b0fcd221e0ca846b0239211684e83468fe3006480447dd84e20c2233ec5270ecd164e1c683931e0911b606f81871f310e5e80e878484f709ec0318eab220e0a5c8b38cab040239ca13dc06302c202b404e80191a820e5c33e8ce50fba164c6b2846d017a03246438d33215a106c13d446d8a2a018c02f8cb9027a11b22c9c51500c6017c65c813d0b251f76031805f197205846a083970cfa33940c380df027a04747d986fb0dce1f746b280cb03561f8e28d889c8fbb018c67280af013a10943ee8041008a321c1e98d588fbb0ef436480630f0a32823d7c071038a1ab23c6c0410f0b02f4040467d80c619f48488d668cfb018c02f8cb9028219f4031805f1972037c08e86e71f2a006404e878501be010407f439780c6017c65c839710891e160438c868e8f01040804745815600940bd467d80c6017c65c80ab004a06340bd8cce872f018c0b0805f19720e5c09d813d0df233921cbc67d072e1be6055809d036919f60318d4102c60e5e0b080630f0a145467283971aca164e065846d80c6017c65c818701be018468880ad015601540d586fb1f661e8438582a11bb50e5e3c2851500c6017c65c816101fa02bc01480191b56339409e818722da35a42368397099e134c2c9841b068e379c6ac8c87008a221c05e8559035614f437c83b50d92358c1e180808b27168c2d08904872f018c6b4848f080235041cb87f30cfe133433e841b0fe2161c2c9878c8cfb1f94031802900321f8c1a383271ab10e5e03180611102162c2ce83250fde1fc41cb857d0fba1d143a385d90fea3c9c3d7867d0d3945b66d5806300be359c0b3849f09261fcc3f2868122d718f422d47df817a1f7a6d5c06300be32e429388459ad2119c6b34785908a02bc04e842900c605846a087851b554576320845e9bf70cf440d4dab80c6018468885a30b1e081c47c8d330c4a15f23c2c2d50f09238619e90b908bd211603181611a821e1402f8cb91b56359c0b18ce5005200646b28dfb0a36238433f84d122ba0d2c8a2884491c3018c6b281611a821e1402f8cb91b56359c0b18ce51bf6146c2d188e09b57119c24c849f037e23823c2c46300c6017c65c80ab013a1e146b384dd037e45ac6b28dab027a146c3f5516b88c6018c3c28d6709ba06fc26b805f197203f4057809d084a1d9c672813d0fd614043f4843709d60f3422f516589be137421a845ea2c7018c6718ce906de33928aec06322ab232c6ac83851ac938ce1b78d149bb3322c1b78c849b9334c41b78d36916f01b411f80bf0db505866e4816100c622dc64ed15f1a8122de6e48063116e0a6464e4ca18de6321a45bc1611b9222da64dc06300c219cc2bf48cb86f2455245bc3730532326a440c58b0b2e1fbc3f6881b8a7615622c0c50d0f061bb20b0cdd9116e16040b08381005200641a38457015e027402f8c8f103611ac6508425218a13342d188ca82c338cc6ec8161110132461028d8a9103457445b858107020ef41f7806100be01546508c8f192a0f3464f83110ace1ed439d874b073a13842728881192145761bc8580a12302ac04e816303693a26031805f0c8218ec24645819bb238cc0b080630b023272719ce3300c64572719ce33212222dc1c08c99005200641a383cd1a860ef4188805f1966018468583ef00aa159c3da873b0e960e742728e89199142466ec806308ae424464c4e339c66458c1c08d44a2c70de4719c0631dce018c7194edfa2c635041c58edea2c70dfc1b88d3e9d9b3b3474d500386fa0e246ac4dd980c6400c6ec8c9d06fa328a6ecd0030702018c1ca8dd8a007018c8b182992005458e14c806322c545861c683951e0d22de45b916500c645848015169815a02ac179516784ce08146555165916e018c8b091639a820df46a34de7803242b26edc2f31a9922de6ed8de705323522454c0ad013a09f2443c88711520ca445b4eeb8b6e08826f3cddb1bce0dd403182991dd5379e6f38dda9e130e04773416188ae05826f3c063004a00641c08f0922c63baa0b0c1611bcd458e22b81610229458614c8ddaa2bf0dcc69f515d9d5635028adc393072a3c3a6edd15b00c6376a8adc3811949456633484c70d01455e2b388e711f145561b98d5ca29314ec2ad48e78b16165c4735107815a027413a4eb58a7615723dec06f0f79372675a82990702018c2c0c0610412) (ReplayFast.packedGroup 6 0x19dc33a83688c9f18445d985db177118462ef85dd1759183e33a853b0af117b62cf85891761169e7af838122b5148e2d0859f17550e5e602832d17bd0d4e0e481e286a310dc276427b8a8e00da11fc3131e6d070618783bf073906fe0e78f7082c30be462e82f2815f03c47d040ad8a920ea42dd405f8c1e02d4308405584a607da014c04b010d006624b849d09462ff200bc27b0702005c02f8061195a0d4443c4017990e006440b81610e8a09ec00b813d119619f46ed40178032005c40b827b005201547448c9b0fde15642c187ec80ab148c26e40298032005c40b827b00521fcc26387e708d60dcc6b04029802e220400cc0ad002e205c3a2827b02c203f4057809d00c208fc1a9813f0b4e06fc00c802919b633a42b388f911ce0cf4212883b118e11ac428402980c219f468a85670ece20ec1cb88c6803300a400c805503820d2202ac13f0b4e158422880df01fa018c02f85ed091a04fc2d381bf01fa018402a84dd0df2336c67487f1079a106c63c8ce710a222a41f487b5032a33743a188b68bdb1584055809d0cda19d443881b500c2336c6748ce1079a064c1518ce71cda21422d3c02900320d2c2d3853b228a326c33f84da8b4f018441185671a2a19f466d41bf8cfe133426181bf08d6169c2cd88c28b4f02bc04e8061067a451421288c70ace3452291c905037d0d4e00b87d6847f08fc0b0813d102e005c1a987f30a2a13747448c9b0b161fba1a9c23f0a2a058409e8017102e09ec0148019037e11ac3f384c31d120d2c2ad8351852e1d1211fc161027a005c40b874504f600a400c87eb047e19fc26384cd0a46453a11fc161027a005c3f58187064a205c24780df04f600a400c87f3047e0d2c26d87e508c60474376878306a60d447bf83ef0a1a1ea427b843119550d4e3278653228a1fba1a8c017102e058409e87f3047e136c3f2802900320d2c192848f04f6018c0308f7f0f521e9c3b08f2706a21fd434d85d90afa158c3f7435180c6017c3379145091a446421687e909ee113211fc23f002e23f211fc017102e123c13d816101fa018c030802900320d1c1a490c5099a32848a787f308d611bc2be91450bb219b43fa81eb8d363ca47bf41c18a764292056c37904f5009e020905e802f09ec0b08745102e321c01381c106f2058c09d8029003207ac1a584cf09a2005c1a883531ada33a464580df015a08fc7ee8d36847f0fa4039823f0e160e5e2358d7686a704ec0b181eb005200641a584cf09a2005c1a880df0fe232243568c7886a3018468a87f118f5005e00c802906920ef41a5844901be018402080170fbe336a00bc07d003200a41a483bd015e027402a801719d210a41a8839719ba440c1a9439780c60184312857d22ad0d4611f824d19ba189467741eb82c604ec06f806100aa00a400c835100da01041cb8d6d1a2a33a41f48311030e02f400b83bd068e112426784d1020232e436e86e50d5607ac3d0439786a2058c09d848f00c6018402a8dab077a0cf41cb88a90c36189420d857d0de6005c62c8c5719ce33bc1f483110ace093445c88dd0bda13ec2d390df0a491bce03080630afa346c2b18822872f010406f80610de60e5c66d46f380fa015400b8cdd220608fc1a9c353031a064c6608ce1004a40421a9c055008201b406f83530d92020200bc04100da037c0c380bd002e1e121a8c1630276037c03083510fe2322463c8c7b0d5b01cc1f486f30d5a31fa379c0610fe231ec03188a90c4a159c2be882286a3058c6748351220e34da1a8c1871ada0fa403980611a2a04ec06f8055019208fc7d782a1054645a46a841c1804e321c40b813b02c209ec057809d005200640e08351068e0ed422484cf098a1f8c379808919151f8e13d87e3115611ac44e47e380c601842028407117e237c1aa88dd0def17c42be46f38082037c08086dd0dca221c6bb4351a20e1bca00bc6cb0d923ecc1a9811d012e0d4400b46f3804e0f4440b81c1190e09ec379806d06f2322a379c027102e0704643874502c61bcc4538ce88de7009c1e883bd102e0704643813b02c2037c13d80610de6322c63d8c7f07c61ab2379c187190e04ec0b080df04f6018402a8041017a1e3482f86c90fc60d4c68a823f1a6d07061e68daa804f321c40b874502c604ec0b080df04f602bc04e806100aa441c0e080270dee376c0c386f3084a0ef41e783731a1e34c4642823f01921e3436483528de704ec0b180271bb6037c28a84cf10060c3402286f3030e0ef41e7880f01260fbc82f8c8c901f018402a880f1a12005c63f480f830e037c03080c920be31ec356c6ad1919200e0c380611a1e34c46b0823f019211ac1f7873c8def09ec40b8c87004e441c3a281630276058406f806100aa1bdc40783e906e6343c6718d311a9608fc0c380c91005203e1b98d5a8def1bdc3a2470b830e032439e46f7859e45a2379c811064e203a356c19508d6032411f873c804f01b403880ad004e1bcc10f8c7c8383321c13d81c100da37620e0c27b190e379c8838dc9047e205c3a2816322c603240c3813b02c2037c02a83530dee01546ae830d008a1ab40e0829719fd0d4e37383530da51bde13d8c871bce441c6e4823f102e1d140b191630192061c09d816101be0dbc3f186f705fe352c6fc81aa8def08fc064818700aa009c0d786fb0dee3ecc038870b1a46)) (q (ReplayFast.packedGroup 6 0x2cf28c5c6730af546265f7896f09422e0a8c3c95d092625e28c2c31306d139be67b8e5d040a39ba5e8c39b17a1460e12a82faa2fb0cb48be51818cb61974563517f90861a725eacbd509ee13e45e34bd597ea13fc5ea517d86562dca20ec43108662fba20ac41d082a02da5f4c49b17d145ee339864704f7151413d51799fb600da8bbc33708bd45d621a845f00a20d248b9c03503c545c6028904ca2df04ec16b516d85f6098c12f857ca2d31c4439551678baa171c54546c78e661b1a3a9c4af092a25ca1e5c7530795376617385dd1bb1458e04c877f0a1945861698682950319ac7c74a7f94fe17142e585c71501303e2828507181d457e282850712e11e563ca85370b5d440e27a9102a0730ff467383ba8eeb1dd42d6406380c640e28adc035088d2f6e261903094b7296c5ed51578e120db28a7c2610ea143f687e8b77093a253287fd0ff1712125c4a94f299efe3ca434e514589662e0a8a0c0b3084944be21f8f32a25b03d409a512b8c9a440a894c66d0d45444e1398a3ea20f10fc62b5103834e35b66b68692a20310fc32350ff892612b44b950fd893212cc4b550ef8d061a1c33484d688e710cc2808472a1d3177446f4e33864e38ca43ec26d10f9437e0e3857e9ed30c9c7b44bc5887a3fda535cbc50bae17245354bc5978a172c52c50cd803e00d41a350c58a764332723c68b1c8d421e2c6908697ff2ffc44e5091894e12ac2578952a10f168c5be4abf8cae194c55f4f639ec6120a5ffc4a9095a2e825c2cbff09622e12567cacf094a2ada82fc4fb09ee309a59fd05f167d418e1368300a0bf12c45954abd957a12ac559489d93162574252896e8ff301d403d809b01521fe23e7d063113a1f3c82f5063a122421c83150c189ea2fd2848cbe717fa127c5bc5087892a12ac5c4507186ca15f2831cba10926305a82fcbef09322e0a7e9c6491fa540ee25a849b0962253a80bc43518ad403e80784a3096e2e22807c953093e25ca4bbc0b5201d25864bb839b12c130be346868b185d27c64f883da9f2f09441104c2d9f2e06aa530c31507691e1e28087871e35297e52f85c90b9617145304a7594ea30b42e58a7694eb17142e88a7495132a242e585c515192f8e5f185c90b96298a5f1ca8b0bae2f8a803c63d08a21a027fdc84d0d391e8628587a09fef15fc2bd8fe987fe0d92724c8df05ce21325efc43317bd391e344868d1861314e3468e3286131cac1844be186461562544cc530ba22a2a52fca5f17c2175c5444c47862a0ee252fc5cf0ba2297a46ec43511b929fe62385d10b9a29fa623cc470baa2a224cfca230baa267a71fce3f1c921a647234fe58866139a46ec4c311b93f8e2fe857d04a618a2566cacd16a20b9c61b4fdb8cea3e862a386469f33142c2828c169ee3287c27a8a149ebf10dc22c909d062a013c1a44f2b8ce6191a4cec5c70b962672755c9f909fa287a4faca1709fa27d2744c43700a2013422f4cc185ce3cd25f8c26d1e692f0e5f884f917851e462f28cc10f2243fa5e4cbf709f22f224ffc9fd09ea27fa739c431193710bc60843b799360eda736c5d3065a34c2507c4f709f6283a6fcc3f51bf12f5e27b84ff17ad3936028834a9c6710c46984df988360eda63ccddb18f11a6e283869a935b13ec4d64de78abe156c1a090709bb73fdc3174dd9909a237a6e4cffb0c5d36ae33a82c89adb1cc47f44d3785a6135c3404d318c9a444a691c6770256121a67fc41b0a5133be33286a099d3326c1da4ce7864244b2671c1db2291304e24a84a71825296e2e38a5a993702d40518c9a998314e42f285ac9973189c31482531943036413a4bdb97b617542e98a5e97b729fc2eb8bda94b7172c2e48a5a993709d464349f3868e15724f7c9f313de13f44ff49f389fe13ec4f94c8b80920222644c3f50a51321e1fa83fd0c5931fe1fa83b498fb19cc2bc4c7b86360fec1da4c7987fa186262cc2630c591c06380848a98af19bc3234c0587ea10a25efc50b09cd1486280852093e30eec1fa83dc920b01ec22c845b062a401a47ec21d0a5523e60d082f88f0f1dcc3c348e79fb63dfa46fc65d05ce1a7246ec6690905232e19183150ab1231e0eb81c90ab5230e06b8428917f44bc1dd48b98a76199c2bc48b78bba17945d74881895222023e7c49b09622dda3cbcf530c8d1e4e22086468e171c2c0b54305a0760c122d8c7970f2616c2308c61117691e563ca87cf0d3922b62ef90fe9157066405b4809894a129c5d54017802e2022454c25d0c51229e33286a4913b12942538491172522062528491129d21e624d896a90e306640dd4851885e421c3c948239fca1a7240bc47921d120460c58fe2804f02f40134807818e4502114c229100d203e0ca8e6c85db091c176474781c21d1a401c38122c105de0c881768feb095487e47f3818239323dbc0cb0f6d1ed602e87b48f5b05243d647a580721e920e0c3e103811fc60cd912a8fdf171c45642b98cde0ae23f6c1a3202d1a7e173869e8fd713ec86040838176020a3f4c2591e551f9e1db83b5086e0c5422f47e5869211623f1c25d016d1f7e0e381f48faf133434247a18cb61a6a380d0af0e0108de38882368f0b094c0fd46d18da200040078dcc8ecf071c0fc47458c8a0b22385c13720c605b237cc0d301151bce0e291288d5b13dc27f89f08d57036406a852e8cfb) (ReplayFast.packedGroup 6 0x2aaa922c6a500bd3c7633081e9240d3c361fb836a8e3b3c74171871c9087210c8514eb38a52035c2954ea99e1a3aa42b18eb29e1b159c2b28f0c9f9b18547e6861698a331442c685990b3e310a628cc51189616246224c518b0a165462852438b36312a6fecdfd016d490601e8068a2a345440a781431c0934a6694837d1a4948fe0fd81f7056a074291ec0e3023948ee0ea821e9ad313946a44d639ad213946b1523983aa3dca91bc31107d20d6291ac03900d148ce2e885cd149d48c604f80b3084d29861fa8a609b7305ec658c01d24610b7614082dc992f36e46588c96a46300cc1a449d1943224740d389d0a38327b44f0850513bd073e0e7825903e930e607891c0980330e460084a7188922b61fd831b06d921364568273109924964eb8a21034e2492835c37720d548be0748134a45b09840fd522b834604da644cc8909d548a6095816aa44f17e42bc52258a7646c48a452238a8a0d842bf52218ca21a247e9521f8c8213b290ec5430af517d62fa85bca43701446e251af859e46ba902c495240a412290cc4e51c253ed60cc807701ae3ed2042c3e900ba01cc0c686d30d92021290bc1d103f1476e01d80e1018605cc8ed8068a42b065423391b6a27b0fbc89e422387d20c441ab41d78446087c0eb85baa1ab00ec86a504b832a412a909c30d06e2112c1974db98292050c6dc52118a7a16f2907c5f30c5148362f985bca41716dc1da42a585020a92904ce9508d63a72903c28105c60a92902c7a924071d846fb5201a2ba15726fccdf91bc9201e2ba914c85db0f8c403418f831e0bb2507c13d240127fe50789fe96231a245884b258d122c923f8c0e90fe143d601a90f4907301cc41c4faf80b23eba900c187236d42fe1c3803f00d137360a1880706f63d643cd80130006373228fc51f217e3e028ffc4f90d5d47f60278f67022947ee33286a104c6229a8fcc66d0c1a1a8a8fbc2731e693da627f8f68a3eb013c1a3509f8cca134c84f51f381ae3f3a8f8c19d2081434e35086a504c6434a8f7c4cf08b53fe62ff8ff89b93372431351ed9ba6351c09f8e04a3d701d403d83daa1fb200c87e8d5ea3d304b41644f139e260e046bc51e79d1e465a158c2b10c8d479609182c89a4704ac69186452115478e31e863f01f5478629f833b0ab1477e2af855b0a7e0d1a629c4f718a532c60a4813d19614776321863b058d476e7d286bea3b315cc323492d85ca24b2118c53d222208c27ccd18f02c92b3e33a857e955f2abc5674c27833206025ffcf9917fe309a8d5d1ab16cd27ce2a089f2a20319dc88051d78506433a8eac5f7239218b28e9c21704692cce2c68b32a31b16345c64e35a31a12542558b2c9b87370c66f8e3519312c96347868b16491e1e27a878696231a343478b109cd70cec21c845e9b7b17c42de4da9a15e18aa3c9c6730f2508c68d38dbc845308a475b8da9046239aa6e2c07b1b894746747911aa39f13ec29251cd8136029c13a4bc58c7a2f128e5c57d23163d528ddc2510445446e21e911aa0e3462c83850af816a46ea411c823215d472612882570b79471e29e91490be243dc2de51c5a22241da8e1c251043d450604f9140a383067c09951bf80a215628ded19920c9140e5708502a377028c13a51b583920892608c19f01e204c25e8cc1117a230726e2c315006d321e18a8c87076536f683b853d232a27ce00f803513e5328e8da8dc51946050c6de51b980161d228dbc0df023946d68d98cbd029237b28d9c13d027e33aa190c32107652af616482c5034604ca557cabd09622aba8d8d1a5225f465c8974ecd9d9a351a8d7c12b1f12422c8d6c25f03ed224e2358892a3572ca41718adca3530b9418151a78a7a41dc2e081c923294696141911aa3470e9c1ea47c18f820b0a87ec3731acd326e20e8c9b17e92abe5578ab3094e2ada81dc6751d1e191a54fca9f21f939be143864695230b945484bb38b1a2eca0ffc1ff1cdd403e81d900ea34309b4119519f968e0b94581519d8592466e07a8646a333028404f82f8a32f19dc3c951958b8217dc10f5193949a129c5244287850a0a1c01b4e8f85123a3a804c04b2011457e52b8a7d094a29b223ec47d08ee191a570c0a1014618620ffc1ff15c13a3e14580369a7734ec74782111a3134ee10382091a75453613081f6a28b45144a684b516f1451625784a712a53ca63288f2883d719440f550fd95d60bac5564bff8a0e304244ecbff113a45145fe41ff841607fc685508f8cee11041458646970b453487e8b849f1319dc7c44b3f8c8a0b12411c4df211e135216fc2e510460b7a54ac2e505ce2a52567cacf15812cbe5978b37168e12945aa4b2f967e12ac2538b2ea29b2efc60584a5188143f625584a7174525f617282da927f0b8c49f4973a2be25f428589729103220487e497b930614044bd4ae19d0e453469646d180ba1b42551cae105d62a8a54fc2e705ca2a7a8c8c0ed01de191a8c0c6512301463e0ce82f8967b2cf474382091a5946262f68baf0b1a2eea5ebc12f09192cf610389458422342a4a1c943231212b4249894492872cf459584a112852f265eb8bc8a313250424b8b2ca30f110c1da4beb84a209e25c7d189230e12b424b8b92925324a425584af124d24a652484b7125125ae25584b712d52dfe5bf84ab092a2e3a5bfcb7f093e2faa8c6cb2b093e)))) (q (q (q (ReplayFast.packedGroup 6 0x5d6686820319f1010e0b888d30ace161405380a5005a23cc43382f910fe0b940fb8d0c800b05c4469827d0912159c002804311ea029c05282fd02e9010e03d80790b7d001647f88530cba029c01681fd00ba02a4052807b00ea01ac03c80770bb218642d2804307d20bf4441886905ce237c8bf8c83199634843e98185017a091439886d320c60012244c0a7005a07f4052807900ee341c66182fd1a1a11be16c885d10820b9c437427d84fa159c474427d814e00b40fe827d02a632b213ec0a7005a07f434a8d1900ee330c0c6807b1a260c441f4802f003611ac27285130efa1dec7dd874b06ae0e741b983bd0692343a0bbc07b00f217020bac153014e00b40fe80a900f2169430c817502ee09f42b3885311fe0bac434427d9a0e16ac68d41779a4216ac6ab4175814e00b40fe807b1a9e32ec6898ea90546214a0b8c0a7014a09f40b881750cea0bf20bac175022e05c413e856111a6029c052807b02ee11bc2bc86410a86123417e82a10912138c6b8846b1192165446244e380ee138c2d58d7d11da335a271c07900ee4a24662448991d61654480446f84fa12240bbc4f102ea045c0b882e104fa234c05380a50e0a190424682fd1f1e150c2b0807b00ea01ac03c80771212235c48188cd08d211bc2358d71191a335469583e9062216ac1cd818d09c635f4457856d10023464471824502ee147a382c57f02e209f438244f184fa05c403d807709e218f4320857f0e0b4a0c341871a891302a4053807b00f241b21bec435098212220bac17104fa01ec03c807702ea33146938caf1a561394382417582ea09f40b880a506fa45b403d82af1a850df613e81710e0a234c052802b06fa0e6c3a081390cea0abc15e8acf0a861a0c48147418e821c16052916d00f601dc33a82af057a2b3c32084f30d06235a1bec8d306220fa40b8827d0ac20294015837d0e0a0e743a68fbb0dfe0d741ac846306e604e415082bd0de6343a382c31107d21584052802b00ee1d0409c874f0e0a1d0c1ac8373199a13946b0474186220fa42b080a7014a01dc231874106b90df646981710ac20df4270817104fa158446980a7014a00bc00d807706921ed43a0c7410d621d3c17e47b586220fa42b080a9014e0294015835d08c604e433a82af057a15f47e6880111aa35223a7c2a1057a1bcc66184e51a310df618883e9014a00bc015801b073a1d347dd86ff06ba0d64231837d027204cc1a582a1057a1c1c3798d1709a2235a0bac56111a601ec017801b00ee329c65f8cbb09ca0fbc0c8831102ea0e743a6874f1f763ea41ae8359226a11941b98c8f197a32dc3bfc457069505d603d8cbb00ea31d4017801b0efd05c613e88d300f601d4017801b00f201dc38d884f02a623bc6f18171194e31d46578cbf197613941f7831102ea0e743bfc3bd07860d2465b417589ca0b643a78fa902e905de02e80c1136905c6333884f02a623bc2b0807900ee05dc66a8d2b05b2091c0b8807b1ae20c441f4807719aa01d4646805d014a026c017801b06ba0d6423483731e2635841a4834b077a3db42688457194a01040de87bd19d905de333856100f600bc00d807900ee0fbc235817719a2349c16c877f06ba0c346ad834b0e0e3db446e88bc8eff01dc03d8cd102e31cec7d2817082ef158403a80770f6a1cec7d2877f198e31dc16c80e302ed1dfe3da873f0efe3d6423583ef032601e403b8cc501c61394898901905d6144a663c5610f6a3eec1f7819300ba02a4053806b00ee091c4768fbf017e03046638cd31c3a15f43128fcc91df158403d80771a9e332c65a8d5511db063407184e50f6a1cec7d28172909f199c7c7471b91de166c452427d9a221c6c053809b1ad2452c168827d1f5623b443f884f10ce09cc1718d2e9f5716542cd88a29ad33eac4774d119a2201ec6a180771992452c3fe8d6911ad34469438d10a03301e403b8cc5195e34ac3da901902ed4a26071880f1a554a1e1689257814e02941794d1191de34442fc8fab8b2a241a688c0a7005a3eac2be4cfb8cda150c92b48d391a633ec688528585b23532941c0a7014a0ab417e4d63814e029417c4d1180ee333c03d8d6299f7199c34182d1014e00b40fa8d110036080c0f18cfa91a723a4940858511a6029c01681f71a2207a4168884ea50316144774d6389de358c46b48d3a2961a0c05480a7005a234c335861903fa35ae6b585651a2123a6474859b113d49fe85986f107b13e8619e915d20fd27063368fa09377270427d89baa4fb110c275527b941213ec50f527989f628028d4c07900f6416a8bfc2e522fe46a293bc2630b7949d606f819502391dae39c876aa037406c111527387a63ab2938c0c7217d49be0d8852aa4273fe47dc4531884214c2404cb9d10122dea298c1b30a612636022921292f725cc4bd898ca4db19d4166526b8cba1a241758532a4d3150c2de52678be633ba932d22d0f0a18a2931c54324c3180c2de525f85c649763478f34a4b7097c3a8525985e204ca92bc6030af1413e00f904ea4ab0cf422c51e7a3ce00da929c43720e9494621e8320854b07a4152524f886a19dc0958488a49b20ec260924b809e11627bbcdf7085e3dda924c2eb05020b6a3e4c4330f9136f62a18dbc81df03ac07784eca48f106c1ea4b618be238ba59fced50ace3a42574c63d167d2aae5b08ae905d6) (ReplayFast.packedGroup 6 0x1b6c39287270daa17bc2b081fb221e0a840c78d888dab02cc04f80b10c363d1c6c586212046365a368c00f1b120d742b0910e815731cc6c780ab1b3a083c6c286d51b261b446cd424981c631ca055cc730156038e1088d8a815731cc06180e31b02366c1f982491b1e060c05880ab014a015c1078d851b1a071c3ef86d1221a0a8415a82a91b2615bc32380f911de36447ff8f9b23721af236ac0b10aea4422368c0c30306027c058838108d60fbc3688dcd049e09046cb8d9d1b4e362a071c24918e6038c6c983f115921b52071cc7301c62b260e38aa881c7038c1248c730daa0f9c1f68d971b2a2aa418d8183016602c4055800518e61f7c1508f9b1b22014479f8dc51d1e15bc8cb83648dab038c037818301621b52124cc730492090c6c48d8b21ee2aa2561c2a103e92aae6cb80d90416362a1b6c3ff06d92aa61078d84953b09041278a9c954f08f41248a9d9b16367406c83f920292a6e0fa803102692a661078d851b1a0acc7c84a9181aa319a458c0610576191c7fa80f51e3e111a37fc56104b236241298d8b04c2367402c823b22161e0437f861f0bdd1bfe34c8d9a8023064c02c82a3001a3efc7e586ff002207b2006c00b001a22c2530c1ed0dd644c2523cd9d07e6366a4fdc20f18e526d6079919a929303646cb893f87ca366a49acd8d1f5a3612497c17b1b0124b603882471f7d241e0ab8d8c82b7056c6c649018412361a47fc2b311f708146c348f78e123cda47ac31b1e6d23ce6c682b31b0d23be7fa90d091db36341598d7e91d70334311841291d30acc6c648d78412083c6c387df1b09235609382c691a70ab46c648c9840a31ca462c3cd14c123060789010917b443c6c448b584163612459d013016d22be4578d5f06f63c2a457c36f06ea35d243dc68b10f5227644e9145212212dc258896c85ff0bfc71c48a596820b9458048a395562c841718ad891432b5c5ad82e3163d227e44f8aa905d62b9a44fc2e705ca2a6a244caab05ce122223cc47908ea191a44dc853127e2522429c8531269225e7228cdf028e37aa447ca9f2355222655382eb15c9220e0a3814d029e36d2094c12902d121fe0978677090d21ee346868f161521d643a8ddd0786365a43ac3c5077e3652437c143023d21a61ff88070aea00d41b64397872e3112433c69916e92186063839108264014034485f8be2487242ec01306ad216642c8209040633da42cce5d041e342a429c92d125d212e10182091a09210641888379c4e082466c4831841e080c66d481f85ca0b9c54c48198cb245fa3a0c25304e91c6e14b80858e82021438d8741010a33d23eac1f705991ed63da89fb095a27723dac4a1092e276a3bdc2e715211dd65618b0505c62d223a7cb0715920b8c5a64741841a083c1018d088e37081c6784713a3921b4e2fb862889fb278427e89d88d67174c52345a58cd64582196c32d13b112261728a9c88df0a5c7e143e9a2220d1216ccd7707023c42002c2d9000a168c42f42d9800a0b642d1887485b31acc00282d9091216948d4846f0c92168c13683e90da62282382c2e524b91b4e34685cb0d261c4c8e98ce3113d1ace00285a3106d16962c680048b2710d47954489800a166400285a311350b6624482d90009147e1679080845f0a04171822e88df00143fe846e8937126c24a84a71181126e459849b1169144e320863d244d13c62178495089d138e138871c8913167c002446f8b46223a1f4c4f909ea2224400889685fb0cf48f542d98b46228a0b8c17110d508662628111210505ce1cd85c90eea139a002c82d000a00bc015801b005a44ec04d80a7150209d43338681014e0294179802d03ea05cc054802f000a0d9403d807708ea229c2798d3b103e2064282883082e70014054802f02e645641b24173800a05cc10c883d100222bc03c8dbd120621ac10b87fd11ae0e6c16c886b110a029c052807b00f2242417c82e51d810b66054802f0bf23ee41b24219920e16844524173800a00bc00d802d005644ea05fc63f0c8615e203ac5d121e501ae10b871c80470e042c94005800a20b454080a5014e008c17988a6804701ec03b84ef00460294054809b014e37f410480bf05f601ec03c807700d638447418e8109ca218443d82e3109501ae01180a50152026c0538dfd041202fc0a9807705f6378c02b807b00ea01ac0b98e191c2e36846f08e1507d60e0405d846b048e1acc1114173814e029417d8209004602a404d8dfd00f611bc7518ea109ca0e0444740bf814e029417d807900ee3a14753846f1c3502161048211041e396a002c005010a47348d480791502240c435883d042e34741368884810b473492b8005235201ec03a806b00f201dc16c87d510b2240c442815310d6138c1718ccb1a42320c6a78d2f196a086410b80bf07d20634071808501320e6c7d4817285b30014053802d09120bf40fe888310ba138c2b382d91a1912264538005235202a405382fd0c32122431484f08913029c00291a90152186401681fd091235aa278c0a70152186447b88ff10a623d42ee82e71aad0bf605382fc89c701e403b8d25250a333a244c56709110bf629d86670afe1f7c8a4422980ea01e41144171842e20f2021c2d50d0d0016021800502e20bf413e928085b301e403b8d0705b2330a17ec8fb04fb0b448a54043800a05c40218a8111f5)) (q (ReplayFast.packedGroup 6 0x6fc0fe85b9057e191a012c03100a900460068d870062363c0088025018a362c1298055813215840fb40259b1e015408d8d9301ba0db46bf801120961bb43a18fb3001a361c0ca846b002a360407b8059012e00c47e5892d001e36241ae82590ac200940fe8d9d058e422c338869911a1015608d8d9301ba0db46bf801120961bb43a18fb3001a361c0ca846b00b2025c02a8fcb125a1b4202ac0151b0203e40628d8b04a648fc2b08098802300346c38b211b160314150836d1afe065401881f90dfe07d2006c36d1afe003415180111b1d00364648d8b0236364c0c18d9d0ad207b41b68d7f032a11ac04b80dd013200347e540118022360c4648d8b0236364c0c18d9d0ad207b400a8d8106da35fc04b80dd00ca0a846c690c705f63624677807100aa030c6394055832a11ac8b7873c802323246c5811b1b26060c6ce856903da0db46bf819508d6025c0328055011a003400882a106b101564648d8b0236364c0c18d9d0ad207b41b68d7f00ca071402a809883db046c6c9836d1afe037412882551b12363c15186eb2095071608d8d931192362c1b68d7f032a11ac04b80dd00ca0adc39e41839192362c1b68d7f032a046c6c9846b012e037403282570aee00947e5805585421ac2012c03100e201cc36a8d88802b015400a8d9d06da35fc037811b1b26025c012802b00ca095c2bb8183016e035406c8c731b06365c0a183e31126366a0c1c0151b3a0db46bf818d00de046c6c98059012e0f7c1fe83f90db636546cd8d970e860c442358b0506ad01566c580551192361a00ac0551b0e0db46bf8183038a362c062801518e60a8c3c08d8e838b060c08d8d9300aa361c1b68d7f04a209546c48d8f038a0a8c1268d9a8307046c6c980551b0e15a41b68d7f00ca060c0f680990d630a8c1acc2f31b1d07b61b68d7f00aa361c00a82a31b1e060c52340158236364c1f8836d1afe063404b806f00b21b6c3a186d90d6201546c3856901ba3ebc0f6801506b2019c63941838236364c1f880551b0e15a41b68d7f031a01bc04b80dd0542060c04cc11b1b260db46bf80dd004a00ac03280b9153602dc6cb83f51b36203c6ca40558062026437980c500aa362a379c099163e00c458586f2963f046c6c98b0787de366a379c11b1b260db46bf806f031a037404b81839f9611ac6cd409982de046c6c9836d004a00ac03286f304c202641ef83e3030602da04cc36d023605bc37982610aee35fc0c6806f1b26016404b80dd01323d6458f904b1b351bce8f180bf0af2190407d411b86da35fc08d86f31b0e0a8c6c78c73054201943c082f2948f0194179478184aa3242379cc7302360a840188fd901c517be0a18d8282370db46bf809701ba00cc08d83df07f60fdc6cd8d951b2e06540398a9b1f96118c1b4811b1b360db46bf83df032a0fdc6cb8a9b01ba025c1fd8d9500e63f2c02c86db0eba1b643c083ff1b3a158463983930c3a104c28385ee823731cc07186f31b2e00940158065023603645738a468de7366c54d803306ce15841b2844108c60db46bf809701ba06541f28fcb00de00346c08d8701ee091208dc36d1afe0374019811b04a609541288d871b1e36241b2836708c6158489386eb8dd61bca08dc36d1afe025c06e80250056019405b879d017203546cb8c731b06050c0c3811b1f5e3d6400086c3160d2c861298b1f80622b0a585c2a103f10db61b68a611b16094c4694a61842231ca4fdc5b30b690db61b688d39592361a2dac4ed077515de012802b00ca02e454d80b707f2365a1b6c8e9161509162b785770c8d025e11d8031048a025c0fa41839b2e0364124409786da36740c18d9313f6091404b80dd00560194150828b0b6a158455380f51afe366c825880f0dda36543a185b7031e36241bc8a611b2d16d6122823b006207da1b6c245047600c40fa824f11a6363a0c1c245163e060c14589fb048a00cc12782471b3a36242ba85b5232e0db2469c8d304892c7e122823b161700c40fa412182423d6c1114b0586f631ca580c80f1afd27ee122823b006208846c482471b1e24d64fd8934954f15b48ec42459b0e092c6c782451b1200c47b94a61954e09146c348bd8d4218ec2dd47998cea07c42bd424d849a11ac2b48a6087db0f9c1f883ed1b2e364c6ca807b0f39002e0c980591536050c5828b0b0d7a1b0439c86e510de046c231800b00262c046ce88691b260f8c3cc892d0ac222f2585ca9b160f0e4c0344b058326016454d8001000e000c01e811b1b0a1bb47d9910d0e8615843cc8d930aea3674580c3e7049e3efa573c2571f9d2b96061814f00d12b660ac8fc895af1d742074ac9841231ca54dc0c718e51c9e2b38d868e4b0dbc834406598e6019448046d59dd63652062c0c518e5060e4698d8e815743dc6c4406598e601946bf80b11b1a2aa415987de80cb02c40c182a118e602ac032814300ce36746c18aa90332071c88490d91b36201c2b08d93209611ac1f786ed0e860d6a0c1c0b103ea071c5548c72815731cc058820f042236146c68d8b0fbe0acc1568d7f01563de46c140658306360c0cd90f100ca36320c1c14f1b1a3664032c13b0bb202c41048d8700ca35fc15981f503f62a6c0e9847b18f901960a18d83022e43c402c80650305063e235835a830706746c7824f1b361a641f981991b0201bc0c180b10132) (ReplayFast.packedGroup 6 0x12544a74881910243fc5bc896d09422f9a469c52713451dfe027877e890b34d424248d18a763caa464c2c70592097c08d48b59c5a37d40a18d0a913718f422990b0912f0a0c8d8441187c6104244ac0970af5224e650862690f31a5c2e0487587c63732433c1870355214e0a491da81b714f40718055222e072402480da909719b430586a0906f1c241b24831803e00c408a405b8142016a407c031006a43346f3834a8f93013c82e47c5809641723b5c3ef0a3211941ab876b09711f0e33686a48e77410435240938e761afc1ab809300d11e160d190e08f030b8c1758b388ea70fd41d9472781c243522d7c3eb21c516a604d80a503750b6e2d785a905b51bfe14191d722f11bce0758c268dd7011c04446d98e120da236ad0590d051b4622284431e651ac649281b91c891aae54a8aa48bef2ffc62040ad806a087c112825d015908561d582148bdf00c400e81e286470c8c1dc45b99096346c1078e688ae715cc41b85770a36398a2bbce670412340a2b9c831041e080c68c851b1a2914c62f986a28a3b2d846de8f43227d14462fb9066896b19040f083430ab90cfe19f845e89530a0c167810d053d0fb614182cf20f10f5e1ae81f305060b3c83c84c924de0be21e5c54506c215e21b6c04d02d10d7614182cf1f110d66141922485f70f741ec83150775006600c82fb095e12d45f342fb8032305c00c84a917dd0afe2808c20856f30946078c34854719d4163426384c6262c4b7849112f1051e8f681471b7605346594147828e050464c426384c61d4c4b64263894e21e212cc63d0c8a0b1a126c0b103ed09266bc8d7b0d32354a100c8af070e359a0fec4f90b920e6c1e587c880c3404c29880b6807b018401e41eda2a2225a0f3c43524a9071626290828327085c924418385ce418a0adc2e11e51047e26e845a81c70eac2e040db810e0284069842b044102ae82f90c117f902661ea87c307b5025e321863b058902361f281970e91019613190fa801f214c44d82e705d624da006c0cb1f3d002e1e88eac8007234c0068d830016000c04d8c7300ca24d46c78241153a362c6cb8097001d003600180d50491002e00588d3000631cc0068d85127e2aaa006c1c70006028463981f701c6000c050806501b20fb46cb8d9d07c615d46c9400b9592361c49a8c73120200346c5800b001f31cc7c88aa8801b002c639820b040a00346c281c71b0d003600180a118e608140fa8d868017363c5648d87001601bc6c0800d00ca05ea005c2a1001635fc0c98003017231cc02b8fbf1f66023400780e2811b002c6bf800318e6003403290eb1b061f14497403d838e23ba007c00318e6035401e400b8132361c00580db011a000c00780d51b0602e46398057040236146c682af1b1e0624125874900e202aa06dc0031292003a04ec51b0a210266474800b801e002c0018c7301b6361c04c86730139036e001800f01aa360c00580db1b26366c0c580d91b2e0f9423d8d990a3a31cc1c886ab011a02e402b8ab3112a079c3a440db811a1ce4001800f01b2365c005846318e60dec1f1856706b5027604687390006003c06c8d970016118c0508c73013215843a8847f1b262524872408d8006003c0058c731592361c04c8673011a366423b81d11fb22b24479408d8016000c639800f1592361c04c86730d7a03546c180d91b2e02e404e809b001a0e440a7808d217e36146c88f91038e0aec477400f98e6362c47d800d00ca003c4748130801f002c0958d8b000602840078c7280170034032813302b6003403281390266000c639800b1b2e43ac06c816d11fe362a005c00d00ca04e4099800318e6036c6c580d51b0605b4005890081b7100400680650266000c133890701b503160ac813280c70a3c477400394c2000c6c5403d812e360a001c0030ac200f2012c25700c5000e639800300c22402001c00518e6003403280030412083c6c38d851b1a40547c881c7056a0acc7d683df055200944778d91071a060c6c98d390276031408f41839b22363c6ce83fb07ee366c35483d710ea219a08fc15d1b05046e0e881f6800700140328257016e000c01ecc730412083c6c3910d1b09000e03280050022365c63983fd1b2a0ffc6c9900b0e861b146cd839315362b246c3857300062a640348d7f027605742f7400398e60034001803f007a36446c28f91038e23bc15082bb160103e61f1836f207d03160a188ec81331e1406a8d8301b2365c04bcd8d00170a8415982ad1afe002c6c7408d807a2b946c1820b01aa362a02ac53d0ab9009600280c51b162a6c6cb8065011a1e746c980c31b0635fc04b802508d236640b18d8c804b366c02a8d7f000a03146c58a9b1b2e0194046879d1b260e04049808f013200940c780610e4d026639f8f59023e0a8446b409780aa35fc00280c51b162a6c6cb8065011a1e746c983810186360c7e48d9b091611ac4a740558186360c54d8d9700ca0152046cc73018a362c129890080ab04ec7e490f0804b019405c8a9b1b2e00140628d8b15ce36743ce80b71b260fd401283111b2900961c090ca802b062c882401181b22b9a007c7df1169003608d8d93160e366c018800d1b0e004412f8ac3001a361c008825f06da35fc0ca811b1b2611ac00a8d8101f203dc04b80dd0062412c3768743004a3f2c0388073001e36246ca835d0ac2))) (q (q (ReplayFast.packedGroup 6 0x5c56147f5802e1fd26dac0171d61369e00b8f32816f005c05b4037802e00da6d0c0171e3d367600b8f229b03005c33284c71b012da64f18b69224216144f24d9b89da461c2774d998bae293a298c9e3042b16644f541d78be60eac10a8e0703ae18ec12d85309b2f19c46bc46b38baa1aca5b8c5d30b8e2dc2450c66f1141365681486a09b2717cc35085b31fc218f4338920d218e13b26c8c3ab09dd3316157922a96d336444f449d993b233145b44d918b2a278a6c7c1a712a9322627d89e0925b35e4496863d1911276627f89d89b1b0a0c41b46398a7218e26c5c5d50b8e294a6c4c4f713bd361e02590249b0b17342ea8a549b0717cc45e48298062456a190c63d10520c826c0ccf11f7135fe304821e97572e0c8be8baa8b67190431d84eb0b661a826bdc665099a35e234bc0170d2d35e600b87fd19e21a82659c1b30a5925764ae8cb29203180c88f46b78d1e26da215c9010855149635b85249aef0cdc22c4d7381b240526b8c0e9026526d64da81329ad70c341974d69885e24d26b3cf6d099a45aa6b2d085211935861f183569ab71a348ff4d119a223832047c08f00d135660c581aa9a2f381c32090748417082c68b4d579a22382a622c1111ef915fe2bf8c450b362ec22bfc58f0b0a2eaa05fc6430c7e19142bf914f017d2bfe2dd85c104ba48ea576caed0b2e2bfa6a7c1f91a8715040e3855a9a770bc473046238c3a188c76848ab80ee22aa291cd2b0b32148c2d18ba89a5734ac9218bba9a5716542914d2787f649447aa4d25a2920d2a690c2bb0256340c4584ccb8a36332a68eca2f142a142c50643f187e20d6a090c46b0241346e325864d1805345678f845e84c744048f340198032098a688cd1108d6119c77d4d119dfa11a47804d0f8cea341a686d1ad229a44ca684c17d01f5341e14190009a07191c2228443006d2e1e56d8b6505c62c9a46bc641170d0f9e1f386210825181629e860511ad33d622a8f528bb713e429c85db02e533c6352852b01ae14a2169c2d30cd613443424ce381660eca66dc4210c59336604f80a102c21a9a626c6890d1e2ca261dcbfb187a307c2488c08983330ec60c85071899335e26e8f5e99ab1fa438182c499a70ff49054cd19ea2462a667c06f1fe1333623385b699970f8406580152069271605080b52185269604f80b308511ba637489a51389331e28285011729293625584a71499331627f89da890f10f42434cc384b649da65fca0909fe27e265ecf170c3e3b3a158ce8f056132de7ad85b692bb118c8078ba1093a257265ac41b0c5e0f6406880289967403c4bc8b930966305a657c46508ce3822656c63f0c8615ea014c3d900520f52653d1671506172c6244c9187fa44da646c6710d49320e1d58e2e98ef4954320907e88e31264219850108e11bd617186f51e39079e26181e698eb19bc18990ed06cd31ce189845895fb1dec57e4c598b1a2792620c66f0d4a47c42954145828a323a612c2f904aa3162610c3f70a512f9e1398a2c97af190c320812d01f52f161098dbc966316642d18b30972f452429d833b232220ca4ebc52b02ae066c5c746058c0a38ba4d9c25904be1d12374c6e9134b26cc4eb82eb13492e3e75981b50a55289e4f68597144d23f626088fd10752e1e07d827a93670b9417189b2849742ec33786a50ad6092a4e6c98705ca26ea4e4c64311911c363868f7502f5121621e8484930f272427d89cc930b26142e3898696f3487c2ae4b49883618ba2b5c43d1f7242ec5a4856b09d60ff469a88172119121624284ea8ad710f485d866f0ad52dde12282c88497068439d42478496091c73f4b7592262d6e4e381a713c1121621e848521752d366d684ea969310f485d866f0d4a315c59cc1a10e19228688c8d352175227e44f88a091fb23f485d4b218be63ee2437d1810cc62b723c3c40507361e1a421c501080a07f2087cbff186d0426084810f006d035e06b884290a70614429418f87de063a0c3c18710dd1a6e32d869a874f0e9c93e4aa98c822aa23e0c0d90f811c961f187248f0b0af43c243cb8ce60f2a2f4c0d90bd12b660cd8ad8818b066c0624b1f817648d2585c4c5249d2c1e12a918e960b19cc911414182824852580c46522792b9e3379012959310d49264ac3805e43d2559c283225d2aae145919c8f2b171c3ca4aa988862f12552c14123652a7633b8bd6893f127c5c7428985123f6a54dc3f711a52a665c38b9b0a0e2e5a2c0c581236d1f8e7aa823f07b10ffe2dd85c107fe1f8a457c0cf1d5920ce0268f868b6f063491e422784ba16dc1134811828a20423a2c63d0e890e0e0cb86991065080610088af06fe0ddc1b88d5c8403080454c838b0706359254ccf0507223562100c2011e0d0c1e1838ee694c318ec32186d8948f097c0fd43058d1e0c124b6c66909861a024b5c2e3126d02be33490bb114e02bc88c42a58cc20a924a4c667117240cc8a482610fbd24fe0f881d8926f0a043e349358c9a4152421c3f900c91a7e421869e84030804787492f886e3a24826492d9d66109c29449258b122792483c34512030d2c02583d88f830fe46b941318f8204c247fc0e709dd23ee3018e2e91e719c41629259059123b6325864d16f523a61d584eb088a04540278047222d235e2e085bb04ba185a24fc8d7093e25aa46bc8d7094612bc5bb48d7929a) (ReplayFast.packedGroup 6 0x3b4215ed0210fca0af20adc2490cf60df428e84db14723b9c2fe85fb0bb20b3c8908a27050619d400283ed02b60b1a1f6c12702b20fb251cc2491dce1e6633a8cb906911476124837d1dce2cc467f83450a3a3b9c2fd85d92242289c33a8f2905ca363487e87988a3b3b9c29484190cea092467f834506fa44845138689209236342bc90fd0c82150c2a28a3915de33fc275851c94733c4c5b88ba6925326f428589be9047296c6ad8af30b362c2215ec6750af20af421c8c728fcb19042a28f070fc91f1651385a305b91e662cc8af687db02dc210852c87af0f543e283d886fb168c2cc8b8b092a2dea1a4c57d0af6151415ecf370c4d092612482bd06922c2c2ba835c86933b9c15e85f9144e17641418249086a0df459886751e520b84172892909820d242ba8bc909190d2677385f1050610d433a8649000a0b3409691a50dfe044c19f8a5b1b5a40b42d18a38857b09247738799098a0a0c21a86752242289c15e83490566121c8d243499662092477383cb06921e64262837d144e41243d98731050615f423d926d05c21d1418142bd9dce09241e5834907ae10d433a83ed0f8e123415e81b90e8a38fa3e3c56f08f10fb6122848287af19d465683d7059204b47874349959213047d3902106910926124837d1dce001489082830f8e17f441181f10aea15b41318b9d02560b3c1f6810d1f312e7633d84df09160acc44ac1b90e8a3912411cee70bb20a0c8908a270cf63ca4170926d1dfa208a3e3cee719723b9c8908a2704920df433d835d09be33440dc87451cb2395c34c8e45055e393a3a2cb310b32168c6c78b9c84930a0c3a28ee7049217c433a88950aea15b488d8bc9091a10fc81c87c7083636a648392468f8f0a0c44a82490ada446c77385f122420df43e34bc9850611dc553489585063b9c124912106fa19d444a82cd0bb20b847948a26912b1d142648ee7049217c4890837d025e11ec567889502bb2d240ae9098912b36b416587c79c8e296c3e3474584920a0c7738745112a0acc473c5750915225677385fb0bfa19d40028eb3016e04bc16680650a551f1e28e88e684930a0c7738249099219d433d87c703e62254264812f13fa2bf620c8da893fb001405b84210c5605742964895890e2bf23e3c249050619d42be847b059a1f1c44a48e7a092289a44ac005112a41bc7ce879d0a5922563148ee68f8f3c44773451d8cf619243d487ab0a3a3d846ad89fc8a3b1ab43c544878c8215bc24643d78cea15f4656847b0591092633a80051dce44841be8eb30a5210641eb80b7025e121c7738cff0cea147429484191d66001405b8b310a5606940ce8a5b0492488451343d79dce44841eb80b1171d09265e4865104920844473437d891e0df43e38895050624a621a86750ae2120a44ac37d0f8e123c3ccc3cb000a2254841810b04f61e6401b4895886a3c1a1bec48f0cea3b9c67f88951e0a1514582836106fa0aec2c948959dce44841eb8ee7091e33fc44a85f10b4617f42fd8b310cea001475980b7025e121c4944f1396e217245b64895891e3b9c67f83cb1e0a2252788c2550c513c165648f04912b3b9c89083d71dce168c247852908323acc67f8b310cea001444a81f3016e04bc243851d12531adc24786490a5606944948a5b154235b244ac48f112a334424789d69e1f10d4002918b04f63c1e925845a8f8f19ec2d187c68e8b17f42fd80051d6602dc097887f091615d43a248959dce123c002918b0afa19041b1887f0a52108405b889516791e263c491ce95df40841da48a5914a165c577493b9272165c49d4f0586923e9a77ec64108fe2b3a411c57110453bae0d980649dcf19ec2914ed1821600da767c26d1fcd3b0655491d69d6319042bd48958cea095412b88949d530a2c8f24ea783e22b3a6c4c0e905912aae5558abc9b0b37343234c89a4f2285a63ec43f1c312ea60758114971332244ed4afd89b611e463e4adfa1423ff2404c4c11f4d1f1e2cc880885bb2a64282850b171105be14082eb0f8e1c5c38f82dd02de0d4255cc1cf23952a866c489da8f0336149198ba88ef71dec550877b0f022b7a3bdcafd05c61dec55c41d583aa089251cc6b715ea28e4579910312713a8e0d083508b63085c2d84ba58b1a2e92747c59913c53a1692286a29d0710d470c49df89ea277a740cda108b533c667886a09cdf044428f4e699e6a09cc4f44e67a46214b2731c52d24621cea72dc0a11e9138e6353819d02c1389e0cd81369c3b028c05981b48f5f1ebc0dd4e1b85de47e249bc2e3034e3e0c49b47039ebe40b236bc6d70e061aa2690c9b5059904860ca80df0241005e00b8d209a2b005c68a48ab802e22aa681c0171a05235e00b88d699e3005c6784263802e098a419c0171065042600b8108972f005c5cb42b1802e0ac21ffc01707fd035e00b80d690f3005c43c4359802e0d62368c0170da1203e00b880e84f7005c13d4e19802e45ea70bc0171cdd1bfe00b86fe80c3005c0304511802e144270ac0171f6d23be00b88ee80c7005c0314e11802e486a008c0170021019600b80649167005c4594e09802e40ea6fec017208937ae00b92129bcf005c8f94de3802e3ed26f0c0171ff1371600b8dc49567005c5594ddd802e474244bc017112d0a1e00b8286882b005c20a4dcd802e3a3a6ddc0171bcd241600b89049587)) (q (ReplayFast.packedGroup 6 0xb1252ec15b000a005c8908b7518ba27ec33d84db14ba0bc46f08eb315f12c260dc8ca295f3056c00b912116ea156c2a08af303722be44204b058b462cca57cc58d13a129ae3388e8493f7056c0028af910be2be400b89fb0bda00140ad8a6b15ce1564320853f06ce423257cca5d002e27ec0ad80050abe156c57c812d055e37f4027908095f3156c320855f18ea4232535c557112d297664680169397167c2c68b5c937f0bbc3009132896f0cec25b458b8b46162a458c5d10b9e29720aecb3b0bae290a00bc15d0bda057400b88b1137e056c29d8675000a47842ac8ff703e212da246cda1091926fe0ad8005086a130456485ed08b214ec19d8e08916322c40ae85ec91c3167c2d18bb515f2085c52a48b18b3e056c0ae83590a76156419286750ab6077c141800503c2340c2d18aa117022ef49028b9090ff14fc4704279813e09e204bc63b0c86190446480e9026602c40d1809690bf04b456145ed8b4619ec2f6858d175d208e2cf8bfa8d5b0b3c7548da68b17167c59a44b78a760d0c38144af9c3a14b2246c10923dd057600b815d1bb610fe3178f790a59057600b815b02ba2c2420c842123c2001433a881b229214ec0288b71016e208c218c435098221fa155c2ab1f790aee84385a3092a46320aec15b002e057458480051036452402882bb00660c5c37f42bb90364524028853b0cea00147fb8b0b1b9a07c48108b49196a340c2f885fb1f8a37e20aec15b002e0014246812b025e057421f815b002e1234095812f0576057421886270c5e2c2c29e85028863056c00b8005083610c421fc0210a7e225c8ef443182b6005c24682bb083607ac2c590cd15e60c940958aef161614f42ab8c7f059610fc257843104ce0212257c4b7095e22c2218d04924422cc43d98a6b08621cc44df8fe71395162e002815b025a15642af853f1b4d10fe4ec86ad0b162f0a15dc6770a76217c582843f0576191a246c15b002e00142468b8b0c5e189c5ce8f3d174a3f0c5be8ac2974b26dc6b24b9d8d9a140a5c5c41b0832421484683671e7e41ca246c67710be0d8421f848c90bf45245c5862f1f8a1eac40d80510cee14ec42f8005161637746f28cb4971714ec5b8867710be001420d8421210a2c2c05b836115392df629e908e894f129c24a8bca96eb0b3c2ad84a916e92dee6fe8558812f15040fb809696eb001409081231bf92dc633a85fd03e615ea598d04924421ea46558a6a96171564830855a802f005c584c5a318b10486321812095fb00142af855b068637f257bc0051bfa23bc2ac4af3a29a32e2577c58d0b46255a576c33d21724952090c63b02412b0e6d3853f112d28e62d189da944f00144fec55f067236ea470c54107d922c62c68b7c82430b2409082c68d6307842af4417800a478419e88e10ab215040844349883e105c05b41eb8b462eca090cd432359005e0ad80050cea206c8a4853b00a227ec45889fb0cf6056c40d91490692005c80784dd00a214ec33a82a107d20d1c8428f6706260454819860f218a176415482bb0d623ba47778d471ba638140f583810241005e028853b0cea001400b88b1a3c2208e4118ff6802f014429d8675000a43341a3908509aa0c4c81990c51e9e005c1548168869327ec33d815b10364524028853b0cea001419e833909aa1f3c7fb8dcd03e2340c86288b113fa06e41a48e570b462dd20ddc0a3016606ea4fec15b103645240288339000a19d429d89fb1fee07c401b8dcd0cf60cf426a91911a0622c4167816893f7056c1acc00506b127d629d8896939b04cc16349bd8ce20bc435249b7a042106c63c8cb4927717cc62e415b82b62292494c58d1801241601a802103c522962cc85a31749225684b8db906a1217e2fd83630af1208e0f887028fcb0a6416447c588a2191a3d5c5f10c4d0df62a3837c8f3310dc32347039b4238222cbd2030f9514765f48bf8894736f43f4885e888717bc22343499ea6328c4bd42bd888611141da81ad09dd09260108ac282b719d47738649000a0924141815b057a0d24088851f0bde24bc8908799144e2c443e285d90bfa17c471587cb09462a9c796803d087201244f88a5b0f1627d42cb84fc8693056c124900f0cf6137415e8ee72242289c1a485d903d61f1421b8351205a0a24226cf0712090d26773815b049219ec26e82bd0cea00141a481f303e2113428e837d0af1147605183f704ea18aa226c1f10cea00141be8d8d0af10df6320854507da116a15ec24902b60a0c51c8ee70bf217f433a85fb1b1a0af42518aa70bb210b41678a270cf613541be8b3120923ca477487a905ca22944e68761089a0dcc4db44a3859e0a0c33a82c50592068c17c42bd8492056c51c8ee70bf619d46c6837d0bb217e45138b3103d61f1479482e1057a0b9433d84d503721d1444a8e55056637b423589bc857b0a0c33a8acf15523b041668c3913f613ca0adc2830cea3b9c002815b057a044426791ef0a3e118467f843b209e23ba15ecee7057a17f42518b491ef24262251cb311dce4484513824902b60af42f884a3091e41242ec8f2905ca0b843d582830a3a30e49368aa7087610dc0bf451d8c920d444118aec894717643288cff0a561c0c0d2917f1276128c49481ea8947128c25b8af0857b056c7738249057a133c773867504920d240f98afd13fa3e7431443ed8226) (q (ReplayFast.packedGroup 6 0x16ea587c00f12f63c02471ce731269233630386a691770ec4816468d8d1a1a3c587449b893622ec471849111990ea61d485c08bef17442ea8c4a821f2ffc2fb810f0a02308a5f4d1e11b4d2f2e4a8895f0a0a254a492c92513d12f262d18bc29533115c8fe44ab80a22a621c7cc57220e12aa105c20b072a0e241c78d5c87ff14f41ff4803a1fa200c8014bc38b1e28a25d3c79318fa00da5d0d0b3227241da55cc5430b250e16019834a812f14ec04b420b84160e141c68d7493132eec5b984091741259e2f88b61157236f22a0c5410ab9258e4ad894b0812254a205c4270045101e2058989080e258a4aecf5521f241da2fac5f50765243e4878d0a923f3fa43154611814e442224cc49912b9183e30786108817101420589668933403c24c49159dbe2e72116cdf11be608b46cf45c39eaa3fa42e145bf8b7e15942b38eec8b7f3a542b18e9e86a716fc03c83530d2e2cec8e2490f9d2a0dec74c48cf84ba087a2dfc5bd0b7e01ec34b420b9e160e4c6af42058416233c68082051ce9082e746820b1cc911c602782fe850314e41408470921b013c1a54721923e2434487890b122a1c8448c4ba39cba36941168e7e972b3b2476383751a592a668b9834a916f00cc0108114857f108c15f8b3a84030d94100464f8e123d5c41b45ab99fa34142d58cf285bb0b7454c8cc71745000e01d80390005183e32788b6835f030c0d744b38c8218f430744a1972a0e4c1c28d3e860f0c1c5d38ef11a89126625084b3093225e2250c98b0942305a15fc09b015210a215bc2bf056d2ef687c8cee97732fbc08c8ac0973b2e7477148b7916e2ef25dac21714d92ece27b8a14975f10145f242b7982a30fc28582b6857f303c15f82b6974f37bc1b78d3e8cc702d479746398fd610bc3268663050218e25d2ceed0ace3a7a5cecd4706ea3ba25cacd45071a3b82308c61117712e2e7d0833d1cd627c402480870146034c1dd8f6e970326f43388801137e01825bfc9bd0ce21a8447f83fd076a366c5bec03302f5286e4de884b1c36105465980b684f7433c13d8e08940b281427d8a1a96eb135474d4b6b887a368a569c53b15a52d7619e81df03c234525a6c4cf08b605b40b4843b036204e259dc58b1b4e27f2598c33b050d299e31e86a493a73ee445183f9095d229609b819b0a5921fe83f82fd10fe3e82437c9d3034e287240bcb31102d0a163228284890f18ec243466f8cde33c21f3c8a50afd033606683e68cab1954437480f805a203a04ec3e5013929560658a6690eb030c43a463f8c7e295259cc41b07b92cd618b8cf4966709547a34b318cde43b22c5c53f0b1519263248d1a95671904559480f803e203a393c14d0e4d00360c5800c813b062c04e417389f205ca533c3e320d5293614191ae896312c48af4a17939e246c0d38a168963464c52684b114cd2bbe322829115dd2c6e81683b5016641f41a84a558c8a29542764b0b81662252584c4270b4d2bf63238ff508aa47d2564c43510762b240858e1895f3132462045458a8a441a577d177050b0a141f6833f050d2b7e869852c8c47188c65e4ad38cda340a562c4391b4d2afe01a831d1b392aee01983b4947309846a181f4944319b46bc4a198d1635a2503ca0309f628624d6ca0709f62872451ce611fae3ee2244c489114518d67e986350cae194c55f89ad15751476609851c935b39b456944ff8ca613fa4d5c5990b1a2c6a494c5990cf624a24cfc57d18f613ac31e8eb087e726b44d5438387e60e0a2fec5fd0af926764ce899e8c1f437c6ce45b1850216c20adc5a302b6316227fc6550cae2b121b0c63b0c1d056e2d18a390b460d8400b8005037e448440d914923c20d0c0ef83ed1b42056c22d84ff091e17645104a4f9b16293c2e58ba693ef27dc27c8a1294ab2ce4352402380464552529ce5f1e1235120e2cee90702351a084c10903890d861b085a31473167c4f444ab8882369a24ac495176a172c52a44958b8a17445294361947206fc89080170cf6056c56f8b7f1c6a1f3c24784ab092a33fc1b04adf802e06fc0ad91491036448427f85d90b4628863bd8f2913d9056e8a481df10360144002853b0ce6056c323844111dd0d865258b950b960d824fdc4fb144113fe3148f910c4e08fc2be43618d12123c324849515622dac17384ff15bd06fe2d18e8e82b7001405f8361050d005e4fd81bf002e19c40ad800523c20a0c0ef81e107da368432385571a2927ee0ad81bf0ab6005c2af833d0c86190457e8671021642044de860f02fa03ec15786a491c3155c3e248d59c3a14ba307c641169a1a822c5c3390ab10aee17888d4837f0aec2f689fb002e162c0df801702b627ec8a48283218a0014368884b0ce23634307903910960a0c86280051c3626f4842841507b236d429641bf857617b44fd8017037e162e47d8f5519f50bfe8c88114837f056c1418017218a14ec15d89fb10460014338867b0ab213543569149007a06fc07a82ff055a2bba17fc58b04ee343c47081b905fd2bbe4708ebe94bb07c416246ad8a7640cc1898ff685ff3b0c17f8eb8857700140ad80170ce2448452e81df15e607841418af700661ab462e89fb0cf60aec26d8aef15f20bc46f08eb31616155c8c889b516112c2e00b912118ba19c414189fb0bfe455c87e8c5895f3056c00b86712242077c5798283052e) (ReplayFast.packedGroup 6 0xaf43a986b9105a01844d08a9311590eb63468a1513f228344e18a29136228ac20e839b0cbe0eb2456c9d517c6180613685ce80c347bc267863d0c8212d46d0829724de22f403081d90c02097c351475382b617cc81086b98be641dc908825b84b63f822e6c9d51ee217343468a250c961a4c35c8a2913863c744d842bd857a31422e7ca09138626c4326925e857b0a5c7e1815b145a162451441f984b623320a9c80f03f2021208fc153023e0b5c3a9829f057a364c4c942bd857a17bc2e7841b21322b7c3f3c1ad1829173e6c98a9515750af653e86d109d60af45ae84da857b364c15e8abb0fce10642964153813602940a981b505ae370c3ed43ad8a7216c21a9c96314c6173c546411f85ae0a7c1d6811f115a0d4c4c9c15b10dd0d4e2f988e30bde2f6400f835291c7077c5ec48ad84ee006426c876705ae3b3208fc3e703be07846d0811e875b0eb40ad854a914b136c67f454b979227aa1d6c54b05ae0a7c482853f015a0eb485a91370d99152e2a588a509c60f9c0ad82d7053e078426d849f06d233fc1a38b9d13d5138e0ad84e31512193447148a58a960b5c14f87670ea60f9c0ad82d7053e077c0f08da71b42116c4528527115a04dc7ce8b3c915b370c49148a58c5e22947ce8d088ea70b5c352c29f0ece264a2a5c2d7053e1a9429e854b03c601440248c5116721d4a352ca1b05ae0a7c56088ad03c617bc0288049088e191c35283dd176614c2456c2d7053e286c5608bd9216a1b344568f3909b6169c8c44ac18392077c9068c5094370b5c14f8a1b0c8218ec29e854b08be2a0e2f789da9437286c1f382d7053e07846d38d151b420cf43238889181e2f948f14a1b85ae0a7c3b381c9241a264e13b8b3c92df2c6439d486f90de27524b5c7fd18ba286c3018b7e91c727545918a930f7228b23b4c3490c5511ce20a83d8815702ac00c87bf11c61da4560896f17de2ff42398bf48a93193462f8bb912dd138e5818ac1168e29b4604854909c51d8e34680ab11c50aee33882ba8bff0eec65a422f8c9249ec117899316d10eee1dd9099016a17fc71c46af8d1a49ec3b186ae926f22342ae47638ec6282450687eb143d24ce083810d17fe1ff40af8dfd0a5a15741e68fd0925724ac52248bd9f8e1b5a437c93712451ee656d87b912661c544b545559246155445e886e94fb35e4295863d171e066427649b9a3f6184a4d4c02316d121e631d863d198621e2194c329175517d62fa8bf8932b28246298a149327160c514499196f2157403b8dfc931718f431d855d09d643346e2481f903e13b431e87dc845f2d646248b1d15aa08bc5414981961631224bcc5c10b7618247b247ef9636339c81642e393520b8c4dc47dda1a6398a184c3090c962892184c9230f162f7418445559ffa1f745c345358aaa1fbc29a8c4e92d33c344014521932a25a44c889791302262c4c984330a02176a24ecbdd141a287c50a849d0a4124ae51b892b14f92aee6c982bd09b614aa15ece1d057a366c2758abb035922266c18fc7111218ec9064937936228344e18937143d25ae4d88a0d12d6270a54aca95212d305631e84ec96471a3c3458b22952b2a548164c1389be227465148a3914639840599042981f04dc0cd8e6697cb05f40cc8e66917b22f456dc075134124f6593899516ca2b6c60f8937187922f63ee8bdd12651f763498ffd0e621f7451e82e3146d1a9631d86a5117a16f412d86a68d4b008400f86090c0e087c1d985c085e73314352425b9ee6096c179803519c524ce49e82e31265258e2eb85d117c90eb61d686070b7504fe64b8dc119ba04fc6f44407880e258a603cb0f202d22367fa888c919b23341d94c05937a378247cc80316d121e647c84ec876300dc1d888788ea717cc3a98fc70c5a18ec8e1920c97b317cc5ec920d0c761a825eccf731fc11d4e7e3875317b122ee45d83ec978f041c5e34c03937a2e3a5e3c12302d11a5e34b8bc70c8e00d47a94bc78d2e00dc67385bb1afe170219bc1a71335026619b8ce70131282e3838bc693f727ec505466f899219ba600cc8d137a31741778fc111fd2ffe31f852b1af20a7c31e821d09d922262f9920f0c4e470c01a8752903f41f410e8e668c6b1a3c31a46ab8d56207c4444bc18c9619743c585330e2e2f02495ca3d125624dc5384bfb93aa2f760d38a1e95c32b8466d4bc78d2e1e625e0c565240d2ed62ec8d169767136c79b880296af11e426d45f79baa352c0a48e4a8b9b17dc54685cd15052cc687c8f0d0c4d1eb616e87ac93b723bc14f432d93b60cb44f1437386e6352c1c08ef286e70e341b98d4c921b22dc4864b1982f213b23d6cdd71ca238943d68d54895f12bc1b54b0f86862cc2585cb1d042e2a0a0bbc17708bd2b8e60283da95a30bd45874a95988e2c2c3f3422b84563aea534ccdf17f63902424cc091ad2307a3a7cc0909ee30ca2a4cc07176a2c0a1d4c5650ac63a82056c549015a0ea2355cb1916ae0b8c56842eb8e9e1aac1758a9515c50b6642482d894b329a42e985d514b11ace3598d9916d92a8e5fe8c0908122f1a195cc090bba302a194c3290656300a534ca690bae2f02549cbb314111dd63ba8aa305ca0b9c5494bd98c762fe2467c5c1119e16ea195c32706562f72194c32906562f1a4c4cbd9131115462a88a1682ef19040bb8da097f70dd47214bf9a32a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2da21b0c42313510d4e5458a45151a1a2c8fb434d84ee0212184ca8b14e2286453642e397ce2d9415ecbe7057908d611a916920c50afe3268aa318e10a06083810d006d09c60e5840284b7182430380b680d73c7451b406180c201ac59086b880d701ac030825b04e2056c516406b850201ac2d08b36857b09bc522406b850201ac12d827100c10a0612d806102b609c63018fb884b7018445185ed145a17b415f825b0bda018415e909b134209bc7b882810b9e096c2f68061057a426c4d0826f0d1a3dc4140821904e20c2215ec5ed057a0afe2c48b5e857b096c2f6827305023aac2e7825b0bda018445082710b990a062e889a084e314f48d48c070d99096e0308fb9245a09dc57c822f85ae2cf2116ca1509f227e20fcc64311ad02ae591807513a90186055912100c1075e383853b161e1e62055c0ab036728b42d089ea8157056c480806187ce018414980aa81c7424c5c540ab8c86156a030c1b301c6018407e822f015607e40eb822d1b262222116c2bd16b1075e0ad81d713de13fc11689290c6a26aa116ca59045a14742e984a6845b3dfc3d4876109e208b42cc8a6e845b17542eb8bcc83f33144071c1b3015608bc116806101fa038c0ae888902b62c8c5aa8aad16be2d2c5758b470c722d8a0aec1d7075d038e0ae81f901c601ac23740e38a7a038a0fcc0fd02ba49ec1a981f916aa2d2c5758b470c9a1e7c3f541f982ba0e94516415d82b614f40ae80e38756038c46388ce82bb13fc4f7815d139609dc0fc868f18da0a043ee41f990463f4a0aec4ff03f230ec0ae81f91efe1e9c3d987150e620edc83185d705c506ce1178061022221bc030822d045e02ac81681b304b604440ad81d719ad096e3838113021637f414e887f0aba0cec6c98ce88367314413b8707021604440d9815b16462a2449e892b04b60e9c6d3887e84b72754755855504e231aa0d9c7071176077c7e140ab845e02ac15f81b3057e02ac117822d00c203f412d836102b61f3c1cb89a10b960d321cbc15b14550d8629e85f31b06238c02a920d079a13548ea862d043e3e747bc870b1061096e11782bf13fe02ac12d815b13aa2f8c30089a0857f02ac117806102220afc14e887f0f0d0afe12d89928157314415f822f00c203f4055810d020e0d841d6815b15120e5a1d6d1a9015a1a5c6d390a686c30afc117806101fa0d841a983978d5e1934504436180c202ac083810d057e056c29e91a90d2e429c8888978869b1d8c50440ab857e08bc03080fd245e136400c85ed125624f434685490ba202aa15fcc5100c208b4117810b022213748c48aed057e169c4ae834c845f0f9c030822f072e0a740838a26845f01841cb81070222043411783ad06c20a744c8898b15f90ede5218a3b150a3c7451a439780c20e5c14e887f1f860edc26d8a7c876f22942714397845a01841178397076e2aec0778a7d02260a7454c8990876f056c4fc89d513420edc515826d083a46ec1dd821713850eee1dd8ebc883b3b2c1ddc39b14290e5e40f834d84ee056c5918be313f22754516827318d6285427c87b8845f0d34030422d853201820d9c7530365047e0ee85350b0a0e5a08cc11903d208b2030c061023d06ce0ad822e823f1e1c62840618366018414f8445023e238c3e784d50ece056c0358e9b155a07a45af411f888a018414f81e103be06cc08f84171cd60eec674902d02b620b420e8d14877714f49068713043d0e96139835313de173a140c27318d907e62c688b08367018414f811f036617bc4828c510502106c0fc8adf0fce14b20fcc41b03f233fc1dd84cf1b510a06030829f0366314448282811b2633a47e84281823e01840d98c5103f2056c4d08ca7169a0a020d9c061053e047c0ef81e1088a117420d8801196a16c435286d10a5a0e940d984ec8d4b2f641dd45b188360c5459c90250a59117622e87fd0da2364c27684eb219233a401981ad02c911765a688e3075b056c5f189a1141219341d641b38366376c45544458d4a018603083e6857b16145af416781b21092030c2bd023e0184222845d082e075c0ad8b2309aa1f3c14b884302ce0e644448b47148a2ab45af8b4b15d62d8c32686610a7210bc2e585b09113056c035416782ce34d427748439cb63de40fd820488bb047c03082bd088a22b445e845d075f17cc29e921120ee210c1d78888917b39ac14b8fc319d240b2456cd9302b52226050842523a9210e7b289f3043d1f761368a3a88df2d7c2c48b64888b111423783e708360d84852446f8a5a058c294444598a21ff423787dd052e2cec2ad84450c7625ba3eec92d0fba058c31e852d138a13ac1fa84270c263362030c2bd00c21e1e3a9815b0a6201ac2c78b5e8ea717cc907862701b241947f046b982b6117603589d484b717cc7e3863b241a096c2dd42818c920eb20fcc5f320422222030c2bd023e01840fc815b10f6117420b806b16a22d1c5568b5f16962bac5aa8b3716c61934140406b934209b44e189b100d628aa22ec061023e0af40fc815b1ee22f8c4ea89a104da173c0ad882d083a48040ef81e11b4211742478a15143e27e450689eb0f0e28aa20ec15b064a285450f89f9141a27ac4218a2a83f317cc471853d00aa484483b83151e7207e48ea862d082e3de410f8f9d09aa00c409c816680c30af408f806119fe058c84c4061823e) (ReplayFast.packedGroup 6 0x74c6fe80a703ed0806054809b16122032071c061003209dc1678b3c8133155c446401981324484291806101320d6400c40998032026407181c705ee45347d140e381c60f9a089cd4303ed038e03080e3013219c4089883108dd044e42a85b081c7026400c80610ce20a0c88e843503a613fc22e409981320a7404c829910b10266089809901c6056c2bf40e39642006204cc01900c215ac071809907cd0736293862e813301840898099039a300c100889d1276018400c824b15ce26fc12482fb083e09d410242499fba0812100c0610032073460181130496026459080170abe2f8c192889d1329073600c80610496044c57389bf1a7602640e684df1f72106c2f990991b6a0bea0e6c09909be018400c8113013226fc69d81cd084210fa0e6cdeb0036477a089cc51039a044c030801904022dac80f885e8403044c071c0610032001407141cd98a2044c03081cd0031038e1418ac301c6225a0e6c67105060a5c16282c905de04b423e86a1158614f41d7411398a2006404c855b0a7a274c089889d094d044e00c89d309bd038e3388bd7025a05f417882cc8133006421a88a100c20a0c88e8671013234ec0be8bd701c6044c4828b2104e1044e57382b900c238c4561809b239a109431740e380c210d4141911d2102420c6468817055e4232055c8930c51026600c843500c20a0c88e834d039a02640f1833f22e9026600c843500c20a0c88e80558aae117a00cc0e3053a018400c89bf01c60154418829b03ee17e462e405580c2006407182830216015443f829911e6323417887852242018414186710226026414c89bf119207dc2298455005a0d24809820080ab006489080e300c20a0c33880191f8e1fbc4df80ab03ee074422984550a82300c02a40ab80c20a0c33880e302160a6455e405590f6296c0ad8eab12462894325849d13a90066071829d00c219c4071805505fa09241d2828306a603f4055801902b649ea00cc01909b229fc13b815b16460c24512884903ba0af473a40ab80aa0184055867109b635e2055c0e300c20924141867100aa0bf41a983a514fe0a6c45b8f53154e44a417080aa86a722dc2a188e90f2d02ae324815b152602aa124c06105060bf412487e924c6038c02a8352874b14ec238855c8493018417e80e300aa20c433882830492498c1a9c8b716fe3d4c1d64249843e3dcc12442fd80c2038c02a88311a1a0a6e03080e30ce20a0c4de8d710fc9092612482cc815728b40558352849302c46b8405580aa1524030405580c201540dc83a701c6042c14182fd074a09241db829b1b4e029409981ed0fb50ede071810b00c20a0c1d382fd074a431422a8eb485fb495463b82fd15890e960718113021601843388283074a282c3f743a581c6042c030867105060e943238439076e0a6c6d3861115550ede0718061050619c41d28647166a15721d2c0e30226042c1db40558a46038c08580610506015412483a71b2e431459a8eb5036700146d3405581c60e9c03089bd021604cc6cb805503662cd421c83a4836706cc030405581c6018433883a70506042c6cb81130816190459a843900aa29ac2af829b05ee2aaa02ad1a91b4e0152205c0610ce20a0c32383b7800a37f21d3c0610506038c22983a7075b431429143a781c6042c03089bd0266114c0d9c67105060a6446440e381c6448420583e681c7148c1db81b309c611148a4841d09c611141d383b70c8206cc93080e303720eb407a8c131226111e2d08920875b0e9c1db86410366138c93080e3075910763fc86d0875b2cec190c02b005e111a0d9c32122420e9c190926302b606ca190c3e7076e0c8420e80050da10c861db864100c219c41418513064226fc2789109052e2aaa190c3a7076e0c842898445075a09dc00c81b902b614844ea8be717ba38f2289c061076e19c4141843b096a21540ef8af689e324dc7b3855c888b0eb42224443920a110a271cc510817102c1db43218642416a20ec855076d102e03086710c8226f44da84e30ab50eb603083ad0ce20edc289884b050620dc27843ad8a260e9c28e841d076e0eb4289884b2242136c21c845108762fa41b2809b0816203228ec6032421144e1f383b7075a01843388641137a26d4271c1df052e138a12dd1a904b5138e3208283155626cc0fb43ad876e138c26d884b075a10e41b284f18a26148a271c3b7075a0f9a1dbc061076e13c42a582831382138c0f18051052e1552271c0610506152c4e084f108b614742a6912109c51476030828309fe14722d8c0610ce207448a6851c8aab0a0c2f788f30aaa1e14646420184022da22aac2830ce20a5c5bb88f88a9b13c4222454b876e0f9a278c4f109b5152600b8d2a8a6b0144796451d80c24204156913289e313741db80610ce20a0c22f9171210213c415681d1226613fe553914c89e313c44258eaf0afa17e41a644f180c219c41418ff5076e26f432384f10a9a1c3482784ed0bfe0d32278c0610ce202147e3827689c70064253c277040911be8a6845da35a1a8a222cc0300c1107607184da8807117c26d43bba39a02121dbc0610506431400b854a875f02a430943a7874e018433886d6874f1fa4030867105060e9c32083af03923d947b980b11a410ebe3a987e906990eb6320855d08a2136a1d3c671247248ec3049132874b2da440186f10416)) (q (ReplayFast.packedGroup 6 0x2da43bd86b712aa257c498895712822f0449c44978d6e016c7bc84f1040a29245258497124d13c60d2805b1ef208146b689428933017c24c8924870b00741c244a38cca434a24cc5a10b1e166c621434386860bd436c84e286870bd40dc82dd0ef6046608c8e7d0aa23bda112c9a50e75054e4b4820a823338a41078cec80bf0b5c02f84a30932054c33f829906860a5c26b9265101e3f0c2ad84f1136e19041129009118a3d9c275813502320bd4374872102eb019c0ba4343899a2c3c19d8343067a114447086471f8637f42788ce9228204dc178c0e701f5054e16b829721510536493895f126221f44a0405f8946017c16b867f04ee054c14b814c82a72c3c22888e1242e021202fc2971f860a5c16b849909460a6402f814d84ee054a02fc05f230a0cf484e8d670846169c30782dd1afa0bc46ef814d1e31086e050821a89e3189c281862e89c71ba41b942f192b2255c4a7895112b60bc44a5449985ae129c24c915289b31ed465144a7948e48b47bd449985ae126467785e90e35129667785e90109126624c84a3852e157a24cc2d70cca126426b8b0f11c206e424e891316b6210224ec1b91082163c4e8449b9f3a1cea08cc9a7122627944ee8119132d126616b866515bd123605b8c67033a096223ecdb319020dd46d8446f80ae01746a0445d9ba232641ba8dce84e309c473b445387f2185a1edc63d07b50ffe74a83ef1d3905c621b83fe80c3473403c8885121221ac41e817105ca01820b8c17112050926229804d03be092444b445385060a7c0ef81e10492098a222c6750d05110e1368f84887f27ac3268c4d0f7e1d945068f6913f110e63898f650be9042e1698439021619ac141829f03be078468a88e10d09075e31d81d6887b26e467742498c8214fc33b8dcd049200da205c677081510ee267848d1b420cec22c44398cd61f5a219c53d1c0d10ae19c83411b9910a6335834308a20cec6c2422990d6006448488851ac60b94114883c883f106c17d43598cea0d621b0c5110c4d0d4e33a84a2849b3e2c335914b06a507461b0899a82170a0c335868509ae0934085889b03a22af2126c24d235a362455e424d858e0b141268d70883b2b8c211440b851647a21ffc70d06a1043e08784230706126426e8f1487b719043228aaa876f30e41a843af96920d1401143ad8b2e1a6a1d3c4a50cb20d542838f76874b3d543f183da8707262461e8baf17750db608a908086c313ec4cc43599b5603a455e4353850600ac0528d6313990d2605880b30c310c861d5842a850b0a1455c4309976a237a182ca1309ea2872114d1cd04510bf6109897c85e310cc2ed42efa3520ffa170c4630ca90afe21c8d76857b427c00c42bb972e206a127c24f07050abe05a8604854f10d4380429b96fa31fa0b9c43302e509c667b83751cf1092609688c88407175c5e94201816a3e320ecc1f10599075e32089c8824304842ad413982da05a40cd813883a707c449f8dab15d2049c82341bf823e06fa0ddc577041e080c68c415d832a160208fcfc302b5044e2f885430c521c4c65087aa81c7150c4b34099a42241dc10f80b5226d01861368eb680330264890801900c2038c04c8ae702560d741678219137e0a0c15d8671149a443c89188c903a610f490688bf1a86044c20f83d68227018400c82cf0132038c10c835d149a0a0c0958671119200b488781d3241a10f43378d4313fe21ec0ad8a2514b619243d1878f023e161454340e3813244841f380610506026407181df03c219c400c82cf137e44247548af6821b42646cd40e38132018400c89bf01c6044c030851f020e044425482cf0ce20a0c16481550376057466a810d1bfa076468141bb80c219c414189371bfa04368e6849b0409038e00c80610a3e044404c89bf059e038c0fb8271126627ca071c06100320b3c141851f022212a404c8671059205545c091de81330064124809900c20d7409580e303e20b3c14181d70536078c086805106da05940dd88c304022da214dc0610506092400c809906ba075c167812b01c607c42a2851f050216a40b58061050615141ae81f10a3e0a0404d810709523d5c09580e30efe2da421482018f8e008a0ebc0610506092400c809906ba1fa4931812b01c60b3c10c90c5229210b421e8ab310f627fc15385a92452059424780fd126a2052071cfb90992239a04cc29b00c20064167867101c60264796810d00a2075c0b488f90f0a21a435140998536038c030824903e2026414181e1000a2b4a0ebc24900c219c400c829b0132075c4b584d483af044449781d7212d026614d829d0536038c1248061003219c41418c5d154e15b42ba86032072080422180e3049201841418019053631745538671059e15b42ba860320720804190887b085a182c0f982770576156404c832502462f1c6838165091e0b840d28de7204e3bac17d89ff14be34c400b89d5145a0af458182bf0609080621d843904023cb4024805107b6118426783608403369c2ac841711c2080204cc53b0132156214dc0190492018428f8111059e0a0c25481070a4619c429d89370aba24047de896b19aa1fe449f8ad28493092462842718a3e044433882710f0a1a8c8a6882903a109c616782831a0e232441491ac8493038c030867104920bdc0ef914d0d510926030801901c6147c25481070ab6) (ReplayFast.packedGroup 6 0x3c405b829701aa05946e18a5312250ad6084855b1b5a189a117d21f0ab601ec36884ec838f04243138dad07fa156489b91110c4e0ff46ed862f0a5a03544558350821301ec1fa83b70a7a1b347e19137062a042421083e90e260d4470a81791b4d04261db86cd1f86014418a83f5226e14f403d83e90436268c21b835101ee04240e38e11089a03ac07887df0852377415a816509b904261db8fc307ea1b3489b853d07d204241a881df1c2203c41a14109876e1b3418a83f50a7a3f0c89b83e9086e0d4407b8f5d0dee109406c833f021219e4117867f167908be0ef844c82130edc7e181df0211072e69e82091d2104261db853d0d9a3f0c1fa913707d210dc1a880f70cd20c5421280d900f6042411740f78c8e072c07b8e10876f31fc4628be086e70a5c3434343852e0b0a19fcfe111960ed41fe86a6866f033c645432d97622efc2f28bb6838311ec09a417d838200648a582d5229205f45b441c1a242452400c81c109460cb20e0c6650382229a196c3dd16d10c868ac805e85e70b4484042af834635c213cd1390de2189a12ac20b0de2200a108c1c9043e43dc36991b4841f416c1578f6483f30f147a280f883eb0dec76a41c183461cea0ddc3e1077e1eea0d6c36f082105d60598eae82e31ccc0e0414b8dca1ce423583ef10ba221a0a2cca311060514552814b195105164418145192505866578d10827f435c12a8278827b0844697820f1ce1017e14b805e826f0a3c33386d5037612cc3ef80b5106d017e02f914902e20b5c1a1829900be0a34333816108a204dc41b8245215e021209bc16108a2199c32385471ace04f409f8277026e02142b68cee826f150c09b8175118a13aa0bac17505b105f62cd891a82eb16842cd8c18826f05d421189a5067e1fe409b817d03f105d616c85a1056d04fe33386470a8e04f46b38fe303ea06e4420859b142d04f66b381b9027a2da41db82f50ef605d413b8211027e244a0bac1b91fc607d42be80850f8215cc4f041619ace06e4333909708be04f43208abf225a06ec0e781ad1eaa20dc47b8fe90b8602d405990af07aa189c677816102ea0cda0d6c023035a448411241ad85ea138a0b8c28d02e105d609f80670b3608342d58a2282e30b5c02f829906860c8426b848f0cce05c44078345070a3fd482e813500961f8c6ce86470a8606b484c827702ea1f0c86e808482eb29fc192852d118a13ac0ba891918a6245a0bac2f504ee04fc374821082e30a6416b805f06860c840b884d70cce0cb40ba8373080e04dc179912d016202cc3a88c5a880f135c333832d064205d422383dd84ee04fc1ee859b139d0f762cd844286e723dc296417589ae44841b988370e1223dc857817486e70bd41b9859b113d0cb670e8527106e008a190c6670abe1ab440781f504c202d475788b882e30a345b4877b11da1adc1a184d705ae017c33381711fea203c1a2905d00961f8c6ce86470a86293c27889c7035a14b446284eb154239a20d6c3851c3a149c0d685b5120d05c614c8b690ef60bd416b805f0cce0c846088135026e44b400e8033013e066c32384ed010e150c4f8817086430b5c1a1805f0cce101c489827716d21dec17a84d70642149c196432184ee2da43bd82f506420cb6108832c86432da44e3878111da1adc0d28e1d00b63ff441b8aa113b2468c19083dd0c2a40948a1857c880f244c14c8b690ef60bd41a184d705ae017c33384070a4e23dc2108fe304ea084409f44078686135c24b862e875f082c47b8802846b09b411a434385ae40c402f4337801e25ec2038efe842308341088cf8865b38ec6ff81431a5d06ee3238abf1fed05d648f83ae80bf001414b805e829b394c72a837519d504f60dc8b690ef6053416e82f5122630447068dd7027a39420b8c32d122505365b4877b05ea0cda08cc39306f2353202fc14d02320b5c02f817109ea19fc24e834308a2485c0dd83cd094a13ac90b817489333e7404241bb996245040bd873b06a205d60ba897b037505d617a817486870a6424e82d709ea19fc0b8814d0232126402f9097095e2bbc93284a5068513fe3128cee895f3c348a0873b095d127616b84f50cfe05c40a6811909322cc40118451242e12720bac6e902e913d60a6829908c20b5c803845a89b3199439d4171829a0b5c14c8d6682a70a64230414d8532046416b849900be05340dc888109ae2cc40b88153070a04d426c85a7079a1a048a9863d09d62b420a9c4d702a505c602f8119029a135c1a28152829b046416b849900be053433f8b3124ca13c41a28171095e1a843128084895f0bd41b984890b06227a0b8c4af0045053608c849900be05340b8841b0b4d05c60a68345100505361b58f0d11a9046614c811900be2da424c8171068a0e1409a814d09ae13c65a4841b092f070c296414d85ea1dec8c28cff0372220426c8efb1c16253c235814c82e3017c5b4829902320b5c8038d6708b619fc90b80851f3a06ec16e889524a605c219bc1b90f59046624c805f16d20cdc16b82990ef60bd408c84d724ca021424b90211ade2ce224bcb690ef60bd404281c313b21acc278832d865a17da08ccb691ace425c0dc82dd02310cde02f84990532118419b8cff24ca125a19bcb6905ea1dec0dc8881171239ec77a8e4f142e154c0ee84f1066e28fa24bc8ed13b21acc24b852a89e3))) (q (q (ReplayFast.packedGroup 6 0x1dac74e4131819e3a6c04a813107a611541e6833d1b4a3a5c0a781511a1637d41bf8469031f406c58f414f9d3602540068d0b06fe06f45b481990336257c1a88e9d1e8225ca098ce9b012a3a4c22c90b7086a1bcc3f88e9d1c2637d42338cb71601033e1de844908ae04440dc8e931a1638b41c680ce81b33cdc74a8371056a03462328e9c819f030c01f809500d21af435f86e50e6e35ac1978e950616004c1fb836508c611ec3cd8df4819b095c1fe8c66812b0c0409d8095038638b204ec0c51be9025668581a5027605240a788b51b8e3a6c0748095013a11ec0e0813306b202cc1b5409d8292371c04e80b10173003414e827503fd02760a48dc70276069445a814f1d36025404e80e9026604c423b80e9001a13b405c8115009a41940ff40b99d3a115c40488dd1dae00648e0409d834a05246e388b5033e03a40bd40958292371c14a88588107214c709405987c23a5a006c0d91d323a74006851b0129003674e80591d2a020c6d2800d012b38b406a8300801b01b402e80d91d320f9405c818b001a3efc04a8d0a801b342c0c5800d0bb2036474c83e5096602e40518c6318ca02543ac877d081e0ef41e083c707920f1474b8e93062a44dc66984e1048e143c286865b0a65025601c81a50966036474c809f01363eec3608b1f15ca04ec45a814904963a6c6e380e91ae2118c33b84770e4a3584749830b009e115c419836c801b017406c8e9907ca12cc05c8e9f012a3a1c06a8e2d1a16003474b83110782103c66587590eae03343a5839e801b3a7c04a8e871a160354716805d0966036474c809f001a033c3db87590eaa1b040668779163e17ac04e813b116a052423182da819f025474380d51c5a062c68580d91d320f9425980b9014617842f181f91d2603343ac877d081e143c1de84e1226d0336259809f1f761b041f8818f163e118c6fa813b02920b6a006cd0b007238b40c5806d01b23a641f284b30172027c0068fbf0d7a1d547dd8b1f15ca103c0a48e9b077a371c1db804f08ae42aa04ac06d00ba036474c83e5096602e412180cd0eaa1d240468ccf032a3a441848e128107034418040599d3a01640678e97010636940688e87048608f474f8e7f044e07fa041ce9d01b23a641f284b301061b2c36786c10eba129474380d51c5a342c58f84f10292371a041ce9d00b2342c0678e97012a12cc05c80831d0e035471684e91b8e05247458b1e81070c6c121823d1d3e39fc66983bd04d2020a274c0cf1d2e025406c8e9907ca12cc05c80a309e21af436287790eba103c1de83c51e8613a474944f19c5a00e4259809f09e22c7a067c0d91d320f94259809f019e1d643ab86c10d92251474380d101aa36947168d0b07821e3401c8b1f1b8e13c6572813b116a3a6c23d8d70819f12cc06c8e990172103c1e08da501a223ac743405981b23a6474e83e5096601646d280d1019e3a1c4758d0b00ae38b406c8e9907ca12cc05c87550002333c09d814f116a384c74d847b1871000602b87590eaa1b04006800100d1129625980d911d63a6202cc0d91d323a741f284b30172028c03684a51bea01640ca87490db61d543c1840f077a0f141e08e931d2e3d0c274c4e10a1a118c75744a58146028404d84a51c5a2a4418044a580da036474c8e9d07ca129423184e9001a015c68544e98966036474c80b90eaa103c1e084e39eaa3a5a252ce9d031601b406c8e9907ca12cc05c84e30e92458c3aa84e1081e0ef41e084a489c7069425980d91116224423d852e89670364257ce990726342a252cf431d2d128e3778a0e893b0de474a444d9a160e0474a43f3871a3a4a1dbcd0b1c5a2c7c09d88b50292371c6b8846308f60edc74a4309918237d206cc0d90603251474342db9ae2371a125ce2d1a1622d40a4903d1b8d074629b86910f2a18dc16d413783a2113425189ad13de27fc24e85d9026e27ec1f9898705ce092c1848a050c52099c180872b0e3e064c4dd44a3893a176409b89fb13de27fc2ef85dd140e320c502449d930e04dc4fd844d07e6237c0e8824b8fa61cc409b89fb089a060c1f94137889a27fc00c86650946322424e8a07049614ec8a481370d05128e25185951359128e8908a07093b11341f9898703a226ec215c26d0de90d06335881b0a760d0421586471a06350c554444d9502113224bc66b1a6e42f2226c01724f5111e333867309b503ee70e805b1156319c07d425b8c2e096c309444382c606e211ac2e5046910a63448cc086530c9492383288823198432c8adc82c305846ab440788ca0dc4580873f0eda12f21eec30f078616bc363808087ab11441a543b980e2380a0fac1f51db10e7e2f3839e876f41a41ad8ee50ad23a4a1dac1cf24210cfe29d86671fee1f7c05a826106ca22e215acb2d067e2e34525826d056a2ac437a8af087670b441a143b1a29600621b0c66704632a04118434385aa017a19fc2b5067e199c118433f9726056c2a1859f12ce2e4215aca81002e2e4a118c84700be1a0a117c37b00050766322863d03b105e61368a76821301ec08488cb02f20ee41d980a301660d820bcc1090c5e232c03d822f09d20ad40bc881b0a7601447048f91238e0ed41fe899e82f305e44658231215e0ed2001c00300d105e615a822f067e042403d86271bb60ff46d686190ab23cf46ed90f71d12077c1d880ef02f2) (ReplayFast.packedGroup 6 0x3468580e500723a6c1bb805904ae369205ccd0b017200e400380ef1d3208fc6d7827508aa05fc20d92550a4505fe05c827508aa3cfc11f8673009e403400282ba81df089c6d28313007203b41de83c11d2e0fec7a1848506c903b604a80391d360e4458f86c50eba02ec003851501de103a05cc0391d36025406e80e901d637d4709818d01723694134811d0dda1d746858059a0123a6400686eb00723a6c0038515018e0e4402c40b981d237d40758e13031a037401c8e9b012a09a408e8f590d86342c1ca8b1e807302e411380391d26013c22b831304ea3f7c8fa80ed074a49fc29d87928073342c1138da5007202ec04a8e9d030e3a5c1f5830f07860f74709817f0e9a06be3608ffe82ff03ac74b839d09c205fa0c3c0070172342c7aa84c9071a025448940ef87ca3a7205cc00d000e342c28a80951d2a02e474c890f07c6031c0c38e9308ae03bc1de840f01cb1d6436080e481df061c74980c7000e145404a800d1d5a47d46d28315163e3a5c36283c115ad02e674a80071a163a740d78e9301de055426480b91be903be22b804f1d3a025454c8ba9022a0f3470980ef1d2e139448c41af800e149c7168e9d0316342c06183ff1d2a017428a809506ea00fc03486bd0d861b0439c814b0dfa41a46fa81af08c603a40aa922f02660abc3f089bd1d223efc174895e830f001c28a8095030d01661de83d100b2103a16ec0bb012a2c7c3618e9d0dfa356216dce991a160e44487847b1d350a5658f80bb18d109ae1138da482eb342c04a8b1f02e9092e1e08da4844f00347c940018316032c04a87590eb6000436086fd163e49040d78da504d639747e28e86830f49c4362875d030d085671b85b6830f03643dd41759b4a2cf47e2885881b300341de80d881cb2c7c067cf931b49001e0678175000e38b40af90ef01c9001e68580071d26061c1c68214830f001c749800d077a1bac6d283c5030e3a6210ac175012a244c0aa8df501ca132c15a914b000e3a4c2318215061a092a10ac463012a342c0038e93007e030c03486bd0e66085474a8f551d2e3a7416e83eb19c9085604a8d0b000e3a4c01f80c300d21af40a58e9c830f00341de83c32282086c70a8e9681cb05d40038e93019e135426f8f4d02aa38b46858df501ca186c1138215030d089e685800707e5061e01f80c308c6025400680690d7a1afc36287390dca1cdc3ae879b00260cc41de81871d32415c74a81c187fe41a20c3c7b71d3903960038e9302ea033c26f8d0b007e3d3471680c302aa37d426a8463091e04dc07e8095038201a435e86bf0dca1cdc0c3879b00260394291854f1c1e0ccc1de844f08461d9474c87b11e420e0a0e0c0071d2600341138ed71e763a620bac0cf02ea3a6c44e87cf001a0d7400c8b2f09622abc5c282e71d2241941368e8682eb3a7488a8174831f14643b78ae482eb19ec74d80071d26033c04a888102ea38b428c840720623a541b58685016619ac38541758fe2342c6fa838b08ce0ad2003c1751d2a001c0c78e9b1d3a11940e0418f9a16033c00384d702aa37d40ba8e951d3a02e623583810569001e0ba8e9508c6001c685818f052a057c0aa8e2d1bea21d474c821b01710a560038a99031f118c0ba8e951a160a5474c8d0b012a0f4c6d283cd1d2e0e040c74295800e118c0ba8e95012a0dec14a8e2d10ea3a746fa851b02aa254a14ac09502ea3a5423182ed1eb20c22003c46302ea3a5474d8d0b05b60ef414a8f5906023a640038e2d0613013c0678095001a21c470985b71e9637d2003c3e306fe29543ac8fbb0d820d5c0038ae4860302541e983cd1b4a053c74b42db82ea3a540678095001a47d418a8e97029e0a9e7568da4852b1b0c04a837f05da2c7c74c83d31b490a1e2ab88588383070415a4175809e033c7ef8313068e0ef40ba8e1304ea00c407680e91bea0a1c29d87932322199c3e78b74850f0c4c04a90b306d20d9c79e8ba11d2e118c05a83df1d3a16dc27286e70e960e8411088e484eb00140278fdf062605ee59d834682eb033c0278fdf01d609d474d80771bfa0c4c143847902ea05ea13ac00d019e21c42478d3501d6013c0b5811484d3119c74e4247848e3a6a098c09524e21b143ae86c30eda12e40dd846309c5033e68581311d36033c74c8391012a3a7428b811112a5095e0688095163e1b0c3b684b9048f145c74e4131819e3a6412383bd0261091e0678e9908ae3a4c1138449012a091c2628d0b007e49c435f87371ad60cbc125ce95061e138a123c0cf1d32115c7498227089202544a98d0b007e49c435e86bf0dca1cdc6b5832f066a3a54009830f0a9e3a5c5b48f5512be118c23d8e9d0a1204746fa4227870e342a098c4571d26003406cc3c50dd63692067c095001a033c06c8e9302623a5c18790570846109474a83f91d3a40b41138ed7048e0ad416e846b19de37d40aa84dc848f13145738bca844f3a7474a8449012a3a6c1b884650ed60ad41538e2c83f325844b84131819e00341fa842481b3033c00690571d2a115c74d804f012a450410d8e151d3a3a5c23290ad1b4a053c68540cf819e0afc06c8e9507ee04c40278455067a3d7482688588263116431e8645086a23da06cc0cf057e3a6c0988e9308b210d406c414f86fe063a098c3cd1d2e04c471680cf1d3611240a781c186fe342a0a7c311012a)) (q (ReplayFast.packedGroup 6 0x1b0c7ff40039a16118c0058e93000e025474a8ed700061af439c81c08027002c0098f551dad004e003800b1b8e004c6858e93008a025414a83bd01d1004e0368059000e371c04a80811bea037c74e81950026378c11d8f551d2a0ffc235873d0176342a009c059010237d474e80071b8e037c0058e93012a3a6400980c19eaa3a52009c36f07c6221c23586ed0e8641a2005c00b1b4a004c004408181e20312009c059001636940098f550101022e006808a80b33a740608e990732342c0638058818303046d283cf0df103061cc8e9d1a1602ec02cce9b1d2e001c6e38d0b0076025402c8e990722145c1f2806910c21af439c80cd01823a4c2258b0102623a52066ce9707fa187474f40c19d36016474c85171a160e441f28095000e371c01d80690d8a1d7420783bd0d7a1b940a08df50d861db4430861b00f6015c006913709c2427404180b70476333c70980f1068a433408a8e111d2a047c23284bc8107001c6e3819b033e020c71640599d36342c00683f500b210940038dc7007602541de83cf079a3694749838b0529016674d80071b8e342c01d80950a2a01641de83cd08363a4c1c5844b00d227a435f86c30e6e1db419a8591097d0166685800700b23ce484e80c080b3145474d80071b8e00ec04a8e930716112c03486bd0d861ce43b68b0100b212e2060c3e9050e0d1204cd01b00d101761288ca080132cf40038dc701ca037c6fa80cf013203ac68580cf01ee01440038dc701ca0384709807701be37d400480dd01323a640608041012a003414a8b1f07821b0474b8dc503923a7473f83e500ba38b40668b331d3e3a440cb83b881ef02640ff81171a16001c6e380e501be37d40678099012a1e94075c90f05b60c4c4bb836481cb033c74c80071b8e010404a80e51d3603dc0758d0b1fe62c7a08bc07d001a07fc5f58ba2822b0ef44f48115068a3d54204805108c6047c25e4115862a21147a140eb86ee03ac74a40f781ca02540038dc700823a6474d8e970782342c1c8829481cb3a6406080071b8e010404a8d0b01ca3a5c80e90e681cb342c0678e990182001c6e3804100fa02540098f551d2a3fcc11740cf9d32025474987f31a15026604c8e9b0c363a640038dc70082025474e851707ca218468540998c363a640038dc70082025468587f31d2612bc58f82950d7a1b141e0875d1d2e004c7aa8e951d3a03041f18413012a1edc0a58e2d1bea031407880ce811b001c6e3809508c611ec93a8df480170034005401388c6001c6e38095002603ac23d8e9d1bea06548db8f590d860392009c0131d3202061fa83cd0192234c71640139a16030424e8e95000e371c0208463012a0bb403486e31f521afc3648e9d00ba38b40098e1303221d1c89a8081089213841de8c47219a0d14648809880bb146c16e401388c63a5424e80c1012a001c6e3804100d20f8c35e873906ae004c07b8df5033e3a7402e806d00f6003408a83fd016e019411d808d1d21045674a83e308c602540038dc70082030403486bd0e7216fc1ad40f7812a0bb47ac80ef910e3a72075ce9d01d60c541fd8f5d21663d54003800d01de3d0c63d8d2709c2150c07b81151d3210948a4883b0689045623180071b8e0254006840107ca0b6c6fa815d081a101407682a681df3d5423183fb077a0f341e88e991b4a03041f280ed05b637d2076c06d000e371c04a800d01be065439e91b704761b9c45586c90f1a38b2075cd0b1eaa118c0038dc70076025470980eb077a0f341e88e9905b636940608df5042a0202075cf5521763d0a074c0071b8e384c68580bb012a3a4c3f987271d323a6c1fa88d281b3064474e40cf8182001c6e38e1301c2010404a84050dbe342a064cd0b0186032436186fd07ea003421280950a2a06ac0c58e9c8193030c0038dc700763a5404a838100d102e60038dc7077a0f3c3c68da480b33a5423188f4809b03240d4403f89ca44d2012c005001a104c475861d1d0e009474f4039a4e240140dd4007801a0164749804d01723a541fb803f1bea03a400383651eba11fc002883310b1001e003803900b202e474a831d08b2008401f8df51e9600bc0748687019e41ec5bd8522819f00e4003868700b23a4c74d80b91d2a0c7422c8d0b07160c6c74b831f07ee003437584271b4a156419483c30b322db201fc0391d36025401f80eb1c26033c0ba86bd0dca09a42db40cf80b23a4c01c83891d3500fe02c8e9300723a6c01f838b1a1500fe01f8e9c809b3a6406c8d0b01da033a01fc03f1c2600e474d8095199a3d643618d0b012a03ba01fc21d1d3a00e474d8467022e016474980070a2a02547168d0b02d600fc0bf818f0d861db425c8449022a01340df417f807e2b9205cc00d019e00e474d80591d260dc404a8d0b163e1af439c8b011d39016601c8e9b012a02e474a80591d3240246d2817f1d2e342c068814e82ff02e474a80391d36342c1bf80591d32342c18a83cd2012369405c8e95012a2c7c361876d02fe11248fa417f80723a6c0038515012a034425c405981723a5402c817f0eb1039658f8d0a80b302e474a80e500b200e474d837707c6001c28a8d0b018e103c1de91f480b300e474d837707c60c5474b817f0eb2342c0038515018e0164125840e82ff00e474d8377012a1b0468580ef963e09aa072c4491d2a00e474d8377012a) (ReplayFast.packedGroup 6 0x2cc457984dd0002000c02b84390b8221e40e340578a062cf201fc019235200fa02ac01903be078468a8177007f358c03040398c820152012c2990241005600c8c5480271c2424140118bb23fea006c81b229225240289050801709b4004c2e71ff5001e3298410800715945d240019a16002c749838d1d3a00440048001011a3d643618174800300440058e930012000c71680011d2e001c6e38095001a3a6c844844b129a05a42408013077a0f0c6d28015077e415c74c4015877a3c945c18337037d004e0088095000e002c8448dc71d263a6c225894d02d2049409480011d2e3a741f5830f1a1600ec19787350e660e742d784e10302384a008c01300223a72009c00b1d260e346854011801200441b280211a16000c716809500262c7c8128da48027000474b83eb0026002400883650066002c749830f000638b435e8733073a16bc2708c271c25004e004801106ca00840058e9300023a5c00683bd078602246d2401180163a4c685800900023a5c04a83f71d323a741c3927100720ad435e850102e1002e68580090626002c231823f06ca3a641ef8e9d00263a6c1c8801080270024189800b08c60d9474e823f1d323fa48c28d0b000638b40008e97012a027400981591872389c1ed8e1309e613941c989508027002474e8d0b08c608fc74c80c71d3e0f7c2b0805700023a5c03980951bea06540098e870c42090c12788391f5e3a4434a82a10cc5004e74f8e9d1a16031c2b08057000638b40008e9700e641bc748824f0c3625da008c5170025002e6858009000638b40008e97000e371c00680151d320fdc11f80111bea49cc6d280bb00160e5474d8a9b1d3a0ef41f58195011a03b43738e131f4a00fa005c0071b8e037c6858095163e1af4372800b023900460048f3f047e0fdc00283131a16000c716819b1e62016488a802500d2004459e40699d223a740048f5d1d3e41c435486990a86056c5df402580120fdc0028003010238b200ac0071b8e342c01d8009000638b40008e97012a0f84063839300d20ad4362875d002a37d40cd847b048e009200ac0951a160e4c0038dc70076031c03486bd0dca46dc005c1951d3900260058e9500023a5c0038dc7012a002474c8d0b121e00ec06380988013002c74a80031c5a000474b80071b8e025400485150a4e3a6c685814f06fe369411190090e7e3a4c3b690da8013002c0018e2d0012066c0008e971d2a0c440038dc7012a00340db8d0b02b200ec74d814f06fe3694111809320121cfc39b8e930eda263422583bd0976322c0df400b9d2a002c0688e9a8027000c71680011d2e001c6e380950076031c01c80691d261b143ae840f077a0f044578da48017118c0018e2d0012001c00680c502b200ac07a80f301f500266fa8e9500023a5c0038dc7012a342c01d800b089a0024111400ba41237d2004c73f0e863d64362808f236d000e00580091b4a000c749804b001a021a001c00b1d3a3a6428d80011d2e0254001400b802a004c74980011d2e3a741f5818b00e602540058d0b00ae06bc7df40159a16004c749838d002601e400a84630476001c7498e9d034a003403b8e9507ee3cdc1b5802f063a02dc03d816508be111c22f868309b501de04a80071b8e011404880690d7a08ec0008e9707d600341a78d39029615846fa80771d0e01ec2df83f90c4a114c12d8b6880f7000474b819f2432020a00ac091000e371c0098e93008a000474b8095002a37d4685807900f63a5476b809880f711ec1c682b480f3342c74981a5000e371c04a8e9b02da112c1c58461129901de0068241047a090c7488e7f1d3e01e48174015800e371c5078d0b1eb21b0c04880131d2602547ff40139d3a06940038dc7012a004c6fa80df002a283c3738fb31f2a1bec03b80911022219c74d85151a16059401d8101089243bc26f40779d3a004c6fa8015000e371c06f80011d2e0fac0c58073012a002c39e401588c611ac00a40138026342c02cc39507023a6c7988e94802b08fc74a401380b2384c03b8013033e342c0008e971d3a0fac0c580071b8e025400680570076030c03486bd0d861ce439980150dfa08ec0d580b707f20fdc74f8e950622088c91b85010bce0e8a009ce9d000e371c04a8df51a1600ec06180690d7a1b940a5801280b33a740008e97000e371c27288531a15004e5078e9508c608fa005c0c31a15000e01c8d0a800300040098e9c800300046d280031c5a001c6e3800900163a4c022809501920ef46858ed70529004e0018e2d031600046d280071b8e00241fa80bd00b202540068f5508c611ec0468df50dce128c364851501721092000c08b079e3a640058e93012a004c060808b079e3a640058e9306de0f8c0018e2d01960ef474e851b081e0004685400380b2000c6d2807b07ea0f3c469407b9d3201f403d80c081031fd459e407b812a002c7498d0b24e21b143ae86bd0e721b04063805700fa000c6d2805901f203346fa80c50102066c00e8e1300de03641f1800b1d2601ec0068fbf047602dc1fe8e9f0bc2090c0d68e87077a09fa066c05900fa027404a800b1d26342c93886bd0dca03ba04ec0071b8e037406f809c80fb002c74980950027004c35e92711a15004e231800b1d26016439c86e50e4a3a540468e9c8007004c03e800b1d26016404a8d0b0176000c74e808d1eb2)))) (q (q (q (ReplayFast.packedGroup 6 0x25b48f08a8100d22c54041c58f15e901ee57a859b1625019640d8949062601a44b6806480f3199c4234069867e4522022c6690d060b4457a804500cb1c3c33488630a76206c006894900fa0ce423a8e16808b163c58a403998aa0b945b24013803200e488f89010f862884425866d0ffa35ec2698d810026035c31f8837008a2dfc1a08b6900ca2434168830680cb00e4336911f109624046bd87fd0f86004c06b863f008a2dfc1a08b691b0220dc16882f311320c1a022c039223e1ff4009866d0f86035c56f40138ffa00e4425911f0c1a0114480852d082a004c6cd40458072288426987fd1b0226f402f914a80731ff401c852d00ca006433288a723f601a421088b303420112034c0390a5a00644538065087a01a43328a810e7501a60d08d91246101961fa83f91b2901860018426808b364c0864041808201146424039803200e46cb8527137a1ff46bd8d81177a01842d98fed11fe0fa488889a880c300e460087fd18ba30145bf80d5169100e601c84ef09d6066431e873a807300e4677801880730ff401c8061013e136400c40618ffa22ac0328a6709d900e68fd8018804b09cc38240138536039a001c003004a004c01c84ea807f051414c81ec8007232c0014039886e4212001c013000601ec63f852c804b000c01c803f010601f40478025099a14aa012c039010600fc00990cd15e6024c012807b188e01f40488087064a4564001808d00f201840348381175a2e645b78209011501a6652846b191d01862b3835500d236fc64a814300c101e615a8381193e32542b380788127004c01c803f010601f4866808f15e600e401f808300fa00948ac801300f6311c0488095011e021c15a8381012607e44ba85671a25024e01c803f010601f401280130122024a04ac087010601f4009807b007e311c1928039004a023c04a838106f20d54049898f12fe25940fe839b08d632ea049c03901fa45640018092812b00e401f808300fa023c07e8013010e0c948ac8025000601ec03080938766370a030c06112ae25444a68959129614e42b184f90b9205cc2d6846510a102467b39159026a42f433582aa811f456400988d92062199c26686ad1f7a0aa40064087810601f401c8013007e4564002808711b240c433384cd0d5a42140068f67055209ea043c039007e45640098b31011a359c0438f67076600e48ac80250006145485e8e431a8204d40618149007611b4700408d81060a742ad40878072456459883b31ba1020e043803880f3306c606839b179d01864a889590736252a01fc03922b2020c2ac403980f6056c00c80250026000c03d861b007e14ac260803905ae0bd44478d1d1db900fe00c803f124627ac2568a08807f2f8c723822d13d628544fc8e331411009603c84cf0026134c03d84c9004a18ec2ac815b17aa326c6178325091e2f8c01f402580c2004c03c84cf210a0092030c079099e004c04686431f7a14ec2648a6100f60c8c269815b14522f540478a09145628544fc806107360c9c781408f97062edc5b985c9003210fa046c6b100f2134c29d8051023e28a408f858f13d501f68df855a80f3000c295403f9a622822012c55b0526191a009c0032131003e10b8234800702442948003001e001406b400f80063acc8328628800700942948013001e024c69181b1011a078414e81690246005c20c8eb3007e02dc6fe8b7100f228a45988001167a18940014013801e024c03d8cff011a00940d2815b00fa1a9c3148f91239a077c0f08293053a10ec842801300663d9c40d8255011e28a2009c15b111e05a46d381390796004c5148481167d01f629480930c4a28e459e400f804a3acc049808d036a066c00c8293053a051c0e1862900fa0a8c51c800f0395024e14b8024811b4564046852707661a1a048c527011b18bc6ed8f78804b00942ad8087a2b2020e31d823081030bd415a82eb00b100960129149023e28a400c80810362069403d80830a4e058c264808f184a34f459881f4810714a404081b1229201ec20d808311fe02343788f3f010d023603d841b023e2f8c0408025229228a400c808d02ae0b3c24582f502c230746118bd10f21023608f8081007e01ec0d29149003228a404780250119023e1968bbf166e206457d408d883200640468eeb160e18a2046cedb1daa0dfc69e4025823e00640409149111e0b3c84081510049022e1cd8dca811319647fd4087863e1572041cc7f118a14fc2ae408183860204316852719b6016c0da819d0336106c08f91490c36020c16b8283010e27cc0fb8205059a19dc24f4087886200e2041c11f01060a0c8ee82c3211615740fb80392199020e0fd81fe8103452400c807d80f62b841a481b480f701ec5a4807d00f614f420d91d51ef101f684c807b9f8642d403d8629235218bc21085110a7a15640e383e91d46321a03dc07b038e41bc29e91c9194214b203dc53d0b8243dc7e1407983de2bca03bc2211f2e22a2039c641174d01a62b38db680b3046477c83811aa1015610b81d0807300e48a4803900aa28a402c8019053248048c2806113aa28bc49189eb1342270c136806705ca34cc8de8d4c80c328341aa89ea80b3420404b855a80ab0b441269149021500e601c82d1049a11140854039945a0a5c14e801903be07841418e6b00720154108803f1b4212dc74086471452) (ReplayFast.packedGroup 6 0xd9c2a1853b05061904122867d00620d2c44c8345005e006c02580a11a6a16d423983d9113a1e7410240318a7619048b883bb06f900be00c8b250e5e19041418649068a34d40da85b50a560f5c44e81370802267400b87bf1412287c05c8788805b1904189867d050602a405a83631eae23bc0fb872f18423c1c8578070803f0084189801f005a00c401785471bfa42cc1b386f1209e028c014402f80620c4c33e8283005e00cc01a847f0c8d00d675780b3026500ce189867d05060064167812b1d5e46141008a5c805f00c4016801f062619f4141802f027600cc3e2834b1b4e0db41688b56806700bc09d802d06260a0c01980351c3a06e41b38ac906c900d618990cd0cfa0a0c00c8d870c8e016c93f918f03b100ce01f802f805a007c189867d050600cc1b381f105920b3401782b0806700c4016801f062619f4141801904020b3468382c7007a07c416883691246447408f834a805f00c4016801f062619f4141836706ca07c4741835d05920d2c16889231566047a010c047006a00cc141802f063a008413d831f04c60dac059804901463c34384866b0416136c26e87af0a590126023831f00420a0c017803504c600cc18e827b1e1a0b3c2504047815e0064065820106ca11d41b3804700920b4414190c50ae246f406840cb8cfa0a0c06583af01960d94059804705a20b3c33e84db01a626d46b8915c81a7011c16782d10196136c1b280a906d23fa4024867d05060b3412281f11b4212d485780d18c56148a065c67d050602bc23d8475059a03441b380b5023502be10580498cfa0a0c79b86f1015e032c02481f324da11fc8d285710a86075413240d1850611ec23c856f24d901260238f370de201241fb80af01960b441418297000a3ad405b812f24da15d4067c6290a45032e05780470de23cdc024828319423e740f9926d08f6275c16882cf037a3e9c44e80170172394c1c68cea815f00648de8047052e011c156808481372e9c29d81e280e3227410240498de23cdc141801900e20124096919924d9012604d86f11e6e0a0c00c8049006e09ec23f919903b10126023829701a60124023407181a6026c3788f37008e0a0c0f8856f174e0a5c024c29900a5011e33e801909423cdc37880712332006433e86f11e6e01c46b180af0506033c6d580cb08fe1bfc02480472101033e33e86f11e6e01c400c8d6307ee0a0c2b781f3048a1fb423c848d02d61cbc066c1ed002e248a065c67d0de23cdc03880191ac60a0c6d58f89205e068c23d8feb0c5206d4295841c80e30a0c8458071058903269348a28818f006417a40c384de09cc52040bf973602fc2d18c36817f031453d80bf018503162c78c2a8187006461a80190b422e6a05fc66700322d4c46c8847022640c404580c31306391c6188c29026e2fdc2e5912a80e311fc122406f945a28ac2ee8a2e80db34a41ca83811d890196032801700de01b400c886c80db01b438b8065018a01c40638657017d031e00c885a80df1ffc063806f00e20314032865105be1764036872b1fce099c30f862910ad031e03880c500ca19440368717017f481c103871c80db032c38f80c70e22031403680bf047220d205fc0190e3e03140378071212a032405f883e818f03140378071018d032e38880c500ca01b4038811f03b6006406491a11069032638f8711018a01bc0368071212a468441f40c790ca006484a88f0818b01942d18872817f01bc038826d03ba23c443290950d763f9a032c8050fee01b40388019105e09b406287fb05ce02fc3488064818b2a0441540bf900a006441787f7017e204c326826d00da01c40c184290e56172c2ea8711104e208411981db1f8502fe06280bf103a201441580c309a206e43ec880b034e019c66f40c5905620143fb826d20621cbc41287fb0dea1ffa05fc8050fee09b44158071099a1cbc3fd871d0ffd02ee0c2818b1c4502e65fd8922815f110414582450815027e8c082e11845006600c809f057a0ec41688320813f00648a3809e814b27a41379112813f02e406383b100be02bc00c809f0cca029423a88a7027e496c04240a5817602e4052855e817702940638019013e199411289a8814b031c1d8805f003202bc061866501760a3c44c8557071e029439d40bb803202bc06383b100be02fc25380ba817f006433280bf102e11e423a86d5052205f205fc0190186199405f8545019240cc46880c5101e3672064ce4d0efe05f2063c27d0031031600c82d11f5a129c8fc87de8177027c1a640afa2a6006204fd121003219948a983b105a20b541469267094e030c05d80b900be2da4057809f15ce22fc04284ff00460f5c1a240c385a20b54261805e81830b4416a84c700bd02ee00c83b105a2199424d801907620b4405c9149094e021205cc2970761027e00c83b105a20b5402f8ae70cca1c248908366813b192c81b400f8b96003a04cc96d0765025e266833d24aa226c23040958abe156431d82970d05024e4fa824880171974005404d83120132020c31707a900ee01d8040812313dc7f7408f8a8e3a9a046c64503a5022e1689159068501ee81884c706c101a61478478801b01ec40d806906760032043c71f05f9020e3188ffa80f745242c5833e80cb418c11b872a808b022c043807b01062c540328045092d021e043808b962e168c57a408780f6)) (q (ReplayFast.packedGroup 6 0xc0158166805b00b4017c00d2062452429d88d900d22522016c0231f3a189c00c91830a063f0c8d38003021200ae19e829721dd00a68d38fc2804f020402c81370ef61dd424486ab05b20e9c28080c48047008c1b990a88047008c31480051472009c02f8b3c804f18a40028a390006130c38d90ee804718a42d28a3905aa2cf2010c5050089007e0018b31216609e41af905b0b16059c6e4401b9656006c2d08b44803b14ec1da857a8037006c5a1858f1655006e43b801b165600742cd8b40803b0d8446c853b2292077c03e828f0135006e0028b4701c6056a00bcf5f059500165408005002e27aa002c0270532009c14b80050cea00ca002c02705a2007c00e8023004e0b44167802d0df2014c014802100360a0c8a4808f00560fe42918421006a001468a80b709b601cc54e402d8042008c01382d1003a106c2af8522805715f42bc82b30c82121c2014023803a006c0114029803a006c4014021804e0a5c01382d1059e00ac44e80290372008400e801b029900ae0148027003a054a014c02705a20b3c00e84dd09be10d446d40218172047c010402780520a74015801d00362454183802908ba414c23e803b205629a40168d35004e42f48b2402780620c1c23785150176009c0a48d3f1a8235241f7802f04763d946508d1f047a2e52017c06501c202f43a487bd0dba0c9c081402d860e245481580191b86242c488826d172a46f46508253058500ae014829d0056007400d8915060e00640168a6915b2396c8c782c31a1e00ba016c01d00361174014830720a600ec23e802b027606940b28d35024e00b43c686cb0dc203fc07080319c42387c1ba8cc8805b02f41838019077a00b410d86e119423d9417c86cb0df62e5403f804d045500ae09d801d0036245418380290a2a149c534802b02ca117469a80bb20a611f401d8027804e00b405e8c2c805b041407f832701c2387a015c29d005342f4014801d003606fc4918067193900a600e85a50abe007400d9081122a0554138801907ce343c8cc9065041a2e5200ec283003a00a4015802d0952147c737815520ba1cbc33a8030805b00ac014828300a200b4088905d0cd619d41f3402d805200ac02881e309560b4c016804105120f9a016c029059e00740158037024e006422d8ae91fd62cf2015c029059e00b400e82831fea0b0433583150056006c01e90b5002e006451480570b7d00f6141802d214e3fd2016c01d0052048c0d9851f1cde047c0aa91f50e5e08a44fe402b859e048c14180190cea14ec8628ff511b206cc28f811f011a08a41404029805200cc00d8675003a00ac1599032805714ec33a8283218a3fd407a802b03660a7a015c45508e100a6019867500360a0c047802b000a00b40148a82805700cc00d803d006a00ac8048fdd0c5d00ae019884f007e0074159801b007a1bdc567864106321dfc33a91710afa17ec69a8047005613740248351083d01266588499026500ae33a9171107606e4015404786960d1426d84df009642ec20f403f8066006c00e82b30afa00f42d386250e3500f6019884f0a4500de14182b30a6a0a7a019ca81003d00ae010884080533fd41f687c880431d1405c401d80420b4400e8017000a006c019808f00524524291835300ee00ac036859b130100ae01581c3039a06e2015c283229219d400c802b006e114426f9099068900ae01582cc806f2a9c3148627215e3e746b9403583e617f2019c02105a2007a014c297004300741418019004219d46d582c703e2358c01690bd005100b67fa829f009e0fb417f80370a760e12014c1f10cea006c141803d00520e14049849f09b60712014c4b70bdd008600e801b05060084163825921160b0c335910f006201448848a53014e028405880b504c23cb40149211118a016c066802d05e100c685383e6804342f40eb802105ee00648de8b3c805b115c26d402996760184212401d803200a4167801d0cea19ac31d801b14a6008414e816502d2463c2938e5a8053007433a82cf058619ac31d801b14a600b4017802902c900be0af85270a3e396c884402d859e05a4014c29d0043156c1f3401f802e2f0a00ecd07059e0a0c164825f0032358c8c781650222013c3e481071fea05ea00dc28300320084189867d003e006c00e82cf1a0e0b246b1825f05023e6200ec01b003e0084189867d0506006400e80291ac623bc01b804f13b60ab4015d1bd010900a6010831300320a0c33e801f003600a40168367003a0b34163856f100e07cc168911b0b2600ac002806280570c4c1b38d25009601f410f83450b7a0bec65080ce80530074189867d050600647578f551fd23cdc32780b300a2012c02782f31c3a189c29688ff07b206fc087401d862619f41928283003200ac00e80291d5e46147aa8fe91e6e02d405180b304020b34163856f048a0b446818703085a2c441a58347093e136c17787410ed2188c00b8a890e9e34c46044029862619f41418019005200b605a820106c61f52014c44106260074015867d050600641b38245059a4664832809b0109006e00f8021062619f4141801b0052466c01a847f234900a6189867d050600a200dc01f00420c4c33e8283003600a609581230c9e0144254401b80420c4c00d8eaf230a3d5479b8035014614ec0148cb0803711ec010801f025a04bc016872f0626) (ReplayFast.packedGroup 6 0x52021c00920ee14f42e0825d1eca1572017c029002230ec019853d0d2200bc1928558805f014403585011bee1d7c026806e8023000c26a87cf003202b4017800501c601e400882f5011e3a9477d81e9013601a2014c61b0032014c03f85d100ae17141cb80050086392401482130e3a0122038c01912da001403c82f50432025416b80671a7901be047865f01363dda026c7711e4e150c028806b00de0e642dd88fb0bb21a6c026404980921744023405380a61744026406f80a23c6c035400187260002036c3810001019e033800080bf163c0004055871a000200bc4ad000100261d58008801f124400740118022353a009d1a7041d003e27d83ac8017001403c40078026003c0448007001601c401d8c45012a001401b816f007d004e0058071002e133c67f8012802f0064002807905ea0004003809500be019c69e40138016105c2914007801601c415c8017007a004c01184c1000e00fc0368073072e010402d82e500aa33fc03740738ce610d42a18afe80db002c038801711fa01b426082bf000e19cc21a82851ec5005e009800b00e2130400b80888027002c038880909820cf419d84850111001e03883e7000601740038000801f01c40098088801701c40078023000601f403980a100b60014020800b006d003e0408397001e077402d40818102165402e408180fa02041d58cb500e1003e050803f00b6003c02040a180e20204009c013007901ce038808100261764219806e80e3027c0398071026e0cf406d8397012e1a446fd803f205a023c1cc879105ca010204fc027004502762e5805a81370d540004097803200f2011c023144900a6011802880df008c03740958046248a049c023013d024601189f88073008c01c401580460052047c023145102360118be68113008c116408580460caa040c023152501fe01182e280fb008c65f40798046223a03bc023153d01d6011919e80e7008c7b8407180463aaa036c023105901ae0118c1e80d3008c563406580462baa031c02316c901860118a1e80bb008c516405b8046268202cc0231559015e0118a4480a7008c5474051804630f2027c02316cd01360118c548097008c6054049804628f2023c023164d01160118b028087008c51b40418046275201fc023138500f60118a2e8077008c5064037804626c201ac023141100ce0118c088063426c004402f86d23d545b0402d89260002015c0130011004651c8010805317642ef80c8804f166c0004009800200242cd8a10801300a40048027003a27da013c009000a000401485a104ee006405f868914ee2b2c5a78179004e0b9c5f882f518dd00260118029000200242d08c32801300a4004801d060a025c892401d8b420002004c029000200242d08b4e801300a413b80050046006405f868900120074171802b17ea31ac20b82d6803b00140008019017e00740168a7714ca213419e881b14e500b600c80bf0b422b2c5f9887d03ce2bb426682b6803b001400c801d017d002600c80bf000a002400ec2e7152d002600c80bf0d12008c01480050c9a00ac0168a771466030c42691f70cba00245398a750bb2199c00e402d803202fc3448029000a19345f8906300ea29d43958acb0e3e002c2ec921104264924586402b94f230cc56680748053008c0068a14804f080c53b40238b460002008c1cf24d1001e2c3859d145100060038001002236bc011836113c9004600083b300024564003c005138e00644f68027134e197417380110052001c4f482731faa3764004872b173e176438f926904264924022400780020d8400386b50e56244c5ad90a2804f269c00c802b1226069c173802906061ca479380110e561a7c28382b5000e27a487488df0bb206e44f385431c5e00b401383ab09f900b617383030e523c9c46f85d90e5a1c6439586b71ffa02743198c6113c63dac33188cb03ca41c2003c0010d6e00345ed88ed000d00ae0148079000100460148001002200ac4f4800d0226278c2e38ab48057174451840118052000433382e70cba00ac3c08495014a004400e402b800200340898a4e8053008c4f2402793be2782011c0010b0a278c006858913d10006011815b0a62008c2cf89e9000a038c000402394ae00640028bbf166e2adc136800b03061764395871f15f614c438e8193042648445db401f81223f945f64007826e1e2a000c007160a0002003c001000e14f438980ab0bb2007c011800b0b1a168c5284023800a16344d7401f803207ac000c0070a7a1c4c05585d9000a499400680191452000400f858f177d007e002800d1342003400c826d111e0222000cfc3001a001455681e9052e0002003c00d02b628a4003858f166d001e00680050032056c514800724ca0bd4447801f00462ca456e842b151d007e2ec83a90c4e18a402e801e80471a7404487cd04da1c640358a3c801b0014011801900561ad400692651662009c281802905aa16fc24440298046006401586b5001a3e748c192650059009e0118f9d0032460c01381090051009e011802b0d6a00349328f9d0032460c013802d85aa072a013c6cd064a008c29e8713194200ac01684d10d6a00345988f9d0032460c00188470c7a41d4013877a805b010c015c09500463e740018fb10032460c017802d24ca17a479f802b0b7221044e886e9075100ae0168023215e))) (q (q (ReplayFast.packedGroup 4 0x4600980070012007c00d8019009609cc0228011004a3f9c2ec86330c921cac0439210803f001c004864d00820064011401380320e5c010804f003e193400485dd000e01949358012804700f4012803e8043002400f83970d161934003800b23ed007e007839700960214008c01b000e0024022807504e6020c012400f806a025c00480110d12001c32686930e461e2c38b800f0027001402c40118c9a016c34480070f161cac767803e801f0a8403b806500ae0a940c99249011e2f141cb40098012175c02d40098122002401185d500b50026008800300320024002800f01c600c40478041007a016c01b826d10fa1bd4010401180520172004c009001f02741cb400980521a4429e8011006601ac217800f001200ac2ae801900a6142c00f85d90f421f2c3b984e70732004a00fc029002200cc035800f00120064029850b0a7a1a442dd8399003e00a4008803300d6003c004801900a6142c32d87770fa23e04014802e805700a4008803300d6003c0048691064a00b46fb875f0ee200ac1cc8bdf002900ae3488029002201ac1928033005a37dc3af8f27001e002483b85d90f420052004c69100560024021805320ee00b4192865b0bb237dc3af8f270d3a00be01c8046801f00a4008806b00660144017800920ee17640218325001e) (ReplayFast.packedGroup 3 0x5e004801d02c600840dc4015802a005a001c07b0005003600680028043022c001401f8182000a00ed0310005005e3408002802b19a40014013852e0022008c00301320022007c0171aa5002e00182d50013001400188d9018e002469e800b00aa3b4a005c009018e34f40078ed51e7e002a007c0c7001201b469e400b80023b62004c005000623640018009001a09dc0048d4f1679002600c8007804e227a001c019007a027c004800300c2001c038800b0a0e00ea005c0190016016c00c800700e200140498f810fa61cc483180408013007402e40078012003c00380110066018c326808d00320054344802f1e69)) (q (ReplayFast.packedGroup 2 0x2612008c0270021003e02f80210032001402f848900260094004c00d003a002c033800f003e00240138a1719c10096005891c802300445004023802204da00dc011003500860088a02802b004424780151101004e13b80190026001417a86e90279003e033800e8013110c004401f803e002200ec005018d) (q (ReplayFast.packedGroup 1 0x2c0048027128d00060078013002e0064002800302261ba400680110c9a002c0048001004e285a000c019164a002c00a8023003a3ff467080010a4a) (ReplayFast.packedGroup 0 0x4009800d00320014003800d0036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28489 : (runProg 6 (evenMask 217) (s28489,get4 s28489 0) p28489).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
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
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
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
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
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
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h52 h64 h68 h84 h90 h94 h100 h111
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s28489 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4068 u14 14) u78 78) u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z973 20),(R (R Z5015 u14 14) u78 78),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2030,Z5774,Z2030,Z2030⟩,⟨Z2860,(R Z7250 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R Z269 u14 14),(R Z4450 u96 96),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u57 Z1248 57),(R Z5300 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2235,(R (R Z6721 u28 28) u68 68),Z2235,Z2235⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7569,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z462 u14 14),Z4712,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5545 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2402,(R Z6802 u68 68),Z2402,Z2402⟩,⟨Z3503,(R Z7791 u111 111),Z3503,Z3503⟩⟩,⟨⟨(R Z651 u93 93),Z4881,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u52 Z1828 52),(R Z5669 u100 100),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2664 u116 116),Z6885,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4099 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1072 u86 86),(R (R Z5041 u14 14) u78 78),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2076,Z5815,Z2076,Z2076⟩,⟨Z2888,(R Z7355 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z321 71),(R Z4500 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1341,(R (R Z5431 u96 96) u100 100),Z1341,Z1341⟩,⟨Z2251,(R Z6743 u68 68),Z2251,Z2251⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z7598,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z519,(R (R Z4748 u14 14) u78 78),Z519,Z519⟩,⟨(R u65 Z1703 65),(R Z5580 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2477 u64 64),(R Z6820 u68 68),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3594⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4935 u14 14) u78 78) u86 86),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1895,(R Z5691 u100 100),Z1895,Z1895⟩,⟨(R u52 (R u20 Z2685 20) 52),Z6919,(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4316 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1137 7),(R (R Z5239 u86 86) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2125 121),Z5852,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2961 121),(R Z7445 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4596,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1387,Z5471,Z1387,Z1387⟩,⟨Z2269,(R Z6764 u68 68),Z2269,Z2269⟩,⟨Z3353,Z7654,Z3353,Z3353⟩⟩,⟨⟨Z550,(R (R Z4826 u96 96) u100 100),Z550,Z550⟩,⟨Z1757,(R Z5611 u96 96),Z1757,Z1757⟩,⟨(R u121 Z2542 121),(R (R Z6841 u28 28) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3649⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4972 u14 14) u78 78) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1928,Z5711,Z1928,Z1928⟩,⟨(R (R Z2770 u118 118) u125 125),Z7071,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4392 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5265 u86 86),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6313,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u57 Z3033 57),Z7495,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4666,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1553,(R (R Z5511 u93 93) u96 96),Z1553,Z1553⟩,⟨Z2295,(R Z6784 u68 68),Z2295,Z2295⟩,⟨Z3415,(R Z7743 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z588,Z4850,Z588,Z588⟩,⟨Z1805,(R Z5646 u96 96),Z1805,Z1805⟩,⟨Z2613,(R (R Z6860 u68 68) u111 111),Z2613,Z2613⟩,Z3708⟩,⟨⟨(R u90 Z910 90),(R (R (R Z4995 u14 14) u78 78) u100 100),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1981 7),Z5747,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2832,Z7175,Z2832,Z2832⟩,(R Z4003 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4074 u14 14) u78 78) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u52 (R u20 Z980 20) 52),(R (R Z5019 u14 14) u78 78),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z2044,Z5786,Z2044,Z2044⟩,⟨Z2866,Z7258,Z2866,Z2866⟩⟩,⟨⟨(R Z295 u78 78),(R Z4472 u100 100),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u121 Z1276 121),(R Z5307 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2239,(R Z6725 u68 68),Z2239,Z2239⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7581,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z470,Z4732,Z470,Z470⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5560 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2411,(R Z6807 u68 68),Z2411,Z2411⟩,⟨Z3519,(R Z7800 u111 111),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z713 7),Z4886,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u52 Z1832 52),(R Z5673 u100 100),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 (R u20 Z2673 20) 52),Z6889,(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4108 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1077,(R (R Z5049 u14 14) u78 78),Z1077,Z1077⟩,⟨(R Z2081 u100 100),Z5822,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7408 u111 111),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z4514,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1369,(R Z5437 u96 96),Z1369,Z1369⟩,⟨Z2255,(R Z6749 u68 68),Z2255,Z2255⟩,⟨(R (R Z3263 u111 111) u125 125),Z7612,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z526,(R Z4774 u86 86),Z526,Z526⟩,⟨Z1724,(R Z5586 u93 93),Z1724,Z1724⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),(R Z6825 u68 68),(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,Z3614⟩,⟨⟨(R Z779 u14 14),(R (R Z4955 u14 14) u78 78),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1903,(R Z5695 u100 100),Z1903,Z1903⟩,⟨Z2726,Z6973,Z2726,Z2726⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4334,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1145 7),(R (R Z5248 u86 86) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,Z5858,Z2136,Z2136⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7452 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4612,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1391,Z5480,Z1391,Z1391⟩,⟨Z2275,(R (R Z6769 u28 28) u68 68),Z2275,Z2275⟩,⟨Z3373,(R Z7690 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z557,(R Z4837 u96 96),Z557,Z557⟩,⟨(R Z1761 u100 100),(R Z5616 u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2550 121),(R (R (R Z6845 u28 28) u68 68) u111 111),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3661⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4981 u14 14) u78 78) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1940,Z5716,Z1940,Z1940⟩,⟨(R u62 Z2780 62),Z7100,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3881⟩⟩,⟨⟨⟨Z163,(R Z4404 u93 93),Z163,Z163⟩,⟨(R u20 Z1183 20),(R Z5271 u86 86),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2198,Z6427,Z2198,Z2198⟩,⟨(R u121 Z3047 121),Z7500,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4676,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1562,(R (R Z5516 u93 93) u96 96),Z1562,Z1562⟩,⟨Z2339,(R Z6788 u68 68),Z2339,Z2339⟩,⟨Z3425,(R Z7750 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z596 u68 68),Z4857,(R Z596 u68 68),(R Z596 u68 68)⟩,⟨(R Z1815 u100 100),(R Z5653 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2632,(R (R Z6866 u68 68) u111 111),Z2632,Z2632⟩,Z3722⟩,⟨⟨(R u20 Z926 20),(R (R (R Z4999 u14 14) u78 78) u100 100),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1990 7),Z5755,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2842,Z7191,Z2842,Z2842⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4082 u14 14) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u52 (R u20 Z989 20) 52),(R (R Z5030 u14 14) u78 78),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z2053,Z5794,Z2053,Z2053⟩,⟨Z2873,Z7320,Z2873,Z2873⟩⟩,⟨⟨(R u7 Z305 7),(R Z4485 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u90 Z1317 90),(R (R Z5419 u93 93) u100 100),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2243,(R Z6732 u68 68),Z2243,Z2243⟩,⟨(R u62 Z3191 62),(R Z7588 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u90 Z482 90),(R (R (R Z4738 u14 14) u78 78) u96 96),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R u1 Z1672 1),(R Z5565 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2426,(R Z6811 u68 68),Z2426,Z2426⟩,⟨Z3528,(R Z7824 u111 111),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z720 7),Z4896,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1836,(R Z5677 u100 100),Z1836,Z1836⟩,⟨(R u52 Z2677 52),Z6893,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4120 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,(R (R Z5210 u86 86) u100 100),Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z5834,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2933 57),Z7418,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4554,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1374,(R Z5445 u100 100),Z1374,Z1374⟩,⟨Z2259,(R Z6753 u68 68),Z2259,Z2259⟩,⟨Z3326,(R Z7620 u111 111),Z3326,Z3326⟩⟩,⟨⟨Z540,(R Z4801 u100 100),Z540,Z540⟩,⟨Z1735,(R (R Z5592 u96 96) u100 100),Z1735,Z1735⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z6831 u68 68),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3619⟩,⟨⟨Z791,(R (R Z4964 u14 14) u78 78),Z791,Z791⟩,⟨Z1914,(R Z5700 u100 100),Z1914,Z1914⟩,⟨Z2744,(R Z6993 u28 28),Z2744,Z2744⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4350,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1158 71),(R (R Z5253 u86 86) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2164,Z5866,Z2164,Z2164⟩,⟨(R u57 Z3019 57),(R Z7458 u111 111),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4619,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 Z1424 90),Z5493,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2284,(R Z6773 u68 68),Z2284,Z2284⟩,⟨Z3382,Z7729,Z3382,Z3382⟩⟩,⟨⟨Z573,(R Z4841 u100 100),Z573,Z573⟩,⟨Z1767,(R Z5630 u96 96),Z1767,Z1767⟩,⟨(R u52 Z2576 52),(R Z6851 u68 68),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3668⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4986 u14 14) u78 78) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1957,Z5723,Z1957,Z1957⟩,⟨(R u62 Z2787 62),(R Z7130 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4422 u96 96) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1197,(R Z5283 u86 86),Z1197,Z1197⟩,⟨Z2210,Z6513,Z2210,Z2210⟩,⟨(R u121 Z3057 121),Z7513,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4691,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1598,(R (R Z5523 u93 93) u100 100),Z1598,Z1598⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6793 u68 68),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3443,(R (R Z7763 u28 28) u111 111),Z3443,Z3443⟩⟩,⟨⟨(R Z620 u14 14),Z4868,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1820,(R Z5659 u100 100),Z1820,Z1820⟩,⟨Z2656,(R (R Z6871 u68 68) u111 111),Z2656,Z2656⟩,Z3733⟩,⟨⟨Z958,(R (R Z5004 u14 14) u78 78),Z958,Z958⟩,⟨(R u7 Z1996 7),Z5763,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2852,Z7202,Z2852,Z2852⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4092 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1038,(R (R Z5037 u14 14) u78 78),Z1038,Z1038⟩,⟨Z2064,Z5804,Z2064,Z2064⟩,⟨Z2877,Z7326,Z2877,Z2877⟩⟩,⟨⟨(R u7 Z317 7),(R Z4490 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5424 u93 93),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2247,(R (R Z6738 u28 28) u68 68),Z2247,Z2247⟩,⟨Z3231,(R Z7592 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z503,(R (R Z4743 u14 14) u78 78),Z503,Z503⟩,⟨(R u65 Z1695 65),(R Z5571 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2461,(R (R Z6815 u68 68) u111 111),Z2461,Z2461⟩,⟨Z3575,(R Z7850 u111 111),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4927 u14 14) u78 78) u86 86),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1871,(R Z5682 u100 100),Z1871,Z1871⟩,⟨(R u52 (R u20 Z2681 20) 52),Z6897,(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4240 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1102 u30 30),(R (R (R Z5223 u86 86) u93 93) u100 100),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2117 121),Z5838,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2948 57),Z7430,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z334,Z4570,Z334,Z334⟩,⟨Z1379,(R Z5453 u100 100),Z1379,Z1379⟩,⟨Z2264,(R Z6757 u68 68),Z2264,Z2264⟩,⟨Z3339,Z7639,Z3339,Z3339⟩⟩,⟨⟨Z545,(R (R Z4814 u93 93) u100 100),Z545,Z545⟩,⟨Z1744,(R (R Z5597 u96 96) u100 100),Z1744,Z1744⟩,⟨(R u57 Z2518 57),(R Z6835 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3642⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R (R Z4968 u14 14) u78 78) u93 93),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1922,(R Z5704 u100 100),Z1922,Z1922⟩,⟨Z2764,Z7042,Z2764,Z2764⟩,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4364,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5258 u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5971 u68 68),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u57 Z3029 57),Z7485,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4648,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1461,Z5502,Z1461,Z1461⟩,⟨Z2291,(R Z6779 u68 68),Z2291,Z2291⟩,⟨Z3388,(R Z7736 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z579,(R Z4845 u100 100),Z579,Z579⟩,⟨Z1788,(R Z5641 u96 96),Z1788,Z1788⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z6856 u68 68),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3691⟩,⟨⟨Z859,(R (R (R Z4991 u14 14) u78 78) u100 100),Z859,Z859⟩,⟨(R (R Z1974 u110 110) u118 118),Z5736,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2825,Z7154,Z2825,Z2825⟩,(R (R Z3975 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4434 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z5290 u86 86),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2223,(R Z6716 u68 68),Z2223,Z2223⟩,⟨Z3069,(R Z7524 u28 28),Z3069,Z3069⟩⟩,⟨⟨(R u65 Z431 65),Z4702,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1603 u93 93) u96 96),(R (R Z5529 u93 93) u100 100),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R u62 Z2356 62),(R Z6797 u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3470,Z7777,Z3470,Z3470⟩⟩,⟨⟨Z638,Z4874,Z638,Z638⟩,⟨(R u52 Z1824 52),(R Z5665 u100 100),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R Z2660 u116 116),(R (R Z6878 u68 68) u111 111),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3750⟩,⟨⟨(R Z967 u84 84),(R (R Z5010 u14 14) u78 78),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2013 71),Z5768,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2856,Z7223,Z2856,Z2856⟩,(R (R (R Z4056 u14 14) u78 78) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4070 u14 14) u78 78) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u52 (R u20 Z974 20) 52),(R (R Z5016 u14 14) u78 78),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z2032,Z5777,Z2032,Z2032⟩,⟨Z2862,(R Z7251 u28 28),Z2862,Z2862⟩⟩,⟨⟨Z270,(R Z4452 u96 96),Z270,Z270⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5301 u86 86),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2236 u111 111),(R Z6722 u68 68),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7572,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z465 u14 14) u26 26),Z4716,(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5549 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2403,(R (R Z6803 u68 68) u111 111),Z2403,Z2403⟩,⟨Z3505,Z7797,Z3505,Z3505⟩⟩,⟨⟨Z705,Z4882,Z705,Z705⟩,⟨Z1829,(R Z5670 u100 100),Z1829,Z1829⟩,⟨(R u52 Z2669 52),Z6886,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4102 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5043 u14 14) u78 78),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R Z2077 u100 100),Z5816,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u52 Z2897 52),(R (R Z7359 u28 28) u111 111),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4504 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1358,(R Z5433 u96 96),Z1358,Z1358⟩,⟨Z2252,(R Z6744 u68 68),Z2252,Z2252⟩,⟨(R (R Z3259 u125 125) u128 128),Z7599,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z522,(R (R Z4749 u14 14) u78 78),Z522,Z522⟩,⟨(R u65 Z1704 65),(R Z5582 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2479 u64 64),(R Z6821 u68 68),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3596⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4952 u14 14) u78 78) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1897,(R Z5692 u100 100),Z1897,Z1897⟩,⟨(R u52 (R u20 Z2686 20) 52),Z6950,(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4318 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1139 7),(R (R Z5244 u86 86) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),Z5854,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2962 121),(R Z7446 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4598,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1388,Z5472,Z1388,Z1388⟩,⟨Z2271,(R Z6766 u68 68),Z2271,Z2271⟩,⟨Z3355,Z7656,Z3355,Z3355⟩⟩,⟨⟨Z551,(R Z4828 u96 96),Z551,Z551⟩,⟨Z1758,(R Z5612 u96 96),Z1758,Z1758⟩,⟨(R u121 Z2544 121),(R (R Z6842 u28 28) u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3651⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4977 u14 14) u78 78) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1931,Z5712,Z1931,Z1931⟩,⟨(R Z2771 u125 125),(R Z7072 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4396 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5266 u86 86),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2189,(R Z6409 u28 28),Z2189,Z2189⟩,⟨(R u57 Z3034 57),Z7496,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4668,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1554,(R (R Z5512 u93 93) u96 96),Z1554,Z1554⟩,⟨Z2304,(R Z6785 u68 68),Z2304,Z2304⟩,⟨Z3417,(R Z7744 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z591,Z4852,Z591,Z591⟩,⟨Z1808,(R Z5648 u96 96),Z1808,Z1808⟩,⟨(R u52 Z2619 52),(R Z6863 u68 68),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3710⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R (R Z4996 u14 14) u78 78) u100 100),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u7 Z1984 7),Z5748,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2834,Z7179,Z2834,Z2834⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4075 u14 14) u78 78) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z982 20),(R (R Z5020 u14 14) u78 78),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2047,Z5788,Z2047,Z2047⟩,⟨Z2868,Z7261,Z2868,Z2868⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4477 u100 100),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u121 Z1277 121),(R Z5308 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2240 u111 111),(R Z6726 u68 68),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7582,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u90 Z476 90),(R (R (R Z4734 u14 14) u78 78) u86 86),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1659,(R Z5562 u93 93),Z1659,Z1659⟩,⟨Z2413,(R (R Z6808 u28 28) u68 68),Z2413,Z2413⟩,⟨Z3521,Z7808,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z714 7),Z4887,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1833,(R Z5674 u100 100),Z1833,Z1833⟩,⟨(R u52 Z2674 52),Z6890,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4115 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,(R (R Z5052 u14 14) u78 78),Z1079,Z1079⟩,⟨(R Z2082 u100 100),Z5831,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R Z2927 u116 116) u118 118),Z7412,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z327 71),Z4518,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1370,(R Z5438 u96 96),Z1370,Z1370⟩,⟨Z2256,(R Z6750 u68 68),Z2256,Z2256⟩,⟨Z3317,(R Z7615 u111 111),Z3317,Z3317⟩⟩,⟨⟨Z529,(R Z4782 u86 86),Z529,Z529⟩,⟨Z1726,(R (R Z5588 u96 96) u100 100),Z1726,Z1726⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R Z6826 u68 68) u111 111),(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,Z3615⟩,⟨⟨(R Z780 u14 14),(R (R Z4956 u14 14) u78 78),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1905,(R Z5696 u100 100),Z1905,Z1905⟩,⟨Z2735,Z6976,Z2735,Z2735⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4340,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),(R (R Z5249 u86 86) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2151,Z5860,Z2151,Z2151⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7453,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4614,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1392,Z5485,Z1392,Z1392⟩,⟨Z2278,(R Z6770 u68 68),Z2278,Z2278⟩,⟨Z3375,(R Z7691 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z559,(R Z4838 u100 100),Z559,Z559⟩,⟨(R Z1762 u100 100),(R Z5623 u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2551 121),(R Z6848 u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3663⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4983 u14 14) u78 78) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1945,Z5718,Z1945,Z1945⟩,⟨(R u62 Z2781 62),Z7101,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3882⟩⟩,⟨⟨⟨Z194,(R Z4416 u93 93),Z194,Z194⟩,⟨(R u20 Z1187 20),(R Z5273 u86 86),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2207,(R Z6493 u28 28),Z2207,Z2207⟩,⟨(R u121 Z3048 121),Z7503,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4680,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1566,(R (R Z5519 u93 93) u96 96),Z1566,Z1566⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),(R Z6789 u68 68),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3427,(R (R Z7751 u28 28) u111 111),Z3427,Z3427⟩⟩,⟨⟨(R Z597 u68 68),Z4859,(R Z597 u68 68),(R Z597 u68 68)⟩,⟨(R Z1816 u100 100),(R Z5654 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2651,(R Z6868 u68 68),Z2651,Z2651⟩,Z3725⟩,⟨⟨Z928,(R (R (R Z5000 u14 14) u78 78) u100 100),Z928,Z928⟩,⟨(R u7 Z1992 7),Z5757,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2843,(R Z7192 u28 28),Z2843,Z2843⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4083 u14 14) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,(R (R Z5033 u14 14) u78 78),Z1023,Z1023⟩,⟨Z2055,Z5796,Z2055,Z2055⟩,⟨Z2874,(R Z7322 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z306 7),(R Z4486 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z5421 u93 93),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2244,(R Z6733 u68 68),Z2244,Z2244⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7589 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u90 Z486 90),(R (R (R Z4739 u14 14) u78 78) u100 100),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u65 Z1689 65),(R Z5566 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2427,(R Z6812 u68 68),Z2427,Z2427⟩,⟨Z3534,(R Z7827 u111 111),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z722 7),Z4899,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u52 Z1837 52),(R Z5678 u100 100),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2678 52),Z6894,(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4196 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1097 u30 30),(R Z5214 u86 86),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2095 57),Z5835,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2937 57),Z7419,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4556,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1375,(R Z5447 u100 100),Z1375,Z1375⟩,⟨Z2260,(R (R Z6754 u28 28) u68 68),Z2260,Z2260⟩,⟨Z3328,Z7622,Z3328,Z3328⟩⟩,⟨⟨Z541,Z4811,Z541,Z541⟩,⟨Z1736,(R (R Z5593 u96 96) u100 100),Z1736,Z1736⟩,⟨Z2507,(R Z6832 u68 68),Z2507,Z2507⟩,Z3620⟩,⟨⟨Z802,(R (R Z4965 u14 14) u78 78),Z802,Z802⟩,⟨Z1919,(R Z5701 u100 100),Z1919,Z1919⟩,⟨Z2757,(R Z6994 u28 28),Z2757,Z2757⟩,Z3864⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4352,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u71 Z1161 71),(R (R Z5254 u86 86) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2166,Z5869,Z2166,Z2166⟩,⟨(R u57 Z3020 57),Z7464,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4620,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1430,Z5494,Z1430,Z1430⟩,⟨Z2287,(R Z6774 u68 68),Z2287,Z2287⟩,⟨Z3384,(R Z7733 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z575,(R Z4842 u100 100),Z575,Z575⟩,⟨Z1770,(R Z5631 u96 96),Z1770,Z1770⟩,⟨Z2579,(R Z6852 u68 68),Z2579,Z2579⟩,Z3675⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4988 u14 14) u78 78) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1963,Z5729,Z1963,Z1963⟩,⟨(R u62 Z2789 62),(R Z7133 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4423 u96 96) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z1200 20),(R Z5287 u86 86),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2212,(R Z6713 u68 68),Z2212,Z2212⟩,⟨(R u121 Z3058 121),Z7515,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4692,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1600 u93 93) u96 96),(R (R Z5524 u93 93) u100 100),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z6794 u68 68),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3445,Z7769,Z3445,Z3445⟩⟩,⟨⟨(R Z621 u14 14),Z4869,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u52 Z1821 52),(R Z5661 u100 100),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2657,(R Z6873 u68 68),Z2657,Z2657⟩,Z3735⟩,⟨⟨Z961,(R (R Z5005 u14 14) u78 78),Z961,Z961⟩,⟨(R u7 Z1997 7),Z5765,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2853,Z7215,Z2853,Z2853⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4094 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1046,(R (R Z5038 u14 14) u78 78),Z1046,Z1046⟩,⟨Z2070,Z5807,Z2070,Z2070⟩,⟨Z2878,(R Z7329 u111 111),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z318 71),(R Z4492 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u90 Z1328 90),(R Z5425 u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2248,(R Z6740 u68 68),Z2248,Z2248⟩,⟨(R Z3232 u64 64),(R Z7593 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z514,(R (R Z4745 u14 14) u78 78),Z514,Z514⟩,⟨(R u65 Z1698 65),(R Z5572 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2463,(R Z6817 u68 68),Z2463,Z2463⟩,Z3579⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4930 u14 14) u78 78) u86 86),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1879,(R Z5686 u100 100),Z1879,Z1879⟩,⟨(R u52 (R u20 Z2682 20) 52),(R Z6898 u111 111),(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4244 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1129,(R (R Z5232 u86 86) u93 93),Z1129,Z1129⟩,⟨(R u121 Z2119 121),Z5840,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2955 121),Z7435,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4584,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1381,Z5459,Z1381,Z1381⟩,⟨Z2266,(R Z6758 u68 68),Z2266,Z2266⟩,⟨Z3341,(R Z7643 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z546,(R Z4820 u93 93),Z546,Z546⟩,⟨Z1746,(R Z5605 u96 96),Z1746,Z1746⟩,⟨(R u121 Z2535 121),(R (R Z6836 u68 68) u111 111),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3644⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R (R Z4969 u14 14) u78 78) u93 93),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1923,(R Z5705 u100 100),Z1923,Z1923⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7043 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4367,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5262 u86 86),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6005 u68 68),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u57 Z3030 57),Z7490,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z386 u68 68),Z4650,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1469 u30 30),Z5506,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2292 u100 100),(R Z6780 u68 68),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3390,(R Z7737 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z582,(R Z4846 u100 100),Z582,Z582⟩,⟨Z1790,(R Z5642 u96 96),Z1790,Z1790⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z6857 u68 68),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3692⟩,⟨⟨Z864,(R (R (R Z4992 u14 14) u78 78) u100 100),Z864,Z864⟩,⟨(R (R Z1975 u110 110) u118 118),Z5739,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2826,(R Z7155 u111 111),Z2826,Z2826⟩,(R (R Z3976 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4440 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5291 u86 86),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2224,(R Z6718 u68 68),Z2224,Z2224⟩,⟨Z3071,Z7535,Z3071,Z3071⟩⟩,⟨⟨Z436,Z4704,Z436,Z436⟩,⟨(R Z1604 u96 96),(R (R Z5530 u93 93) u100 100),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u62 Z2360 62),(R Z6799 u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3471,Z7778,Z3471,Z3471⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4875,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1825,(R Z5666 u100 100),Z1825,Z1825⟩,⟨(R Z2661 u116 116),(R Z6880 u68 68),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3752⟩,⟨⟨(R Z968 u84 84),(R (R Z5012 u14 14) u78 78),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2016 71),Z5771,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2857,(R Z7224 u111 111),Z2857,Z2857⟩,(R (R Z4063 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4071 u14 14) u78 78) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z976 20),(R (R Z5017 u14 14) u78 78),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2041,Z5781,Z2041,Z2041⟩,⟨Z2864,(R Z7253 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R Z271 u14 14),(R Z4464 u96 96),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5304 u86 86),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2237 u111 111),(R Z6723 u68 68),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7575 u111 111),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R (R Z466 u14 14) u26 26),Z4722,(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5550 u93 93),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2404,(R Z6805 u68 68),Z2404,Z2404⟩,⟨Z3506,Z7798,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z707 7),Z4883,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u52 Z1830 52),(R Z5671 u100 100),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 (R u20 Z2670 20) 52),Z6887,(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4103 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5045 u14 14) u78 78),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R Z2078 u100 100),Z5820,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2914,(R Z7367 u111 111),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z324 71),(R Z4508 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1363 u28 28),(R Z5434 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2253,(R (R Z6745 u68 68) u111 111),Z2253,Z2253⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7601,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z523,(R (R Z4750 u14 14) u78 78),Z523,Z523⟩,⟨Z1712,(R Z5583 u93 93),Z1712,Z1712⟩,⟨(R Z2480 u64 64),(R Z6822 u68 68),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3610⟩,⟨⟨Z758,(R (R (R Z4953 u14 14) u78 78) u96 96),Z758,Z758⟩,⟨Z1899,(R Z5693 u100 100),Z1899,Z1899⟩,⟨Z2719,(R Z6961 u28 28),Z2719,Z2719⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4322 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1141 7),(R (R Z5245 u86 86) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z5855,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2963 121),(R Z7449 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4600,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1389,Z5476,Z1389,Z1389⟩,⟨Z2272,(R Z6767 u68 68),Z2272,Z2272⟩,⟨Z3359,Z7669,Z3359,Z3359⟩⟩,⟨⟨Z553,(R Z4829 u96 96),Z553,Z553⟩,⟨(R Z1759 u100 100),(R Z5614 u96 96),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2547 121),(R (R Z6843 u28 28) u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3652⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4978 u14 14) u78 78) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1937,Z5713,Z1937,Z1937⟩,⟨(R u62 Z2774 62),Z7078,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3879⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4399 u93 93),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1177,(R Z5269 u86 86),Z1177,Z1177⟩,⟨Z2194,(R Z6411 u28 28),Z2194,Z2194⟩,⟨(R u121 Z3045 121),Z7497,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4672,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1557,(R (R Z5514 u93 93) u96 96),Z1557,Z1557⟩,⟨Z2310,(R Z6786 u68 68),Z2310,Z2310⟩,⟨Z3422,(R Z7747 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z593 u68 68),Z4854,(R Z593 u68 68),(R Z593 u68 68)⟩,⟨(R Z1813 u100 100),(R Z5650 u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u52 Z2620 52),(R Z6864 u68 68),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3713⟩,⟨⟨Z917,(R (R (R Z4997 u14 14) u78 78) u100 100),Z917,Z917⟩,⟨(R u7 Z1986 7),Z5750,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2836,(R Z7185 u111 111),Z2836,Z2836⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4076 u14 14) u78 78) u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u52 (R u20 Z983 20) 52),(R (R Z5027 u14 14) u78 78),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨Z2048,Z5791,Z2048,Z2048⟩,⟨Z2869,(R Z7262 u111 111),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z302 7),(R Z4478 u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z5310 u86 86),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R Z2241 u111 111),(R (R Z6728 u68 68) u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7584,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u90 Z480 90),(R (R Z4736 u14 14) u78 78),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R u1 Z1663 1),(R Z5563 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2423,(R Z6809 u68 68),Z2423,Z2423⟩,⟨Z3522,Z7822,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z716 7),Z4888,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u52 Z1834 52),(R Z5675 u100 100),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 (R u20 Z2675 20) 52),(R Z6891 u28 28),(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4116 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,(R (R Z5054 u14 14) u78 78),Z1082,Z1082⟩,⟨Z2083,Z5832,Z2083,Z2083⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7413 u28 28),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),Z4530,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1372,(R Z5441 u96 96),Z1372,Z1372⟩,⟨Z2257,(R Z6751 u68 68),Z2257,Z2257⟩,⟨Z3319,Z7618,Z3319,Z3319⟩⟩,⟨⟨Z535,(R Z4799 u93 93),Z535,Z535⟩,⟨Z1729,(R (R Z5589 u96 96) u100 100),Z1729,Z1729⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R Z6829 u28 28) u68 68),(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,Z3616⟩,⟨⟨(R Z781 u14 14),(R (R Z4959 u14 14) u78 78),(R Z781 u14 14),(R Z781 u14 14)⟩,⟨Z1909,(R Z5698 u100 100),Z1909,Z1909⟩,⟨Z2740,Z6983,Z2740,Z2740⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4342,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1148 7),(R (R Z5251 u86 86) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2157,Z5861,Z2157,Z2157⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7455,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4616,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1393,Z5486,Z1393,Z1393⟩,⟨Z2280,(R Z6771 u68 68),Z2280,Z2280⟩,⟨Z3378,(R Z7693 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z561,(R Z4839 u100 100),Z561,Z561⟩,⟨(R Z1764 u100 100),(R Z5624 u96 96),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2556,(R Z6849 u68 68),Z2556,Z2556⟩,Z3665⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4984 u14 14) u78 78) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1951,Z5719,Z1951,Z1951⟩,⟨(R u62 Z2783 62),Z7112,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4419 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z1193 20),(R Z5275 u86 86),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2208,(R Z6495 u28 28),Z2208,Z2208⟩,⟨(R u121 Z3055 121),Z7506,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4684,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1579,(R (R Z5521 u93 93) u100 100),Z1579,Z1579⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R Z6790 u68 68) u111 111),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3430,(R Z7753 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z598 u68 68),Z4861,(R Z598 u68 68),(R Z598 u68 68)⟩,⟨Z1817,(R Z5657 u100 100),Z1817,Z1817⟩,⟨Z2652,(R Z6869 u68 68),Z2652,Z2652⟩,Z3729⟩,⟨⟨Z943,(R (R (R Z5001 u14 14) u78 78) u100 100),Z943,Z943⟩,⟨(R u7 Z1993 7),Z5758,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2848,Z7198,Z2848,Z2848⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4084 u14 14) u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1025,(R (R Z5034 u14 14) u78 78),Z1025,Z1025⟩,⟨Z2058,Z5799,Z2058,Z2058⟩,⟨Z2875,Z7323,Z2875,Z2875⟩⟩,⟨⟨(R u7 Z314 7),(R Z4487 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u90 Z1322 90),(R Z5422 u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2245,(R Z6735 u68 68),Z2245,Z2245⟩,⟨Z3211,(R Z7590 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4740 u14 14) u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u65 Z1692 65),(R Z5567 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,(R Z6813 u68 68),Z2454,Z2454⟩,⟨Z3572,(R Z7843 u111 111),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z723 7),Z4901,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u52 Z1838 52),(R Z5679 u100 100),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 (R u20 Z2679 20) 52),Z6895,(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4199 u86 86) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1098 u30 30),(R Z5219 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2112 121),Z5836,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2940 57),(R Z7420 u111 111),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4564,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1376,(R Z5450 u100 100),Z1376,Z1376⟩,⟨Z2261,(R Z6755 u68 68),Z2261,Z2261⟩,⟨Z3333,(R Z7627 u111 111),Z3333,Z3333⟩⟩,⟨⟨Z543,Z4812,Z543,Z543⟩,⟨Z1738,(R (R Z5595 u96 96) u100 100),Z1738,Z1738⟩,⟨(R u57 Z2509 57),(R Z6833 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3632⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R (R (R Z4966 u14 14) u78 78) u93 93) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1920,(R Z5702 u100 100),Z1920,Z1920⟩,⟨Z2758,Z7038,Z2758,Z2758⟩,Z3866⟩⟩,⟨⟨⟨Z88,Z4356,Z88,Z88⟩,⟨(R u71 Z1163 71),(R (R Z5255 u86 86) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2171,Z5872,Z2171,Z2171⟩,⟨(R u57 Z3021 57),Z7470,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4624,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u90 Z1436 90),Z5497,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R Z2289 u100 100),(R (R Z6776 u68 68) u111 111),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3385,(R Z7734 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z576,(R Z4843 u100 100),Z576,Z576⟩,⟨Z1773,(R Z5636 u96 96),Z1773,Z1773⟩,⟨Z2585,(R (R Z6853 u68 68) u111 111),Z2585,Z2585⟩,Z3689⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4989 u14 14) u78 78) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5730,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u62 Z2790 62),Z7137,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3966⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4424 u96 96) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R Z5288 u86 86),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z2217,(R Z6714 u68 68),Z2217,Z2217⟩,⟨(R u121 Z3059 121),Z7518,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4696,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1601 u93 93) u96 96),(R (R Z5525 u93 93) u100 100),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R u62 Z2351 62),(R Z6795 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3446,Z7772,Z3446,Z3446⟩⟩,⟨⟨(R Z623 u14 14),Z4871,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1822,(R Z5662 u100 100),Z1822,Z1822⟩,⟨Z2658,(R Z6874 u68 68),Z2658,Z2658⟩,Z3738⟩,⟨⟨(R Z964 u84 84),(R (R Z5006 u14 14) u78 78),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2007 71),Z5766,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2854,(R Z7217 u28 28),Z2854,Z2854⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4095 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1049,(R (R Z5039 u14 14) u78 78),Z1049,Z1049⟩,⟨Z2071,Z5812,Z2071,Z2071⟩,⟨(R u52 Z2884 52),(R Z7353 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4494 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z5426 u93 93),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2249,(R Z6741 u68 68),Z2249,Z2249⟩,⟨(R Z3233 u64 64),(R (R Z7594 u28 28) u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z515,(R (R Z4746 u14 14) u78 78),Z515,Z515⟩,⟨(R u65 Z1700 65),(R Z5575 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,(R Z6818 u68 68),Z2472,Z2472⟩,Z3589⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4931 u14 14) u78 78) u86 86),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1893,(R Z5687 u100 100),Z1893,Z1893⟩,⟨(R u52 Z2683 52),Z6900,(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4248 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1132 7),(R (R Z5233 u86 86) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2121 121),Z5850,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2956 121),Z7440,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4592,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1384,Z5466,Z1384,Z1384⟩,⟨Z2267,(R Z6760 u68 68),Z2267,Z2267⟩,⟨Z3351,(R Z7646 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z547,(R Z4824 u93 93),Z547,Z547⟩,⟨Z1755,(R Z5608 u96 96),Z1755,Z1755⟩,⟨(R u121 Z2538 121),(R (R Z6839 u28 28) u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3645⟩,⟨⟨(R Z809 u96 96),(R (R (R Z4970 u14 14) u78 78) u93 93),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1924,(R Z5706 u100 100),Z1924,Z1924⟩,⟨(R (R Z2767 u118 118) u125 125),Z7049,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4372 u93 93) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5263 u86 86),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2186 u122 122),(R Z6007 u68 68),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3031 57),(R Z7491 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z387,Z4654,Z387,Z387⟩,⟨(R Z1470 u30 30),Z5508,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2293 u100 100),(R Z6782 u68 68),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3412,(R (R Z7738 u28 28) u111 111),Z3412,Z3412⟩⟩,⟨⟨Z584,(R Z4847 u100 100),Z584,Z584⟩,⟨Z1791,(R Z5644 u96 96),Z1791,Z1791⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6858 u68 68),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3696⟩,⟨⟨(R u20 Z877 20),(R (R (R Z4993 u14 14) u78 78) u100 100),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5741,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2827,Z7158,Z2827,Z2827⟩,(R Z3998 u96 96)⟩⟩,⟨⟨⟨Z247,(R Z4446 u96 96),Z247,Z247⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5296 u86 86),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2225,(R Z6719 u68 68),Z2225,Z2225⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7536 u111 111),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z440,Z4706,Z440,Z440⟩,⟨(R Z1605 u93 93),(R (R Z5531 u93 93) u100 100),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u62 Z2362 62),(R Z6800 u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3472,(R Z7779 u111 111),Z3472,Z3472⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4876,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u52 Z1826 52),(R Z5667 u100 100),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R Z2662 u116 116),(R (R Z6882 u68 68) u111 111),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3753⟩,⟨⟨Z969,(R (R Z5013 u14 14) u78 78),Z969,Z969⟩,⟨(R u71 Z2019 71),Z5772,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2858,Z7232,Z2858,Z2858⟩,(R (R Z4064 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4072 u14 14) u78 78) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u52 (R u20 Z977 20) 52),(R (R Z5018 u14 14) u78 78),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z2042,Z5784,Z2042,Z2042⟩,⟨Z2865,(R (R Z7254 u28 28) u111 111),Z2865,Z2865⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4470 u100 100),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5305 u86 86),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2238 u111 111),(R Z6724 u68 68),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z7578 u28 28),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u90 Z469 90),Z4724,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5558 u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2407,(R Z6806 u68 68),Z2407,Z2407⟩,⟨Z3517,Z7799,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z710 7),Z4885,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1831,(R Z5672 u100 100),Z1831,Z1831⟩,⟨(R u52 Z2672 52),Z6888,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4107 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1075 u93 93),(R (R Z5046 u14 14) u78 78),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2079 u100 100),Z5821,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7398,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4510 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1364 u28 28),(R Z5436 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2254,(R Z6748 u68 68),Z2254,Z2254⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R Z7602 u111 111),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z525,(R (R Z4772 u86 86) u100 100),Z525,Z525⟩,⟨Z1723,(R Z5584 u93 93),Z1723,Z1723⟩,⟨Z2498,(R Z6823 u68 68),Z2498,Z2498⟩,Z3613⟩,⟨⟨Z777,(R (R (R Z4954 u14 14) u78 78) u100 100),Z777,Z777⟩,⟨Z1902,(R Z5694 u100 100),Z1902,Z1902⟩,⟨Z2722,Z6965,Z2722,Z2722⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4330,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1143 7),(R (R Z5247 u86 86) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2131,Z5857,Z2131,Z2131⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7450 u28 28) u111 111),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z4602,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1390,Z5479,Z1390,Z1390⟩,⟨Z2274,(R Z6768 u68 68),Z2274,Z2274⟩,⟨Z3372,(R Z7689 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z555,(R Z4832 u96 96),Z555,Z555⟩,⟨(R Z1760 u100 100),(R Z5615 u96 96),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2548 121),(R (R Z6844 u28 28) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3656⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z4979 u14 14) u78 78) u96 96) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1939,Z5715,Z1939,Z1939⟩,⟨(R u62 Z2777 62),(R Z7097 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3880⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4400 u93 93),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1182,(R Z5270 u86 86),Z1182,Z1182⟩,⟨Z2196,Z6425,Z2196,Z2196⟩,⟨(R u121 Z3046 121),(R Z7498 u111 111),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4674,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1560,(R (R Z5515 u93 93) u96 96),Z1560,Z1560⟩,⟨Z2316,(R Z6787 u68 68),Z2316,Z2316⟩,⟨Z3424,(R Z7749 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z594 u68 68),Z4856,(R Z594 u68 68),(R Z594 u68 68)⟩,⟨(R Z1814 u100 100),(R Z5652 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u52 Z2623 52),(R Z6865 u68 68),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3716⟩,⟨⟨(R u20 Z922 20),(R (R (R Z4998 u14 14) u78 78) u100 100),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u7 Z1987 7),Z5754,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2838,Z7189,Z2838,Z2838⟩,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4078 u14 14) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u52 (R u20 Z986 20) 52),(R (R Z5029 u14 14) u78 78),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z2052,Z5793,Z2052,Z2052⟩,⟨Z2872,(R Z7275 u111 111),Z2872,Z2872⟩⟩,⟨⟨(R u7 Z304 7),(R Z4484 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u90 Z1316 90),(R Z5312 u86 86),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2242,(R Z6731 u68 68),Z2242,Z2242⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7585 u111 111),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z481,(R (R (R Z4737 u14 14) u78 78) u93 93),Z481,Z481⟩,⟨(R u1 Z1666 1),(R Z5564 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2425,(R Z6810 u68 68),Z2425,Z2425⟩,⟨Z3524,Z7823,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z719 7),Z4894,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u52 Z1835 52),(R Z5676 u100 100),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 (R u20 Z2676 20) 52),Z6892,(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4119 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1086,(R (R Z5056 u14 14) u78 78),Z1086,Z1086⟩,⟨(R u57 Z2086 57),Z5833,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7417,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z4548,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1373,(R Z5444 u100 100),Z1373,Z1373⟩,⟨Z2258,(R Z6752 u68 68),Z2258,Z2258⟩,⟨Z3321,Z7619,Z3321,Z3321⟩⟩,⟨⟨Z538,(R Z4800 u96 96),Z538,Z538⟩,⟨Z1734,(R (R Z5591 u96 96) u100 100),Z1734,Z1734⟩,⟨(R (R Z2505 u111 111) u128 128),(R Z6830 u68 68),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3618⟩,⟨⟨Z783,(R (R Z4961 u14 14) u78 78),Z783,Z783⟩,⟨Z1911,(R Z5699 u100 100),Z1911,Z1911⟩,⟨Z2741,(R Z6992 u28 28),Z2741,Z2741⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4348,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1149 7),(R (R Z5252 u86 86) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2159,Z5864,Z2159,Z2159⟩,⟨Z3018,Z7457,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z362 71),Z4618,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u90 Z1423 90),Z5492,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2281,(R Z6772 u68 68),Z2281,Z2281⟩,⟨Z3380,Z7723,Z3380,Z3380⟩⟩,⟨⟨Z564,(R Z4840 u100 100),Z564,Z564⟩,⟨Z1765,(R Z5629 u96 96),Z1765,Z1765⟩,⟨Z2560,(R Z6850 u68 68),Z2560,Z2560⟩,Z3666⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4985 u14 14) u78 78) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1954,Z5720,Z1954,Z1954⟩,⟨(R u62 Z2786 62),(R Z7129 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4420 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z1195 20),(R Z5279 u86 86),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2209,Z6497,Z2209,Z2209⟩,⟨(R u121 Z3056 121),(R Z7512 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4688,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1597,(R (R Z5522 u93 93) u100 100),Z1597,Z1597⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R Z6792 u68 68),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3441,(R Z7755 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z599,Z4866,Z599,Z599⟩,⟨Z1819,(R Z5658 u100 100),Z1819,Z1819⟩,⟨Z2655,(R Z6870 u68 68),Z2655,Z2655⟩,Z3732⟩,⟨⟨Z954,(R (R Z5002 u14 14) u78 78),Z954,Z954⟩,⟨(R u7 Z1995 7),Z5759,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2850,(R Z7199 u111 111),Z2850,Z2850⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4086 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1032,(R (R Z5036 u14 14) u78 78),Z1032,Z1032⟩,⟨Z2059,Z5800,Z2059,Z2059⟩,⟨Z2876,Z7325,Z2876,Z2876⟩⟩,⟨⟨(R u7 Z316 7),(R Z4488 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z5423 u93 93),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2246,(R Z6737 u68 68),Z2246,Z2246⟩,⟨Z3230,(R Z7591 u28 28),Z3230,Z3230⟩⟩,⟨⟨Z493,(R (R Z4741 u14 14) u78 78),Z493,Z493⟩,⟨(R u65 Z1694 65),(R Z5570 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2459,(R Z6814 u68 68),Z2459,Z2459⟩,⟨Z3574,Z7845,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z4925 u14 14) u78 78) u86 86) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1840,(R Z5680 u100 100),Z1840,Z1840⟩,⟨(R u52 Z2680 52),Z6896,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4208 u86 86) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1100 u30 30),(R Z5220 u86 86),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2115 121),Z5837,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2941 57),Z7428,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4566,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1377,(R Z5452 u100 100),Z1377,Z1377⟩,⟨Z2262,(R Z6756 u68 68),Z2262,Z2262⟩,⟨Z3337,Z7634,Z3337,Z3337⟩⟩,⟨⟨Z544,(R (R Z4813 u93 93) u96 96),Z544,Z544⟩,⟨Z1743,(R (R Z5596 u96 96) u100 100),Z1743,Z1743⟩,⟨(R u57 Z2512 57),(R Z6834 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3633⟩,⟨⟨(R Z806 u78 78),(R (R (R (R Z4967 u14 14) u78 78) u93 93) u100 100),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1921,(R Z5703 u100 100),Z1921,Z1921⟩,⟨Z2761,Z7040,Z2761,Z2761⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4359,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5256 u86 86) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2177,(R Z5969 u68 68),Z2177,Z2177⟩,⟨(R u57 Z3022 57),(R Z7483 u111 111),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4644,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5498,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R Z2290 u100 100),(R Z6778 u68 68),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3386,(R Z7735 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z578,(R Z4844 u100 100),Z578,Z578⟩,⟨Z1787,(R Z5637 u96 96),Z1787,Z1787⟩,⟨Z2596,(R Z6855 u68 68),Z2596,Z2596⟩,Z3690⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4990 u14 14) u78 78) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1973 u118 118),Z5731,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u62 Z2792 62),(R Z7142 u111 111),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z3974 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4432 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R Z5289 u86 86),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨Z2219,(R Z6715 u68 68),Z2219,Z2219⟩,⟨(R u121 Z3060 121),(R Z7523 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4700,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1602 u93 93) u96 96),(R (R Z5526 u93 93) u100 100),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨(R u62 Z2354 62),(R (R Z6796 u28 28) u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3469,(R Z7773 u111 111),Z3469,Z3469⟩⟩,⟨⟨Z625,Z4872,Z625,Z625⟩,⟨Z1823,(R Z5663 u100 100),Z1823,Z1823⟩,⟨Z2659,(R (R Z6875 u68 68) u111 111),Z2659,Z2659⟩,Z3739⟩,⟨⟨(R Z966 u84 84),(R (R Z5009 u14 14) u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2010 71),Z5767,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2855,Z7221,Z2855,Z2855⟩,(R (R (R Z4055 u14 14) u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4096 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5040 u14 14) u78 78),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2072,Z5814,Z2072,Z2072⟩,⟨(R u52 Z2885 52),(R Z7354 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4496 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5429 u93 93),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2250,(R Z6742 u68 68),Z2250,Z2250⟩,⟨(R Z3234 u64 64),(R Z7596 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z518,(R (R Z4747 u14 14) u78 78),Z518,Z518⟩,⟨(R u65 Z1701 65),(R Z5576 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2475 u64 64),(R (R Z6819 u28 28) u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3591⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4933 u14 14) u78 78) u86 86),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1894,(R Z5689 u100 100),Z1894,Z1894⟩,⟨(R u52 (R u20 Z2684 20) 52),Z6904,(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4251 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1135 7),(R (R (R Z5235 u86 86) u96 96) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2123 121),Z5851,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2957 121),(R Z7444 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4594,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1385,Z5468,Z1385,Z1385⟩,⟨Z2268,(R (R Z6761 u68 68) u111 111),Z2268,Z2268⟩,⟨Z3352,(R Z7648 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z548,(R Z4825 u93 93),Z548,Z548⟩,⟨Z1756,(R Z5610 u96 96),Z1756,Z1756⟩,⟨(R u121 Z2541 121),(R (R Z6840 u28 28) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3647⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R (R Z4971 u14 14) u78 78) u93 93),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1925,(R Z5707 u100 100),Z1925,Z1925⟩,⟨(R (R Z2769 u118 118) u125 125),Z7069,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4376 u93 93) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5264 u86 86),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6217,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z3032 57),Z7494,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4662,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1471 u30 30),(R (R (R Z5509 u93 93) u96 96) u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2294 u100 100),(R (R Z6783 u28 28) u68 68),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3413,(R Z7741 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z585,(R Z4848 u100 100),Z585,Z585⟩,⟨Z1802,(R Z5645 u96 96),Z1802,Z1802⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z6859 u68 68),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3707⟩,⟨⟨(R u90 Z899 90),(R (R (R Z4994 u14 14) u78 78) u100 100),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1977,Z5745,Z1977,Z1977⟩,⟨Z2830,(R Z7171 u111 111),Z2830,Z2830⟩,(R Z4002 u100 100)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4448 u96 96),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R Z5299 u86 86),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨Z2230,(R Z6720 u68 68),Z2230,Z2230⟩,⟨Z3107,(R Z7568 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4708,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1614,(R Z5536 u93 93),Z1614,Z1614⟩,⟨(R u62 Z2365 62),(R Z6801 u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3501,(R Z7788 u111 111),Z3501,Z3501⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4878,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1827,(R Z5668 u100 100),Z1827,Z1827⟩,⟨(R Z2663 u116 116),Z6884,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3754⟩,⟨⟨(R u20 Z971 20),(R (R Z5014 u14 14) u78 78),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2022 71),Z5773,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2859,Z7239,Z2859,Z2859⟩,(R (R (R Z4067 u14 14) u78 78) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28489 ok28489)
