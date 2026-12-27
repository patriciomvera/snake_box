import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s37048 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3227925) (lf 6051198665889813790732) (lf 286725)) (node (lf 2886000675) (lf 1117018061242564708) (lf 2886000675) (lf 2886000675)) (node (lf 11953868503918561476612) (lf 9371900851529957670964) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 130307766132963) (lf 1117021358502264922) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 352267) (lf 3359063) (lf 6494019607249497178132) (lf 352267)) (node (lf 7046766629) (lf 1008892084881145884) (lf 7046766629) (lf 7046766629)) (node (lf 130305886822541) (lf 131948912263222) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835915945) (lf 1130534358286712852) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10805715081) (lf 963856091493089308) (lf 7453232287984164061210) (lf 10805715081)) (node (lf 3154468903) (lf 128654135607336) (lf 3154468903) (lf 3154468903)) (node (lf 119311307415701) (lf 1116998268757950528) (lf 119311307415701) (lf 119311307415701)) (node (lf 140203773485287) (lf 1130522265537675312) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 85231410240267290920763402) (lf 128652189450294) (lf 7969885246033140170794) (lf 85231410240267290920763402)) (node (lf 4362526773) (lf 8855392013067104190508) (lf 4362526773) (lf 4362526773)) (node (lf 696349) (lf 1008918473160212556) (lf 696349) (lf 696349)) (node (lf 8523800663) (lf 8191047997842755108872) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1597575) (lf 3326247) (lf 6493929530858903093260) (lf 1597575)) (node (lf 55528894275589) (lf 7822176177757792567324) (lf 55528894275589) (lf 55528894275589)) (node (lf 56630687883331) (lf 8855446060660679245876) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731273252903) (lf 9150639028225121796196) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 95118293049477) (lf 3228009) (lf 7305631311597431685142) (lf 95118293049477)) (node (lf 792726454291169416) (lf 7527046293573482151976) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449862223) (lf 1117024657037197366) (lf 7449862223) (lf 7449862223)) (node (lf 1630361895557480490) (lf 1130493676758532122) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14161207443) (lf 1026913083346157608) (lf 6494019613846566944800) (lf 14161207443)) (node (lf 91880723694654925561987088) (lf 1116985074618417192) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 135804250415303) (lf 117661971955796) (lf 135804250415303) (lf 135804250415303)) (node (lf 62129454063665) (lf 1130534361910591562) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88521223397525) (lf 1080969473014235200) (lf 7969930296323065118788) (lf 88521223397525)) (node (lf 532521) (lf 8486529189186280128556) (lf 532521) (lf 532521)) (node (lf 140202833862871) (lf 1008922871206723668) (lf 140202833862871) (lf 140202833862871)) (node (lf 136905708437736) (lf 7674584199774221926408) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 2483200005) (lf 3375413) (lf 7969759128750899150860) (lf 2483200005)) (node (lf 6641602578041397330052) (lf 918820090991263772) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 58829979623499) (lf 13690830902) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407143526567) (lf 1130500272620437512) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647215) (lf 3482023) (lf 7969741119849947774998) (lf 647215)) (node (lf 129205167055019) (lf 8486313014205142695976) (lf 129205167055019) (lf 129205167055019)) (node (lf 101553901350691461298487312) (lf 9150539925943575281722) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 15906726117) (lf 1130514567882424352) (lf 15906726117) (lf 15906726117))) (node (node (lf 810733704834072708) (lf 1080958477897957420) (lf 8560054952304818077732) (lf 810733704834072708)) (node (lf 132503030833297) (lf 810742496966901804) (lf 132503030833297) (lf 132503030833297)) (node (lf 5973401685) (lf 15301640282) (lf 5973401685) (lf 5973401685)) (node (lf 1085498367919587504) (lf 5534689829625983565832) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10805829787) (lf 15704612970) (lf 8781650096957661364312) (lf 10805829787)) (node (lf 17114341551) (lf 1008905279020384308) (lf 17114341551) (lf 17114341551)) (node (lf 6510223393) (lf 9150666041026793046100) (lf 6510223393) (lf 6510223393)) (node (lf 17114783983) (lf 7453250292487068925960) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 581639) (lf 3162439) (lf 7231799298206673846292) (lf 581639)) (node (lf 1035923583015338118) (lf 10469720092) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 1117004865827602486) (lf 1679437) (lf 1679437)) (node (lf 66528037642343) (lf 1130494775330652172) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7600842271574581133446) (lf 3383707) (lf 7969903249436533407766) (lf 7600842271574581133446)) (node (lf 95119232770189) (lf 8486340035802906968104) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 126456722931776) (lf 6107603027) (lf 6107603027)) (node (lf 69826438324327) (lf 1130514568285077542) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 270359) (lf 1008905281906409524) (lf 8781442903887011250214) (lf 270359)) (node (lf 12550824099) (lf 7822284272944942678060) (lf 12550824099) (lf 12550824099)) (node (lf 6376087635) (lf 131956831289446) (lf 6376087635) (lf 6376087635)) (node (lf 2056403) (lf 6124994647185017716744) (lf 2056403) (lf 2056403))) (node (node (lf 87046201075363972919820304) (lf 1117009264881107028) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4765294659) (lf 12080332852) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 9372026971011221946454) (lf 15504023779) (lf 15504023779)) (node (lf 3178761) (lf 7674755336560062316552) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548875) (lf 3195163) (lf 7231790286609372577804) (lf 548875)) (node (lf 15235063971) (lf 1117019160754192486) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182403) (lf 8855401024664405458996) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307766132933) (lf 1144050653250650202) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1400971) (lf 3277151) (lf 7674755343157132083220) (lf 1400971)) (node (lf 57727649128457) (lf 1144000075715526684) (lf 57727649128457) (lf 57727649128457)) (node (lf 1062962225558880396) (lf 1035951066443415606) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 136905372803241) (lf 1130493676490096662) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14027071633) (lf 1053928084040663068) (lf 7453367395972985421850) (lf 14027071633)) (node (lf 11879702695) (lf 7822338313941447966760) (lf 11879702695) (lf 11879702695)) (node (lf 1098995421161226388) (lf 9150639008433912496192) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140203773485231) (lf 1130525565414785092) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 102814874558611) (lf 139647305891894) (lf 7453367408067613327408) (lf 102814874558611)) (node (lf 4362526761) (lf 8412679162496524402732) (lf 4362526761) (lf 4362526761)) (node (lf 69825498701915) (lf 1144026463994593356) (lf 69825498701915) (lf 69825498701915)) (node (lf 7986667575) (lf 7305631303900850290696) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1335443) (lf 3260715) (lf 7969669056758351577100) (lf 1335443)) (node (lf 99517145063587) (lf 7527046286976412385308) (lf 99517145063587) (lf 99517145063587)) (node (lf 12027736550504854511622) (lf 9150611980239078457396) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 61029808136231) (lf 9371999958209550696550) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7526974222789667537028) (lf 3391851) (lf 8191075027137100775446) (lf 7526974222789667537028)) (node (lf 1044931881915941000) (lf 8486276985408123666472) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 16040730831) (lf 112162668904506) (lf 16040730831) (lf 16040730831)) (node (lf 130307900334251) (lf 1130511268944838682) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 1220629) (lf 1053934680841994280) (lf 7969876233336327274528) (lf 1220629)) (node (lf 91882494649641645491159056) (lf 9150611973642008690728) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 122609976533143) (lf 126458065109076) (lf 122609976533143) (lf 122609976533143)) (node (lf 1657386792259289136) (lf 1130531064717836382) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 720662262378037388) (lf 13691347020) (lf 7969903275824812474438) (lf 720662262378037388)) (node (lf 11511308769138041061416) (lf 8634112148975479734316) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 140202699579599) (lf 1080980466318393428) (lf 140202699579599) (lf 140202699579599)) (node (lf 2089211) (lf 6272640657369000624136) (lf 2089211) (lf 2089211)))) (node (node (node (lf 10000343173) (lf 3227961) (lf 8560081960708442816524) (lf 10000343173)) (node (lf 8412526040113757855876) (lf 1116978477548355612) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 99740291233317385855918090) (lf 15033172022) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407143297191) (lf 1130514566271811592) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302673) (lf 3424627) (lf 7453277321781414592534) (lf 1302673)) (node (lf 8633913990596238000266) (lf 864783491727278120) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132506252353743) (lf 8634112156672061128762) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175177933) (lf 1130494776941264932) (lf 16175177933) (lf 16175177933))) (node (node (lf 954862087519248516) (lf 1144008872681259052) (lf 7969876235535350530084) (lf 954862087519248516)) (node (lf 132504104607889) (lf 11543167020) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769429) (lf 16643981402) (lf 66526963769429) (lf 66526963769429)) (node (lf 811059) (lf 6272559592575707807752) (lf 811059) (lf 811059))) (node (node (lf 10671579287) (lf 16644137080) (lf 10671579287) (lf 10671579287)) (node (lf 105565599940766) (lf 1116991671687888948) (lf 105565599940766) (lf 105565599940766)) (node (lf 123710025179297) (lf 1026938369496268886) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162371) (lf 7969786148149640167432) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1630343) (lf 3293511) (lf 7969669061156398088212) (lf 1630343)) (node (lf 22542605918217) (lf 128653330300956) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 1026937269984591926) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454227497) (lf 1130514566540247052) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 3288473613) (lf 3506559) (lf 8781587010278994346006) (lf 3288473613)) (node (lf 130304007577765) (lf 7822284270745919422504) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916739) (lf 8265060184905422045248) (lf 14295916739) (lf 14295916739)) (node (lf 110620845065368920025317422) (lf 1130534359494672422) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 270357) (lf 1105974) (lf 8191264187117543702566) (lf 270357)) (node (lf 3557187621) (lf 117659287601196) (lf 3557187621) (lf 3557187621)) (node (lf 6107521051) (lf 136355146301546) (lf 6107521051) (lf 6107521051)) (node (lf 1728691) (lf 7305586267904576503816) (lf 1728691) (lf 1728691))) (node (node (lf 106113677893777) (lf 1117010364661170262) (lf 106113677893777) (lf 106113677893777)) (node (lf 13624713411) (lf 128654940913716) (lf 13624713411) (lf 13624713411)) (node (lf 15772475619) (lf 1080987063388209242) (lf 15772475619) (lf 15772475619)) (node (lf 3326217) (lf 8781559980984648679432) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1106053) (lf 3211553) (lf 7969660049559096819724) (lf 1106053)) (node (lf 12013887651) (lf 1117024658312331376) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182341) (lf 1035926877187555380) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074085041039229124) (lf 9150621011627589025888) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 24740957888517) (lf 3514795) (lf 6051225692985136201750) (lf 24740957888517)) (node (lf 128104447402149) (lf 9371981903129110954012) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436465223) (lf 1144037459110920246) (lf 5436465223) (lf 5436465223)) (node (lf 1117020816129425576) (lf 1130512368188047382) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1812111379) (lf 774711497837576203) (lf 8191327230915257237530) (lf 1812111379)) (node (lf 1433771) (lf 954855486019764264) (lf 1433771) (lf 1433771)) (node (lf 48934106488855) (lf 13690945612) (lf 48934106488855) (lf 48934106488855)) (node (lf 8855513644349823500462) (lf 1103500669249847366) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 837755303000948874) (lf 1053944576715079738) (lf 7969903263730184568880) (lf 837755303000948874)) (node (lf 8120623145) (lf 1035922479141044268) (lf 8120623145) (lf 8120623145)) (node (lf 69825498701855) (lf 9150593979034708475980) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114783975) (lf 8560009900915381501960) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1089541) (lf 3457325) (lf 6125039685380314759180) (lf 1089541)) (node (lf 99517413531813) (lf 810733698457960476) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023044291) (lf 1144016568389681206) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608643271) (lf 1103464381204840456) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 139275) (lf 3244399) (lf 6493992586751244533782) (lf 139275)) (node (lf 58827831877675) (lf 9371720700947792756776) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972615) (lf 136351925076026) (lf 14966972615) (lf 14966972615)) (node (lf 131407411765419) (lf 1130517866014703642) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 83418980840616371454885892) (lf 11543863340) (lf 8560262115688654241824) (lf 83418980840616371454885892)) (node (lf 106114751783081) (lf 9371999924124690235432) (lf 106114751783081) (lf 106114751783081)) (node (lf 8191327264458147414166) (lf 139652204838996) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132507192074449) (lf 5903588682303826657288) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 87971467526284) (lf 1138778) (lf 8781650087062056714310) (lf 87971467526284)) (node (lf 172627285393434) (lf 9371999926323713490988) (lf 172627285393434) (lf 172627285393434)) (node (lf 1144037465621446814) (lf 8486511196778003169364) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 2007277) (lf 7674593206973476683784) (lf 2007277) (lf 2007277)))) (node (node (node (lf 11074117765) (lf 3522875) (lf 8560262104693537964044) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 105563585773596) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129206375243971) (lf 16107044918) (lf 129206375243971) (lf 129206375243971)) (node (lf 8781695141208057757862) (lf 1130531058946473992) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1433739) (lf 3408249) (lf 7674728322658879438870) (lf 1433739)) (node (lf 26941055131661) (lf 92365016973352) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353681) (lf 9371999934020294885434) (lf 132506252353681) (lf 132506252353681)) (node (lf 15906480301) (lf 1130514568150859812) (lf 15906480301) (lf 15906480301))) (node (node (lf 86871553228934) (lf 12080021515) (lf 8191327236412815376420) (lf 86871553228934)) (node (lf 8855301943827497287824) (lf 1026915279751790636) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 123709622509781) (lf 128657893703776) (lf 123709622509781) (lf 123709622509781)) (node (lf 2007267) (lf 7453151213295266594824) (lf 2007267) (lf 2007267))) (node (node (lf 14966579351) (lf 112159514902604) (lf 14966579351) (lf 14966579351)) (node (lf 139650863055006) (lf 105565196386356) (lf 139650863055006) (lf 139650863055006)) (node (lf 123709958062240) (lf 1117010363385856086) (lf 123709958062240) (lf 123709958062240)) (node (lf 3227907) (lf 7453367386077380771848) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79174032212100) (lf 3244363) (lf 6125012668180596998164) (lf 79174032212100)) (node (lf 57727649128487) (lf 918820091930968092) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306155323595) (lf 1144030862041055286) (lf 130306155323595) (lf 130306155323595)) (node (lf 13282196222757368004648) (lf 1130485979774369812) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 5435957257) (lf 774704907143184412) (lf 8560289131788860375062) (lf 5435957257)) (node (lf 1062946280693907620) (lf 9150449844055423057960) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 963886882651390098) (lf 8265096213702441074752) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 140203907735787) (lf 1130517867088445482) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 729121) (lf 117656804573238) (lf 8191327237512327004198) (lf 729121)) (node (lf 134152566751396) (lf 128654404042796) (lf 134152566751396) (lf 134152566751396)) (node (lf 794715) (lf 139654620758136) (lf 794715) (lf 794715)) (node (lf 2007253) (lf 8191029983444245594120) (lf 2007253) (lf 2007253))) (node (node (lf 864779649745649808) (lf 128649974726663) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14161600707) (lf 7822338320538517733428) (lf 14161600707) (lf 14161600707)) (node (lf 15772442787) (lf 1080989262411497562) (lf 15772442787) (lf 15772442787)) (node (lf 3293453) (lf 8191327221019652587528) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 5682272791614206427148) (lf 1597573)) (node (lf 55528894275619) (lf 756690502929416220) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026937276495052932) (lf 1144013269855060020) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9003074085041038983332) (lf 9150666047623862812768) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 81000834017446539126980612) (lf 3457381) (lf 8191048005539336503318) (lf 81000834017446539126980612)) (node (lf 97318121808009) (lf 6641602578033813061672) (lf 97318121808009) (lf 97318121808009)) (node (lf 6375989323) (lf 1144040757645852726) (lf 6375989323) (lf 6375989323)) (node (lf 61030076604459) (lf 1130525562327777302) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013707411) (lf 92368036872232) (lf 7453223284083444187168) (lf 12013707411)) (node (lf 1958063) (lf 9150548923247225389096) (lf 1958063) (lf 1958063)) (node (lf 119311441748167) (lf 128656551526476) (lf 119311441748167) (lf 119311441748167)) (node (lf 1974385) (lf 1130534361642156102) (lf 1974385) (lf 1974385))) (node (node (lf 18143888236557) (lf 12886040640) (lf 8560262124484747264048) (lf 18143888236557)) (node (lf 8120705077) (lf 1144008871808548908) (lf 8120705077) (lf 8120705077)) (node (lf 105785658228184424664121374) (lf 8265105231896812109908) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2039929) (lf 6493992579054663139336) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4630585349) (lf 3244337) (lf 7969732107153134878732) (lf 4630585349)) (node (lf 125905424130181) (lf 810733700873879580) (lf 125905424130181) (lf 125905424130181)) (node (lf 1035945575395639430) (lf 105559156588598) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 135805324288199) (lf 1130491476527284232) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 385035) (lf 3375473) (lf 8781388851895389683734) (lf 385035)) (node (lf 90068884532267570048622602) (lf 7822230227550390878248) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1712209) (lf 9150503897146556252218) (lf 1712209) (lf 1712209)) (node (lf 9224444023324234301610) (lf 1130494776672829472) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516339626117) (lf 94567060422700) (lf 8560036937906308562980) (lf 99516339626117)) (node (lf 97318390276241) (lf 6862999537914772619308) (lf 97318390276241) (lf 97318390276241)) (node (lf 9076798001593970114710) (lf 126458199326806) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507057856689) (lf 6493884492663606050824) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6375612447) (lf 15436144742) (lf 8560262142076933308496) (lf 6375612447)) (node (lf 1126002723126591642) (lf 918833285130797108) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843297) (lf 9371954912317672259668) (lf 1843297) (lf 1843297)) (node (lf 210015244697710) (lf 8781397851398063046664) (lf 210015244697710) (lf 210015244697710)))) (node (node (node (lf 13221798021) (lf 3178821) (lf 6051207677487115059220) (lf 13221798021)) (node (lf 783718705347707014) (lf 9150449837458353291292) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8634004080183119200394) (lf 112156226453558) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1908841) (lf 1130485979237498892) (lf 1908841) (lf 1908841))) (node (node (lf 1695879) (lf 3187075) (lf 7674737329858134196246) (lf 1695879)) (node (lf 1351106279510409228) (lf 1116985074618122280) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1080987069898670224) (lf 117660629778496) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 69826572574827) (lf 1130500274633703462) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 2214780949) (lf 963869285364187188) (lf 8560054953404329705510) (lf 2214780949)) (node (lf 3959873587) (lf 837764094731173932) (lf 3959873587) (lf 3959873587)) (node (lf 123159866687700) (lf 126459138850916) (lf 123159866687700) (lf 123159866687700)) (node (lf 2023651) (lf 8781316786604770230280) (lf 2023651) (lf 2023651))) (node (node (lf 2214830097) (lf 1117004867103031372) (lf 2214830097) (lf 2214830097)) (node (lf 175926222913568) (lf 9150449850652492824628) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859683) (lf 9371972927815693402198) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 7453376393276635529224) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92368641532036) (lf 3211601) (lf 7453205263087864905748) (lf 92368641532036)) (node (lf 3288670245) (lf 954848888949997596) (lf 3288670245) (lf 3288670245)) (node (lf 130305886871693) (lf 123151745499190) (lf 130305886871693) (lf 130305886871693)) (node (lf 136904835916005) (lf 1130500273425743892) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 9731940489) (lf 10470088732) (lf 6125039693076896153626) (lf 9731940489)) (node (lf 1433647) (lf 11275026472) (lf 1433647) (lf 1433647)) (node (lf 12544182333624451366932) (lf 1008911876090445888) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 132507192058063) (lf 1130511270421233712) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 50029859676187) (lf 123154631229494) (lf 7969786166841337839658) (lf 50029859676187)) (node (lf 3691405351) (lf 9150503889449974857772) (lf 3691405351) (lf 3691405351)) (node (lf 794709) (lf 9150539935839179931724) (lf 794709) (lf 794709)) (node (lf 8121147495) (lf 6125012661583527231496) (lf 8121147495) (lf 8121147495))) (node (node (lf 1008911880453062800) (lf 139647037456474) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8338874188302428700867) (lf 954862083089530932) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603338648727339076) (lf 1080990361923141722) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3244303) (lf 8781695088973470040072) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 548869) (lf 3227927) (lf 6124985642184786214924) (lf 548869)) (node (lf 11208532131) (lf 1053968763756265479) (lf 11208532131) (lf 11208532131)) (node (lf 11953940561512599404548) (lf 8265105214304626065460) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 128108474425541) (lf 1144042956669141082) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 614411) (lf 3408215) (lf 7453250299084138692628) (lf 614411)) (node (lf 57727112224777) (lf 1035913683048022044) (lf 57727112224777) (lf 57727112224777)) (node (lf 1062963875027697860) (lf 136347495645238) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 136905372803301) (lf 1130488178931875862) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11879456905) (lf 85771235835932) (lf 8191102050933888303130) (lf 11879456905)) (node (lf 7449468971) (lf 131952670539816) (lf 7449468971) (lf 7449468971)) (node (lf 1098997070630109380) (lf 1144019866924826688) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 131407411994831) (lf 1130525564072607792) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 85232590831888008332066826) (lf 131950724382774) (lf 7674755355251759988778) (lf 85232590831888008332066826)) (node (lf 3691421737) (lf 9150539918246993887276) (lf 3691421737) (lf 3691421737)) (node (lf 630813) (lf 1035940071327088716) (lf 630813) (lf 630813)) (node (lf 8523800631) (lf 6051252706886319079432) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1204363) (lf 3162411) (lf 7231799293808627335180) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 756690505345335324) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12027664488512300269574) (lf 9150593965840568942644) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61029808365639) (lf 9371999957110039068772) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 112710479093893) (lf 3309929) (lf 7453205264187376533526) (lf 112710479093893)) (node (lf 1044931881915957412) (lf 7822194198753371848744) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14027448523) (lf 1144046255204073526) (lf 14027448523) (lf 14027448523)) (node (lf 131407546245347) (lf 1130494776270176282) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 12013756563) (lf 1035920282332479528) (lf 7453250305681208459296) (lf 12013756563)) (node (lf 91882494649641645491191848) (lf 1144006672785293352) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 119311441649815) (lf 14227816532) (lf 119311441649815) (lf 119311441649815)) (node (lf 1657386792662138960) (lf 1130525566220091472) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 88521223397517) (lf 1116998269764829248) (lf 8191327254005001420868) (lf 88521223397517)) (node (lf 8120705065) (lf 8634103141776224976940) (lf 8120705065) (lf 8120705065)) (node (lf 123710025162911) (lf 1026937269984641108) (lf 123710025162911) (lf 123710025162911)) (node (lf 136905708437720) (lf 8191093033839028895752) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 4630683653) (lf 3391797) (lf 8560054939110678544396) (lf 4630683653)) (node (lf 8412526040113757855906) (lf 954848888547098652) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 58829979639883) (lf 14227767350) (lf 58829979639883) (lf 58829979639883)) (node (lf 127008828350631) (lf 1130511267736879112) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81605370723245044590002182) (lf 3539313) (lf 8191102048734865047574) (lf 81605370723245044590002182)) (node (lf 6862972516324592599178) (lf 8633886966795087544360) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12396716473473078771728) (lf 1008908577555562554) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 15906726093) (lf 1130517866417356832) (lf 15906726093) (lf 15906726093))) (node (node (lf 954848892909928580) (lf 1116987274648551468) (lf 7453277329477995986980) (lf 954848892909928580)) (node (lf 106114751733905) (lf 8264952087519248678956) (lf 106114751733905) (lf 106114751733905)) (node (lf 66526963769431) (lf 15435874394) (lf 66526963769431) (lf 66526963769431)) (node (lf 1085498367919390896) (lf 5682263782215928414216) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10805829783) (lf 16107233392) (lf 8781695132953935151192) (lf 10805829783)) (node (lf 17114341535) (lf 1026919677798301748) (lf 17114341535) (lf 17114341535)) (node (lf 53332287299617) (lf 9372026969911710318676) (lf 53332287299617) (lf 53332287299617)) (node (lf 17114783967) (lf 7674611221371986198536) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 1122439) (lf 3211591) (lf 7305586274501646270484) (lf 1122439)) (node (lf 1384489) (lf 123155772080156) (lf 1384489) (lf 1384489)) (node (lf 44535388921925) (lf 963886874261880886) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129454243881) (lf 1130496974353940492) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1187857) (lf 3408255) (lf 8191264178321450680342) (lf 1187857)) (node (lf 130303739125925) (lf 8855274917277769089064) (lf 130303739125925) (lf 130303739125925)) (node (lf 6107619411) (lf 131954281152576) (lf 6107619411) (lf 6107619411)) (node (lf 61030076833871) (lf 1130517866820010022) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5972959255) (lf 1116991672695062580) (lf 8191237165519779430438) (lf 5972959255)) (node (lf 12550824083) (lf 864785692495446060) (lf 12550824083) (lf 12550824083)) (node (lf 6376087627) (lf 136354877866086) (lf 6376087627) (lf 6376087627)) (node (lf 2056371) (lf 6272568599774962565128) (lf 2056371) (lf 2056371))) (node (node (lf 106113677910173) (lf 117656804606038) (lf 106113677910173) (lf 106113677910173)) (node (lf 5033730115) (lf 123157382692916) (lf 5033730115) (lf 5033730115)) (node (lf 15772459235) (lf 1026943867054456922) (lf 15772459235) (lf 15772459235)) (node (lf 3211529) (lf 7969903241739952013320) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286739) (lf 3244315) (lf 7305577262904345001996) (lf 286739)) (node (lf 11476983971) (lf 1080992560946429959) (lf 11476983971) (lf 11476983971)) (node (lf 125908377247941) (lf 9371909858729212428340) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307766132901) (lf 9150612004428334268512) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1663115) (lf 3318163) (lf 7969903248337021779988) (lf 1663115)) (node (lf 7046766601) (lf 9150593952646429409308) (lf 7046766601) (lf 7046766601)) (node (lf 1062963875027648652) (lf 1053965465221333046) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1117024664621465828) (lf 1130494776001740822) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 14027202705) (lf 1080949681804935196) (lf 7969885237237047148570) (lf 14027202705)) (node (lf 1450159) (lf 918826689000734760) (lf 1450159) (lf 1450159)) (node (lf 1098997070629994644) (lf 9371999937318829768768) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 140203773452495) (lf 1130534361507938372) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 6862900449933387776138) (lf 12483387450) (lf 7453376415266868084784) (lf 6862900449933387776138)) (node (lf 532535) (lf 9150548925446248644652) (lf 532535) (lf 532535)) (node (lf 53332690034719) (lf 8486511192379956658252) (lf 53332690034719) (lf 53332690034719)) (node (lf 17114800375) (lf 7453205256490795139080) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1597587) (lf 3309867) (lf 6125012663782550487052) (lf 1597587)) (node (lf 125905424130211) (lf 7895981168451274506268) (lf 125905424130211) (lf 125905424130211)) (node (lf 98531217821735768159698950) (lf 9371999930721760002100) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214782563847118798918) (lf 9372026982006338224234) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7527046280383705464964) (lf 3441003) (lf 8560009908611962896406) (lf 7527046280383705464964)) (node (lf 1400875) (lf 8633850937998068514856) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 116560715481146) (lf 13893198023) (lf 13893198023)) (node (lf 130307900137643) (lf 1130512368456482842) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 3557007381) (lf 1053934681110429736) (lf 8191237162221244547104) (lf 3557007381)) (node (lf 97318524526761) (lf 8855473075661373751336) (lf 97318524526761) (lf 97318524526761)) (node (lf 135804653068439) (lf 128657088397396) (lf 135804653068439) (lf 135804653068439)) (node (lf 132507192107241) (lf 1130534363252768862) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 87971467575444) (lf 14228185172) (lf 8781560015069509140550) (lf 87971467575444)) (node (lf 1531963) (lf 8855473077860397006892) (lf 1531963) (lf 1531963)) (node (lf 140202699579551) (lf 1117009263874228308) (lf 140202699579551) (lf 140202699579551)) (node (lf 2056427) (lf 6494001586253917896712) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074084997) (lf 3359035) (lf 7674755338759085572108) (lf 11074084997)) (node (lf 1368103) (lf 837755298638151708) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 15301640246) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135805189808295) (lf 1130517864806744072) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433745) (lf 3539315) (lf 7674638250666331865110) (lf 1433745)) (node (lf 8633913991695749628042) (lf 11274731560) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 132506252353741) (lf 8855473085556978401338) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175177901) (lf 1130496975964553252) (lf 16175177901) (lf 16175177901))) (node (node (lf 1237015) (lf 98965106638900) (lf 7969885242734605287460) (lf 1237015)) (node (lf 7084346957107568115856) (lf 954857684640120876) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6510288981) (lf 17046683738) (lf 6510288981) (lf 6510288981)) (node (lf 1666396739890462770) (lf 6493920521460625080328) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1302683) (lf 17046757502) (lf 1302683) (lf 1302683)) (node (lf 139650863153326) (lf 1144013269854765108) (lf 139650863153326) (lf 139650863153326)) (node (lf 123710025113761) (lf 1035945568885227606) (lf 123710025113761) (lf 123710025113761)) (node (lf 3187075) (lf 8191147077034557440008) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3342663) (lf 8191029990041315360788) (lf 1122313)) (node (lf 57727112241189) (lf 131951865233436) (lf 57727112241189) (lf 57727112241189)) (node (lf 5167996941) (lf 1053958868151468086) (lf 5167996941) (lf 5167996941)) (node (lf 66527500738601) (lf 1130517865075179532) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5435957261) (lf 3539327) (lf 8191327228716233981974) (lf 5435957261)) (node (lf 130304007577741) (lf 864783493472190504) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916691) (lf 9150503900445091135552) (lf 14295916691) (lf 14295916691)) (node (lf 110621361578709332299202606) (lf 1130500274902138922) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 172041) (lf 442379) (lf 8560199068592405823526) (lf 172041)) (node (lf 3557072917) (lf 11543461932) (lf 3557072917) (lf 3557072917)) (node (lf 52232909905947) (lf 139653681234026) (lf 52232909905947) (lf 52232909905947)) (node (lf 9224480056518695862450) (lf 7453160220494521352200) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 123705863938193) (lf 1144031962157006934) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161584323) (lf 131953475846196) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 1117015860944044122) (lf 15504007363) (lf 15504007363)) (node (lf 3178765) (lf 7969930263337716285448) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3277089) (lf 8191020978444014092300) (lf 1138821)) (node (lf 15235113123) (lf 1144050654123114616) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276964839618) (lf 1053941275965472820) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9003074085041039229092) (lf 9371981940512506298464) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 42334217805837) (lf 3375461) (lf 6272586621870053474326) (lf 42334217805837)) (node (lf 97318121824393) (lf 8855491083462813499420) (lf 97318121824393) (lf 97318121824393)) (node (lf 6376005711) (lf 1035953265466703926) (lf 6376005711) (lf 6376005711)) (node (lf 1117024664621465768) (lf 1103492969447112726) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1812127763) (lf 774711504212951080) (lf 8560262112390119358490) (lf 1812127763)) (node (lf 16040452267) (lf 8265096200508301541416) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 123158993305676) (lf 52232641372183) (lf 52232641372183)) (node (lf 9372026984762365821102) (lf 1130522267014070342) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 837756402512576650) (lf 1080966174479351866) (lf 8191264192615101841456) (lf 837756402512576650)) (node (lf 991287) (lf 1053936877918961708) (lf 991287) (lf 991287)) (node (lf 69825364451415) (lf 9371954907919625748556) (lf 69825364451415) (lf 69825364451415)) (node (lf 17114783959) (lf 8781370829800298774536) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 872488965) (lf 3522861) (lf 6272613637970259607564) (lf 872488965)) (node (lf 125905692598437) (lf 7084360458003596869660) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023109831) (lf 12885426230) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805726957799) (lf 1130485978969063432) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 253969) (lf 3285391) (lf 7453223278585886048278) (lf 253969)) (node (lf 58827831894059) (lf 810740295527727144) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714439) (lf 139650460008506) (lf 16040714439) (lf 16040714439)) (node (lf 129207851638955) (lf 1130525562596212762) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 99516339626131) (lf 954857688331354156) (lf 6272640672762163413028) (lf 99516339626131)) (node (lf 132503030849705) (lf 9150666016837537234984) (lf 132503030849705) (lf 132503030849705)) (node (lf 9076798002144061571222) (lf 14362034262) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507192074417) (lf 6051162634893771505672) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1302559) (lf 15033491552) (lf 8781695123058330501190) (lf 1302559)) (node (lf 12550824107) (lf 9372026947921477763116) (lf 12550824107) (lf 12550824107)) (node (lf 1144037465621381278) (lf 8634085149367948017748) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 16779215084) (lf 7969741112153366380552) (lf 16779215084) (lf 16779215084)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 8781695091172493295628) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 7822284264148849655836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206509461699) (lf 16643981366) (lf 129206509461699) (lf 129206509461699)) (node (lf 9076843046387410583718) (lf 1130534357481406472) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695883) (lf 3424633) (lf 7969876227838769135638) (lf 1695883)) (node (lf 24741897609229) (lf 1008898681950617640) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898670284) (lf 9372026955618059157562) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8855504637150434525356) (lf 1130525563267301412) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 963857191810515078) (lf 12080734260) (lf 6494019617145101828134) (lf 963857191810515078)) (node (lf 1466419) (lf 1035922479140749356) (lf 1466419) (lf 1466419)) (node (lf 136903762043093) (lf 131956428636256) (lf 136903762043093) (lf 136903762043093)) (node (lf 2007251) (lf 7674512142180183867400) (lf 2007251) (lf 2007251))) (node (node (lf 1826975) (lf 1008918475777507404) (lf 1826975) (lf 1826975)) (node (lf 139650460401822) (lf 7822284277342989189172) (lf 139650460401822) (lf 139650460401822)) (node (lf 123709957996704) (lf 8412724221582542372950) (lf 123709957996704) (lf 123709957996704)) (node (lf 3252619) (lf 7674728314962298044424) (lf 3252619) (lf 3252619)))) (node (node (node (lf 756683911430455428) (lf 3260747) (lf 6272586620770541846548) (lf 756683911430455428)) (node (lf 2751782921) (lf 8265060165114212745244) (lf 2751782921) (lf 2751782921)) (node (lf 114912724082829) (lf 117653784674358) (lf 114912724082829) (lf 114912724082829)) (node (lf 13282196226605860044840) (lf 1130488178797658132) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 3288604689) (lf 810733704162213916) (lf 8781650060673777647638) (lf 3288604689)) (node (lf 1062946280693907596) (lf 112161460944936) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1744981) (lf 8634031095177303195712) (lf 1744981) (lf 1744981)) (node (lf 132507192090831) (lf 1130525563669954602) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 729097) (lf 117657073008694) (lf 8781650069469870669862) (lf 729097)) (node (lf 134152566751380) (lf 136350985551916) (lf 134152566751380) (lf 134152566751380)) (node (lf 745557) (lf 8265096220299510841420) (lf 745557) (lf 745557)) (node (lf 2007221) (lf 8559964864919107715080) (lf 2007221) (lf 2007221))) (node (node (lf 1008894837821505680) (lf 128652189450330) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15235342531) (lf 918833286070501428) (lf 15235342531) (lf 15235342531)) (node (lf 8634112179769926238370) (lf 1117018059967332442) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326221) (lf 8560262102494514708488) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 5903633720499123699724) (lf 1138823)) (node (lf 55528357437477) (lf 7084306414808068325404) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670172895966150788) (lf 8412724202890844700724) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 9372026976508780085344) (lf 1892455) (lf 1892455))) (node (node (lf 95118293082253) (lf 3539301) (lf 6125039690877872898070) (lf 95118293082253)) (node (lf 128104984289445) (lf 774711498508697640) (lf 128104984289445) (lf 128104984289445)) (node (lf 7449731147) (lf 1080992560946430006) (lf 7449731147) (lf 7449731147)) (node (lf 1630363545429098570) (lf 1130531059885998102) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14161191059) (lf 92368305307688) (lf 8781388857392947822624) (lf 14161191059)) (node (lf 1450033) (lf 1035920280117788712) (lf 1450033) (lf 1450033)) (node (lf 122610110881991) (lf 131955086458956) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129856913489) (lf 1130517869235929162) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 15944730714125) (lf 954868683179196480) (lf 8781623053369664536624) (lf 15944730714125)) (node (lf 434217) (lf 8412724198492798189612) (lf 434217) (lf 434217)) (node (lf 105785658228184424395685918) (lf 8634040113371674230868) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 8121032793) (lf 7231862342004387381256) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1409392645) (lf 3260721) (lf 8560027917512914272268) (lf 1409392645)) (node (lf 99517413499013) (lf 8264952078723155656732) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575865442438) (lf 1008911876090232886) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 135805324288167) (lf 1130493675550572552) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 385031) (lf 3408241) (lf 6494001593950499291158) (lf 385031)) (node (lf 90068884532267569981440010) (lf 810740297943646248) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62128917192781) (lf 9371864826031473524794) (lf 62128917192781) (lf 62128917192781)) (node (lf 9224435015574619766954) (lf 1130496975696117792) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 117108525670533) (lf 94567328858156) (lf 8781397866791225835556) (lf 117108525670533)) (node (lf 132503030833321) (lf 98967589650476) (lf 132503030833321) (lf 132503030833321)) (node (lf 1777753) (lf 136353804124246) (lf 1777753) (lf 1777753)) (node (lf 132507057660081) (lf 7231754255613330292744) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2080595991) (lf 15435874315) (lf 8781623070961850581072) (lf 2080595991)) (node (lf 12953542831) (lf 954862082686631988) (lf 12953542831) (lf 12953542831)) (node (lf 6510338129) (lf 8855473099850629562452) (lf 6510338129) (lf 6510338129)) (node (lf 210015244697694) (lf 6494019600652427411464) (lf 210015244697694) (lf 210015244697694)))) (node (node (node (lf 73735) (lf 3195205) (lf 6124994653782087483412) (lf 73735)) (node (lf 8486285992611741450374) (lf 112160655638556) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053955576194228362) (lf 1008918473160097846) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 62129454243941) (lf 1130488178260787212) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1433759) (lf 3219847) (lf 7969885235038023893014) (lf 1433759)) (node (lf 97318390292645) (lf 1144006672784998440) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080987069898653840) (lf 12885639232) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 62129856929871) (lf 1130511269750145062) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1543675913) (lf 963869285632622644) (lf 7453277330577507614758) (lf 1543675913)) (node (lf 12550840499) (lf 8412553061706957799468) (lf 12550840499) (lf 12550840499)) (node (lf 136354006221012) (lf 131956697071716) (lf 136354006221012) (lf 136354006221012)) (node (lf 2023635) (lf 5682272789415183171592) (lf 2023635) (lf 2023635))) (node (node (lf 4362346525) (lf 116557561413716) (lf 4362346525) (lf 4362346525)) (node (lf 12953460897) (lf 112162266251316) (lf 12953460897) (lf 12953460897)) (node (lf 6913040483) (lf 8634112172065223917654) (lf 6913040483) (lf 6913040483)) (node (lf 3416479) (lf 7969885227341442498568) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1138699) (lf 3244369) (lf 7453223277486374420500) (lf 1138699)) (node (lf 26940786647049) (lf 8265096193911231774748) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306155323589) (lf 125351037190198) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108608659625) (lf 1103492969312894996) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10805715085) (lf 10470121500) (lf 6272613645666841002010) (lf 10805715085)) (node (lf 3288719403) (lf 123156577386536) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530437) (lf 1026926274868363328) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192058031) (lf 1130512369932877872) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 32437539397651) (lf 125353654517814) (lf 8560081977201117233194) (lf 32437539397651)) (node (lf 3691307031) (lf 954857685043019820) (lf 3691307031) (lf 3691307031)) (node (lf 794701) (lf 9371900864724097204300) (lf 794701) (lf 794701)) (node (lf 8121147479) (lf 6493947543058389352456) (lf 8121147479) (lf 8121147479))) (node (node (lf 1335331) (lf 1117015862219309152) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 8265096207105371308084) (lf 1613893) (lf 1613893)) (node (lf 1603338648727339044) (lf 1117019159478976602) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3260687) (lf 5534689831825006821388) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 286727) (lf 3277079) (lf 6272559594774731063308) (lf 286727)) (node (lf 11476967587) (lf 1053968765970890854) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 8486466143189543338036) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108474425509) (lf 1117024657037197402) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1155211) (lf 3490135) (lf 7453277320681902964756) (lf 1155211)) (node (lf 3288670217) (lf 1053928081825939484) (lf 3288670217) (lf 3288670217)) (node (lf 936861435992506508) (lf 139646433181750) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132506789388457) (lf 1103469879702585366) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14026940553) (lf 1008892087766876188) (lf 7453250302382673575962) (lf 14026940553)) (node (lf 7449468967) (lf 136350717116456) (lf 7449468967) (lf 7449468967)) (node (lf 1098997070630109332) (lf 8634103152771341254720) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 131407411994799) (lf 1130531061630828592) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 85232590957989897410068490) (lf 136348502523958) (lf 7969903260431649685546) (lf 85232590957989897410068490)) (node (lf 450613) (lf 963864884297777196) (lf 450613) (lf 450613)) (node (lf 1826911) (lf 1053954470105006156) (lf 1826911) (lf 1826911)) (node (lf 7986798679) (lf 6125039683181291503624) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1335435) (lf 3195179) (lf 7453160222693544607756) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 9150341751067296202780) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736546106338197510) (lf 9371954894725486215220) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029808365607) (lf 8855491124144743727206) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 112711552966797) (lf 3342697) (lf 7674566193072293806102) (lf 112711552966797)) (node (lf 1044928033423917192) (lf 774711500924616744) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14027448519) (lf 1144050653250650166) (lf 14027448519) (lf 14027448519)) (node (lf 131407546245323) (lf 1130496975293464602) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14161240211) (lf 1035920280117379083) (lf 7453277327278972731424) (lf 14161240211)) (node (lf 91882494582086001678942224) (lf 8634085125178692206632) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804250415255) (lf 123159530176596) (lf 135804250415255) (lf 135804250415255)) (node (lf 1657386792662138928) (lf 1130531063778312272) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 86322065875085) (lf 1116998270033264704) (lf 8560262135479863541828) (lf 86322065875085)) (node (lf 991297) (lf 9150611975841031946284) (lf 991297) (lf 991297)) (node (lf 140202833862863) (lf 1035944469373599828) (lf 140202833862863) (lf 140202833862863)) (node (lf 1121531563521933528) (lf 8560027915313891016712) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 4630814725) (lf 3424565) (lf 7453277316283856453644) (lf 4630814725)) (node (lf 8412490009117514285188) (lf 1008892084880850972) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99739700883462732043010058) (lf 14362001462) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805726941383) (lf 1130512367248523272) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187979) (lf 3359091) (lf 6494019608349008805910) (lf 1187979)) (node (lf 8633859947400709554314) (lf 9150395800859894513704) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123709085573325) (lf 1035930175722438714) (lf 123709085573325) (lf 123709085573325)) (node (lf 15906726061) (lf 1130525562998865952) (lf 15906726061) (lf 15906726061))) (node (node (lf 954862087519248530) (lf 1116987274916986924) (lf 7969786163542802956324) (lf 954862087519248530)) (node (lf 132504104607913) (lf 8486313016404165951532) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510288983) (lf 15704342618) (lf 6510288983) (lf 6510288983)) (node (lf 1085498367650955440) (lf 5903624711100845686792) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1319071) (lf 16107266160) (lf 1319071) (lf 1319071)) (node (lf 17114292399) (lf 1053941275965177908) (lf 17114292399) (lf 17114292399)) (node (lf 12986944728738332016672) (lf 9372062998708729348180) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 17114718431) (lf 8560054936911655288840) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1237127) (lf 3227975) (lf 7453160227091591118868) (lf 1237127)) (node (lf 26940786663461) (lf 125354795368476) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436448843) (lf 116554273030198) (lf 5436448843) (lf 5436448843)) (node (lf 66527500754985) (lf 1130500272888872972) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1140957193) (lf 3441023) (lf 7969930271034297679894) (lf 1140957193)) (node (lf 130303739125901) (lf 9371783751342576058408) (lf 130303739125901) (lf 130303739125901)) (node (lf 5839151123) (lf 136352327729216) (lf 5839151123) (lf 5839151123)) (node (lf 69826438324303) (lf 1130525563401519142) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 188425) (lf 1116991672963498036) (lf 7969885243834116915238) (lf 188425)) (node (lf 837768498751226002) (lf 112161729380396) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6376087579) (lf 139653412798566) (lf 6376087579) (lf 6376087579)) (node (lf 1859795) (lf 6493929528659879837704) (lf 1859795) (lf 1859795))) (node (node (lf 123705863954589) (lf 117657073041494) (lf 123705863954589) (lf 123705863954589)) (node (lf 5033746499) (lf 125356405981236) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 1035951066443415642) (lf 15369789635) (lf 15369789635)) (node (lf 3227913) (lf 8191264170624869285896) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548899) (lf 3277083) (lf 7453151215494289850380) (lf 548899)) (node (lf 12013854883) (lf 1080992562758418538) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289221) (lf 1008905279020679220) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108474179749) (lf 9371972933313251541088) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1155085) (lf 3342687) (lf 8191264177221939052564) (lf 1155085)) (node (lf 97318121824421) (lf 8634112140179386712092) (lf 97318121824421) (lf 97318121824421)) (node (lf 1695823) (lf 1080987063388209206) (lf 1695823) (lf 1695823)) (node (lf 9150666052579048063144) (lf 1130496975025029142) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7674638256168252833928) (lf 1116978478823964700) (lf 8191246166121964421146) (lf 7674638256168252833928)) (node (lf 16040468655) (lf 8633995053186144632872) (lf 16040468655) (lf 16040468655)) (node (lf 1761367) (lf 116561923440716) (lf 1761367) (lf 1761367)) (node (lf 9372026984762366017742) (lf 1130514570432561222) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 711654513434574986) (lf 102263910252602) (lf 7969885249331675054128) (lf 711654513434574986)) (node (lf 8120705079) (lf 1008900880974168108) (lf 8120705079) (lf 8120705079)) (node (lf 53332690001999) (lf 8634085144969901506636) (lf 53332690001999) (lf 53332690001999)) (node (lf 16712130791) (lf 7969714090555602108424) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1597603) (lf 3375405) (lf 6272586616372495335436) (lf 1597603)) (node (lf 99517413499043) (lf 774704903854850076) (lf 99517413499043) (lf 99517413499043)) (node (lf 118211393151171) (lf 12482723894) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563847118798886) (lf 1130480481410842632) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7527046286980976582794) (lf 3457387) (lf 8781370837496880168982) (lf 7527046286980976582794)) (node (lf 32438747504683) (lf 8855211866882985787432) (lf 32438747504683) (lf 32438747504683)) (node (lf 14966972619) (lf 12482986042) (lf 14966972619) (lf 14966972619)) (node (lf 131407411962059) (lf 1103492969715548186) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5704491029) (lf 1080956278874701864) (lf 8560172043696106668064) (lf 5704491029)) (node (lf 106114751783085) (lf 8855491090059883266088) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804116066455) (lf 131955623329876) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507192107217) (lf 5460866824533992112136) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 87971467575436) (lf 14362402902) (lf 8560262136579375169606) (lf 87971467575436)) (node (lf 32439015923739) (lf 9371981911925203976236) (lf 32439015923739) (lf 32439015923739)) (node (lf 1144037465621446862) (lf 1144030862041104468) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 2056379) (lf 7305658325498614562824) (lf 2056379) (lf 2056379)))) (node (node (node (lf 13221568645) (lf 3440955) (lf 7969903243938975268876) (lf 13221568645)) (node (lf 88858040197222780681601030) (lf 8264979100320919928860) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 113813212455107) (lf 15435874358) (lf 113813212455107) (lf 113813212455107)) (node (lf 9076870068535266394310) (lf 1130522262853320712) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1695889) (lf 3252619) (lf 7969786155846221561878) (lf 1695889)) (node (lf 1417261) (lf 918826688061030440) (lf 1417261) (lf 1417261)) (node (lf 123709085556881) (lf 9371981919621785370682) (lf 123709085556881) (lf 123709085556881)) (node (lf 15906676941) (lf 1130500274499485732) (lf 15906676941) (lf 15906676941))) (node (node (lf 5838921751) (lf 98965375074356) (lf 7674755351953225105444) (lf 5838921751)) (node (lf 8855234388183685070992) (lf 94564040228908) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8120901717) (lf 125359358771296) (lf 8120901717) (lf 8120901717)) (node (lf 2023669) (lf 7231790284410349322248) (lf 2023669) (lf 2023669))) (node (node (lf 14966579355) (lf 954875280517398604) (lf 14966579355) (lf 14966579355)) (node (lf 139650863153310) (lf 102266661453876) (lf 139650863153310) (lf 139650863153310)) (node (lf 123709622460577) (lf 1053959967663145046) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195139) (lf 8560081958509419560968) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740061023700435124228) (lf 3162443) (lf 8781325800401094754324) (lf 9740061023700435124228)) (node (lf 3288670247) (lf 136349911810076) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 1080980466318344246) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642281) (lf 1130525561656688652) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2214731785) (lf 9328869383) (lf 8560262110191096102934) (lf 2214731785)) (node (lf 130303739076749) (lf 8265006128515753967656) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134467) (lf 7896161332227578953792) (lf 14430134467) (lf 14430134467)) (node (lf 110621361574202983892762670) (lf 1130512369530224682) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 729109) (lf 116557292929078) (lf 8191291208715307974694) (lf 729109)) (node (lf 1387137825643986964) (lf 123156845821996) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232909840411) (lf 136355548954736) (lf 52232909840411) (lf 52232909840411)) (node (lf 2040053) (lf 7674521149379438624776) (lf 2040053) (lf 2040053))) (node (node (lf 123708011454621) (lf 1144031962425442390) (lf 123708011454621) (lf 123708011454621)) (node (lf 15235326147) (lf 136351522422836) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 1144037459110920282) (lf 15504007331) (lf 15504007331)) (node (lf 3195149) (lf 8191291192222633558024) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 8559955859918876213260) (lf 1204357)) (node (lf 8338730055520019054755) (lf 6346436651858344083484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 954875284410613892) (lf 1080962874132348980) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9003056068993060733092) (lf 8855491120846208843872) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 80999653353768227677749252) (lf 3391845) (lf 6493947550754970746902) (lf 80999653353768227677749252)) (node (lf 128104984289447) (lf 9150638988642703196188) (lf 128104984289447) (lf 128104984289447)) (node (lf 7449747535) (lf 1053968763756265526) (lf 7449747535) (lf 7449747535)) (node (lf 1117024664621449384) (lf 1130514567211335702) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 10134659219) (lf 810740300963545128) (lf 8781695098869074690074) (lf 10134659219)) (node (lf 1433767) (lf 8634031081983163662376) (lf 1433767) (lf 1433767)) (node (lf 103367511432038939215151126) (lf 125358016593996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9372026984762097385646) (lf 1130525565549002822) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1286173) (lf 1116994971498381370) (lf 8560199074089963962416) (lf 1286173)) (node (lf 4362510377) (lf 1080958476085837868) (lf 4362510377) (lf 4362510377)) (node (lf 69825364451359) (lf 9150639015030982262860) (lf 69825364451359) (lf 69825364451359)) (node (lf 16577781975) (lf 6125057697579801018376) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1409359877) (lf 3178801) (lf 7453205258689818394636) (lf 1409359877)) (node (lf 99517145063557) (lf 98966515908636) (lf 99517145063557) (lf 99517145063557)) (node (lf 963883583311200390) (lf 918839882200645686) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407277777095) (lf 1130488177992351752) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 385041) (lf 3309935) (lf 7969732112650693017622) (lf 385041)) (node (lf 90067113590792198824411146) (lf 7084360464600666636328) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040845519) (lf 8486421110491804434490) (lf 16040845519) (lf 16040845519)) (node (lf 9224444023324234498250) (lf 1130531060154433562) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 117108525670547) (lf 963864887586111532) (lf 6494001601647080685604) (lf 117108525670547)) (node (lf 132504104607919) (lf 9372026945722454507560) (lf 132504104607919) (lf 132504104607919)) (node (lf 9076770979996205891734) (lf 123159664394326) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132507191877809) (lf 6124949611188743929864) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214846491) (lf 15301927012) (lf 8560262138778398425162) (lf 2214846491)) (node (lf 12550824091) (lf 864790088797044788) (lf 12550824091) (lf 12550824091)) (node (lf 9371954918370892693662) (lf 8855446078252865290324) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 2089087) (lf 8191102041038283653128) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074183301) (lf 3522881) (lf 5682272796012252938260) (lf 11074183301)) (node (lf 127004935774371) (lf 864776896402423836) (lf 127004935774371) (lf 127004935774371)) (node (lf 1053955576194228418) (lf 17046683702) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 9076870068535266164902) (lf 1103463281961631756) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1302663) (lf 3449251) (lf 8191237156723686408214) (lf 1302663)) (node (lf 26941055082509) (lf 1053934678895411240) (lf 26941055082509) (lf 26941055082509)) (node (lf 1008921229322190992) (lf 112163071557696) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1957999) (lf 1130534359360454692) (lf 1957999) (lf 1957999))) (node (node (lf 117657878806662) (lf 918833289358835764) (lf 7453250308979743342630) (lf 117657878806662)) (node (lf 3691421747) (lf 1053936877918666796) (lf 3691421747) (lf 3691421747)) (node (lf 136904298930391) (lf 136354475212896) (lf 136904298930391) (lf 136904298930391)) (node (lf 2007219) (lf 7969660047360073564168) (lf 2007219) (lf 2007219))) (node (node (lf 1318945) (lf 1008918476045942860) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 864790090541957172) (lf 1581121) (lf 1581121)) (node (lf 1013431976446263456) (lf 8486511197877514797142) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3285391) (lf 8560172030501967134728) (lf 3285391) (lf 3285391)))) (node (node (node (lf 92368171745412) (lf 3342667) (lf 7453178241490100633620) (lf 92368171745412)) (node (lf 7046766631) (lf 8633995046589074866204) (lf 7046766631) (lf 7046766631)) (node (lf 130305886871749) (lf 1008923970718318646) (lf 130305886871749) (lf 130305886871749)) (node (lf 13282196226605860028456) (lf 1130491477332590612) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 5436088337) (lf 85771235541020) (lf 8781695096670051434518) (lf 5436088337)) (node (lf 1062944631225090188) (lf 116559507521576) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5973385285) (lf 9150539929242110165056) (lf 5973385285) (lf 5973385285)) (node (lf 132507192090799) (lf 1130531061228175402) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1269787) (lf 9060433974) (lf 8781695105466144456742) (lf 1269787)) (node (lf 1098977826827436180) (lf 918828888023990316) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 745549) (lf 8486457149184428113996) (lf 745549) (lf 745549)) (node (lf 2023543) (lf 8781325793804024987656) (lf 2023543) (lf 2023543))) (node (node (lf 1008911880453079196) (lf 136348502523994) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14161633475) (lf 8265060178308352278580) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 1144039658134208602) (lf 1876069) (lf 1876069)) (node (lf 3162383) (lf 8781623031379431981064) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 6051207673089068548108) (lf 1204359)) (node (lf 55528894308389) (lf 92369446043676) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026937276964839556) (lf 8486511179185817124916) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61029942616135) (lf 9372063005305799114848) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112710479126669) (lf 3424615) (lf 6272613643467817746454) (lf 112710479126669)) (node (lf 128104447385737) (lf 6862963506918730334248) (lf 128104447385737) (lf 128104447385737)) (node (lf 6375989319) (lf 1117021358502264886) (lf 6375989319) (lf 6375989319)) (node (lf 1630363545429098538) (lf 1130534358420930582) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10403111059) (lf 11275395112) (lf 6272640670563140157472) (lf 10403111059)) (node (lf 62126769446957) (lf 1053934678895706152) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804653084887) (lf 136353133035596) (lf 135804653084887) (lf 135804653084887)) (node (lf 62129856913457) (lf 1130525565817438282) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 18143888187405) (lf 105562176700480) (lf 8781650074967428808752) (lf 18143888187405)) (node (lf 8120606761) (lf 8486511174787770613804) (lf 8120606761) (lf 8120606761)) (node (lf 105785658223678075989245982) (lf 8855401042256591503444) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 1693419988264484952) (lf 7305649318299359805448) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 2483134469) (lf 3309873) (lf 7453232280287582666764) (lf 2483134469)) (node (lf 125906229502117) (lf 864776894657511452) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489704943750) (lf 1026926274868150326) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608413863) (lf 1130494775062216712) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 385055) (lf 3441009) (lf 7453232285785140805654) (lf 385055)) (node (lf 102816082665643) (lf 8264952085320225423400) (lf 102816082665643) (lf 102816082665643)) (node (lf 12396644407632502292496) (lf 954865381624414266) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 9224444022773874507946) (lf 1130500274231050272) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 117110136348821) (lf 1035922481624170540) (lf 7453250307880231714852) (lf 117110136348821)) (node (lf 106114751766673) (lf 7822230229749414133804) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348821) (lf 139652339056726) (lf 53332287348821) (lf 53332287348821)) (node (lf 132506789224625) (lf 7453115184498247565320) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6375596059) (lf 15436177510) (lf 8781695128555888640080) (lf 6375596059)) (node (lf 12953542815) (lf 963869282075590708) (lf 12953542815) (lf 12953542815)) (node (lf 53332690018385) (lf 9150639019429028773972) (lf 53332690018385) (lf 53332690018385)) (node (lf 210015244632158) (lf 7231889363602151653384) (lf 210015244632158) (lf 210015244632158)))) (node (node (node (lf 188423) (lf 3227973) (lf 6272568606372032331796) (lf 188423)) (node (lf 1035920284480454790) (lf 116558702215196) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1053954476615417994) (lf 1035940071326974006) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 66527500755045) (lf 1130491476795719692) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695903) (lf 3416479) (lf 8191246163922941165590) (lf 1695903)) (node (lf 97318390292621) (lf 102265856147496) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 123158187999296) (lf 1728595) (lf 1728595)) (node (lf 69826572574823) (lf 1130512369261789222) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 188437) (lf 98965106933812) (lf 7969786164642314584102) (lf 188437)) (node (lf 12148170915) (lf 8486340038001930223660) (lf 12148170915) (lf 12148170915)) (node (lf 136354476007638) (lf 136354743648356) (lf 136354476007638) (lf 136354476007638)) (node (lf 2023603) (lf 5903633718300100444168) (lf 2023603) (lf 2023603))) (node (node (lf 6509830173) (lf 1008922873824018516) (lf 6509830173) (lf 6509830173)) (node (lf 12953452704) (lf 116560312827956) (lf 12953452704) (lf 12953452704)) (node (lf 7181475939) (lf 9371981935014948159574) (lf 7181475939) (lf 7181475939)) (node (lf 3482023) (lf 8191246156226359771144) (lf 3482023) (lf 3482023)))) (node (node (node (lf 106507) (lf 3342673) (lf 8781388850795878055956) (lf 106507)) (node (lf 57727649128485) (lf 8634031075386093895708) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912724033677) (lf 126450683035702) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803303) (lf 1130514567077117972) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11879456909) (lf 918820095219302428) (lf 7453205266386399789082) (lf 11879456909)) (node (lf 3288719399) (lf 125355600674856) (lf 3288719399) (lf 3288719399)) (node (lf 119311307530389) (lf 1053947873035239488) (lf 119311307530389) (lf 119311307530389)) (node (lf 140203907735759) (lf 1130514568956166192) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 50031738724379) (lf 126453166161974) (lf 7453367404769078444074) (lf 50031738724379)) (node (lf 7986405415) (lf 8265096202707324796972) (lf 7986405415) (lf 7986405415)) (node (lf 794653) (lf 963882476483821644) (lf 794653) (lf 794653)) (node (lf 8121147447) (lf 7305604282303086018568) (lf 8121147447) (lf 8121147447))) (node (node (lf 2617548835) (lf 1144037459715145824) (lf 2617548835) (lf 2617548835)) (node (lf 55531042021443) (lf 8855392017465150701620) (lf 55531042021443) (lf 55531042021443)) (node (lf 1603336999258325028) (lf 1144040757645852762) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3293455) (lf 5682263784414951669772) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 286731) (lf 3162395) (lf 6493920523659648335884) (lf 286731)) (node (lf 12013838499) (lf 1080990363466727526) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 8634040095779488186420) (lf 125907840311491) (lf 125907840311491)) (node (lf 125909316706469) (lf 1144046255204073562) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1269899) (lf 3244383) (lf 8781442893991406600212) (lf 1269899)) (node (lf 7046832169) (lf 1116978477548650524) (lf 7046832169) (lf 7046832169)) (node (lf 1062963875027697804) (lf 1026943867054456886) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 136904835899561) (lf 1130491477466808342) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11879587985) (lf 1026906486276390940) (lf 7453277323980437848090) (lf 11879587985)) (node (lf 11879702699) (lf 139649252048936) (lf 11879702699) (lf 11879702699)) (node (lf 9002984002601856041108) (lf 8634112159970596012096) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140203773485263) (lf 1130534360165761072) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 102815008792731) (lf 136348770959414) (lf 8560262121186212380714) (lf 102815008792731)) (node (lf 8120623157) (lf 8265105209906579554348) (lf 8120623157) (lf 8120623157)) (node (lf 53332690034775) (lf 1117004865827717196) (lf 53332690034775) (lf 53332690034775)) (node (lf 7986798647) (lf 7231844327605877866504) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1597579) (lf 3244331) (lf 7674521151578461880332) (lf 1597579)) (node (lf 88255274414891845003001860) (lf 94568469331996) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736550504384708614) (lf 8634103146174271488052) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 65428391780391) (lf 9150639029324633423974) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 6346382602072256233604) (lf 3359083) (lf 7969714098252183502870) (lf 6346382602072256233604)) (node (lf 1044931881915957384) (lf 8412490009113151242280) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14966989007) (lf 105565599039546) (lf 14966989007) (lf 14966989007)) (node (lf 131407546245291) (lf 1130500273828397082) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 7748434236364146507923) (lf 1035920282600914984) (lf 8781442900588476366880) (lf 7748434236364146507923)) (node (lf 91882494649641645491191824) (lf 9150593959243499175976) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122609976631495) (lf 125358553464916) (lf 122609976631495) (lf 122609976631495)) (node (lf 1657386792661942320) (lf 1130534362313244752) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 88521223348365) (lf 13691314252) (lf 8781695121958818873412) (lf 88521223348365)) (node (lf 991273) (lf 9371972904725949218860) (lf 991273) (lf 991273)) (node (lf 140202833862815) (lf 1053958868151517268) (lf 140202833862815) (lf 140202833862815)) (node (lf 136905574121688) (lf 8781388844198808289288) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 9463472261) (lf 3473717) (lf 7969786150348663422988) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 1053928081825644572) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291179273090748661770) (lf 737334) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805726941351) (lf 1103492968507588616) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187975) (lf 3391859) (lf 7453250300183650320406) (lf 1187975)) (node (lf 8633913991695816810634) (lf 9371756729744811786280) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 132505178595533) (lf 9150611983537613340730) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175177957) (lf 1130534359092019232) (lf 16175177957) (lf 16175177957))) (node (node (lf 954862087049461892) (lf 1144008871808172039) (lf 8560081973902582349860) (lf 954862087049461892)) (node (lf 132503030800529) (lf 8633886968994110799916) (lf 132503030800529) (lf 132503030800529)) (node (lf 8120901719) (lf 16107044954) (lf 8120901719) (lf 8120901719)) (node (lf 1085497268139327664) (lf 6124985639985762959368) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14966595743) (lf 16644104312) (lf 14966595743) (lf 14966595743)) (node (lf 17114292383) (lf 1080962874132054068) (lf 17114292383) (lf 17114292383)) (node (lf 123710025179345) (lf 1008923970718351446) (lf 123710025179345) (lf 123710025179345)) (node (lf 1148555360443678942) (lf 7453277314084833198088) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1368199) (lf 3260743) (lf 7674521155976508391444) (lf 1368199)) (node (lf 2751782949) (lf 126454307012636) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921869) (lf 1008922871206674486) (lf 44535388921869) (lf 44535388921869)) (node (lf 66528037642341) (lf 1130512367516958732) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2214731789) (lf 3473791) (lf 8191291199919214952470) (lf 2214731789)) (node (lf 97318390243469) (lf 105564391079976) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430150867) (lf 918839883140268096) (lf 14430150867) (lf 14430150867)) (node (lf 110621361578709332567834670) (lf 1130531060959739942) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 729111) (lf 442375) (lf 8191246172719034187814) (lf 729111)) (node (lf 1482805) (lf 116559775957036) (lf 1482805) (lf 1482805)) (node (lf 6107586635) (lf 131957099724906) (lf 6107586635) (lf 6107586635)) (node (lf 1859763) (lf 7231799291609604079624) (lf 1859763) (lf 1859763))) (node (node (lf 123708011454623) (lf 1008923973604081750) (lf 123708011454623) (lf 123708011454623)) (node (lf 13356277955) (lf 126455917625396) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 1053965465221333082) (lf 15369789603) (lf 15369789603)) (node (lf 3293449) (lf 8560199052099731406856) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326235) (lf 7674512144379207122956) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 1117021359777448042) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311429) (lf 1026919677798596660) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307497435301) (lf 8855473106447699329120) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 24740957921293) (lf 3490145) (lf 5903651740395191353366) (lf 24740957921293)) (node (lf 92919941079177) (lf 8855473069064303984668) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436465227) (lf 1117015860944044086) (lf 5436465227) (lf 5436465227)) (node (lf 1080992019110461608) (lf 1130500273559961622) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1204243) (lf 774711497837576199) (lf 8560199061995336056858) (lf 1204243)) (node (lf 11745452199) (lf 9150503887250951602216) (lf 11745452199) (lf 11745452199)) (node (lf 52232775721031) (lf 117661435084876) (lf 52232775721031) (lf 52232775721031)) (node (lf 9372026984762366017710) (lf 1130517868967493702) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 837756402579759242) (lf 1008908580441292858) (lf 7674755358550294872112) (lf 837756402579759242)) (node (lf 450601) (lf 1026915279752085548) (lf 450601) (lf 450601)) (node (lf 69825498701911) (lf 8855446073854818779212) (lf 69825498701911) (lf 69825498701911)) (node (lf 16712130775) (lf 8191075019440519381000) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 7158066364012550996100) (lf 3391789) (lf 7453178237092054122508) (lf 7158066364012550996100)) (node (lf 125906229436579) (lf 8486276978811053899804) (lf 125906229436579) (lf 125906229436579)) (node (lf 127007486173379) (lf 1035930175722176566) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407277777123) (lf 1130484879457419272) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 7527046286980775231620) (lf 3162479) (lf 6272631657866327261206) (lf 7527046286980775231620)) (node (lf 32438613270563) (lf 9150359772062875484200) (lf 32438613270563) (lf 32438613270563)) (node (lf 16040714443) (lf 126456320278586) (lf 16040714443) (lf 16040714443)) (node (lf 131407411962027) (lf 1130514567479771162) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5704687637) (lf 1116985075893731368) (lf 7969885240535582031904) (lf 5704687637)) (node (lf 132503030849709) (lf 9150638995239772962856) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076798002144061571270) (lf 136353669906516) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507192107185) (lf 5534653800828964536328) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 86321998758028) (lf 1106010) (lf 8781623065464292442182) (lf 86321998758028)) (node (lf 172627285393450) (lf 8855491092258906521644) (lf 172627285393450) (lf 172627285393450)) (node (lf 1008928926440472734) (lf 8412724220483030745172) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 2056429) (lf 7453232278088559411208) (lf 2056429) (lf 2056429)))) (node (node (node (lf 10000375941) (lf 3473723) (lf 8781587004781436207116) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 8633913981795782049820) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129206509478091) (lf 15704342582) (lf 129206509478091) (lf 129206509478091)) (node (lf 9076870068535266394278) (lf 1130525561388253192) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1302667) (lf 3375481) (lf 7453367393773962166294) (lf 1302667)) (node (lf 26941055131685) (lf 954855485616865320) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178579089) (lf 8855491099955487916090) (lf 132505178579089) (lf 132505178579089)) (node (lf 15906676909) (lf 1130512369127571492) (lf 15906676909) (lf 15906676909))) (node (node (lf 84023517546408279781031942) (lf 12080701492) (lf 7969930278730879074340) (lf 84023517546408279781031942)) (node (lf 8855301943827497320592) (lf 1008900880973873196) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8120967257) (lf 126458870415456) (lf 8120967257) (lf 8120967257)) (node (lf 2056437) (lf 7305577260705321746440) (lf 2056437) (lf 2056437))) (node (node (lf 1302679) (lf 963882479772155980) (lf 1302679) (lf 1302679)) (node (lf 1144019870952046750) (lf 7896044232040197341236) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 123709958062288) (lf 1080981565830021206) (lf 123709958062288) (lf 123709958062288)) (node (lf 3219847) (lf 8781442887394336833544) (lf 3219847) (lf 3219847)))) (node (node (node (lf 756683911430455428) (lf 3195211) (lf 6051225691885624573972) (lf 756683911430455428)) (node (lf 26940786663433) (lf 7822338307344378200092) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082885) (lf 1117009263874179126) (lf 114912724082885) (lf 114912724082885)) (node (lf 13282160193960349040680) (lf 1130534357749841932) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 3288473609) (lf 756690508633669660) (lf 8781623039076013375510) (lf 3288473609)) (node (lf 792728653582860428) (lf 8633941009990616088616) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134419) (lf 954868680159297600) (lf 14430134419) (lf 14430134419)) (node (lf 132507192090855) (lf 1130514568553513002) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 270345) (lf 116557561364534) (lf 8781587019075087368230) (lf 270345)) (node (lf 99517816152213) (lf 126455380754476) (lf 99517816152213) (lf 99517816152213)) (node (lf 50033349713947) (lf 139654083887216) (lf 50033349713947) (lf 50033349713947)) (node (lf 2007269) (lf 7969669054559328321544) (lf 2007269) (lf 2007269))) (node (node (lf 123708011454609) (lf 123154631229530) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624729795) (lf 139650057355316) (lf 13624729795) (lf 13624729795)) (node (lf 15772442819) (lf 1053967664244621402) (lf 15772442819) (lf 15772442819)) (node (lf 3244301) (lf 8781587002582412951560) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 8781316788803793485836) (lf 1335429)) (node (lf 1351717) (lf 6641584557038233780252) (lf 1351717) (lf 1351717)) (node (lf 1026932878448541828) (lf 1116991671688183860) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074083391570215076) (lf 9150639026026098540640) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000833945388945089052676) (lf 3424613) (lf 7453178242589612261398) (lf 81000833945388945089052676)) (node (lf 128104447402121) (lf 9371999917527620468764) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302214727) (lf 1080990361923141686) (lf 5302214727) (lf 5302214727)) (node (lf 1925227) (lf 1130517865746268182) (lf 1925227) (lf 1925227))) (node (node (lf 10403094675) (lf 810740301231980584) (lf 6125057710773940551712) (lf 10403094675)) (node (lf 16040452263) (lf 8855392010868080934952) (lf 16040452263) (lf 16040452263)) (node (lf 122610110882003) (lf 126457528238156) (lf 122610110882003) (lf 122610110882003)) (node (lf 9372022478413690945710) (lf 1130531063107223622) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 18143888236565) (lf 12886007872) (lf 7969930285327948841008) (lf 18143888236565)) (node (lf 532533) (lf 1116987273641672748) (lf 532533) (lf 532533)) (node (lf 105784551419033653416149022) (lf 963886874530332756) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1144050661371723990) (lf 6272631650169745866760) (lf 1144050661371723990) (lf 1144050661371723990)))) (node (node (node (lf 2483101701) (lf 3211569) (lf 7453223273088327909388) (lf 2483101701)) (node (lf 125906229469349) (lf 7822230220953321111580) (lf 125906229469349) (lf 125906229469349)) (node (lf 1035941177349128326) (lf 954868679756480566) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407277777063) (lf 1103469878763061256) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 253963) (lf 3342703) (lf 8191093041535610290198) (lf 253963)) (node (lf 90068884478223274941366282) (lf 98967321215016) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092566125297862) (lf 8633995063081749282874) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224444023324234498218) (lf 1130534358689366042) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 117110136283283) (lf 94564040146951) (lf 7453232293481722200100) (lf 117110136283283)) (node (lf 106114751766697) (lf 9372062974519473537064) (lf 106114751766697) (lf 106114751766697)) (node (lf 9076798002144061472918) (lf 125358687682646) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 132507057856721) (lf 6272523563778688778248) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2214846487) (lf 15301959780) (lf 8781695125257353756746) (lf 2214846487)) (node (lf 12550758555) (lf 12080037940) (lf 12550758555) (lf 12550758555)) (node (lf 1144036915261587614) (lf 9150593983432754987092) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 1720444884563640414) (lf 8560036922513145774088) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 5903633724897170210836) (lf 13221666949)) (node (lf 127005338443943) (lf 8265006121918684200988) (lf 127005338443943) (lf 127005338443943)) (node (lf 927853687049044106) (lf 954875276826345526) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9076870067985174806694) (lf 1130484879725854732) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433735) (lf 3473785) (lf 7453376400973216923670) (lf 1433735)) (node (lf 1351104630041640972) (lf 1080956277062287400) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1080978823360118928) (lf 116561118134336) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 62129856929895) (lf 1130496976098770982) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117658348609670) (lf 954862086109429812) (lf 8191120071929467584550) (lf 117658348609670)) (node (lf 3959857203) (lf 1144008871808253996) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930389) (lf 139653010145376) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056439) (lf 8191020976244990836744) (lf 2056439) (lf 2056439))) (node (node (lf 53328528793629) (lf 1053954472319729740) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362477601) (lf 8265006135112823734324) (lf 4362477601) (lf 4362477601)) (node (lf 123709555343520) (lf 8855446079352376918102) (lf 123709555343520) (lf 123709555343520)) (node (lf 3318163) (lf 8781532959386884407304) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92368641532038) (lf 3178833) (lf 6272613642368306118676) (lf 92368641532038)) (node (lf 57727112241161) (lf 9150503880653881835548) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713566560397) (lf 1117010363385823286) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789404901) (lf 1130496974890811412) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5436219409) (lf 837755301926486044) (lf 6051252716781923729434) (lf 5436219409)) (node (lf 1062946280693858444) (lf 117659019165736) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5704818709) (lf 9371900858127027437632) (lf 5704818709) (lf 5704818709)) (node (lf 140203907735783) (lf 1130534359763107882) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 32437673631771) (lf 9328869430) (lf 7453277332776530870314) (lf 32437673631771)) (node (lf 134152566636692) (lf 8633995055385167888428) (lf 134152566636692) (lf 134152566636692)) (node (lf 745501) (lf 8634031101774372962380) (lf 745501) (lf 745501)) (node (lf 8523817079) (lf 5903651732698609958920) (lf 8523817079) (lf 8523817079))) (node (node (lf 1008911880453079184) (lf 136348770959450) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15235375299) (lf 9150503893848021368884) (lf 15235375299) (lf 15235375299)) (node (lf 57731139018789) (lf 1053968763756265562) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211535) (lf 8781650052977196253192) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 6272568601973985820684) (lf 1335431)) (node (lf 55528894341157) (lf 7527028272577902870556) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 8634085131775761973300) (lf 1630279) (lf 1630279)) (node (lf 61029942616103) (lf 8634112179761805312100) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112711552868493) (lf 3457383) (lf 7231844335302459260950) (lf 112711552868493)) (node (lf 128104984289417) (lf 94569274638376) (lf 128104984289417) (lf 128104984289417)) (node (lf 7449731143) (lf 1144042956669141046) (lf 7449731143) (lf 7449731143)) (node (lf 1630363545428901930) (lf 1130491477735243802) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 12013723795) (lf 11275427880) (lf 7453232291282698944544) (lf 12013723795)) (node (lf 62125695672337) (lf 1080956277062582312) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610110881943) (lf 139651667968076) (lf 122610110881943) (lf 122610110881943)) (node (lf 62129856716849) (lf 1130531063375659082) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214830093) (lf 1026926277485690944) (lf 7969885260326791331908) (lf 2214830093)) (node (lf 991285) (lf 8855446056262632734764) (lf 991285) (lf 991285)) (node (lf 123710025162959) (lf 9150548947436481200212) (lf 123710025162959) (lf 123710025162959)) (node (lf 136905775456473) (lf 7453223270889304653832) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 4630618117) (lf 3326257) (lf 7453250294686092181516) (lf 4630618117)) (node (lf 125906229436549) (lf 10469425180) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 1116998268757737526) (lf 1663051) (lf 1663051)) (node (lf 131407143526599) (lf 1130496974085505032) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647199) (lf 3457393) (lf 7674593214670058078230) (lf 647199)) (node (lf 129205167038635) (lf 8412526037910170271784) (lf 129205167038635) (lf 129205167038635)) (node (lf 12396716465226540220432) (lf 8265096210403906191418) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16175177963) (lf 1130512368859136032) (lf 16175177963) (lf 16175177963))) (node (node (lf 117110136283269) (lf 1053936880133685292) (lf 7969759141945038684196) (lf 117110136283269)) (node (lf 132504104607917) (lf 7896017206044386557996) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426882133) (lf 15033172058) (lf 66526426882133) (lf 66526426882133)) (node (lf 1085498367919587536) (lf 7674476113383164837896) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 6375596055) (lf 15704580202) (lf 8560289168072744091736) (lf 6375596055)) (node (lf 17114341563) (lf 98962086740020) (lf 17114341563) (lf 17114341563)) (node (lf 53332689952801) (lf 9371999948313946046548) (lf 53332689952801) (lf 53332689952801)) (node (lf 140204310388959) (lf 7305676339897124077576) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 319495) (lf 3342661) (lf 6493929535256949604372) (lf 319495)) (node (lf 1035923583082487942) (lf 117658213859356) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1053955576127045770) (lf 1053954470104891446) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 57731273498665) (lf 1130493675819008012) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1695919) (lf 3359103) (lf 7674755344256643710998) (lf 1695919)) (node (lf 130304007577771) (lf 837761895707918376) (lf 130304007577771) (lf 130304007577771)) (node (lf 5839167571) (lf 125357211287616) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574799) (lf 1103492970520854566) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2214780937) (lf 98965375369268) (lf 8560081975002093977638) (lf 2214780937)) (node (lf 12148170899) (lf 9371783753541599313964) (lf 12148170899) (lf 12148170899)) (node (lf 136354476007636) (lf 128658296356966) (lf 136354476007636) (lf 136354476007636)) (node (lf 2056419) (lf 6051207670890045292552) (lf 2056419) (lf 2056419))) (node (node (lf 6510092321) (lf 1008922874092453972) (lf 6510092321) (lf 6510092321)) (node (lf 1597507) (lf 117659824472116) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 8855491115348650704982) (lf 7181492323) (lf 7181492323)) (node (lf 3383707) (lf 8781541966586139164680) (lf 3383707) (lf 3383707)))) (node (node (node (lf 221195) (lf 3375445) (lf 7453232284685629177876) (lf 221195)) (node (lf 2751766537) (lf 9150539909450900865052) (lf 2751766537) (lf 2751766537)) (node (lf 130306155323533) (lf 128649974726710) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789404841) (lf 1130525562193559572) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14026940557) (lf 954848892238331932) (lf 7453223280784909303834) (lf 14026940557)) (node (lf 7449485359) (lf 126455112319016) (lf 7449485359) (lf 7449485359)) (node (lf 117112149942421) (lf 1080969471202115648) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203907735727) (lf 1130517867491098672) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 50031738740763) (lf 128651921014838) (lf 7969876238833885413418) (lf 50031738740763)) (node (lf 7986405399) (lf 8412670155297269645356) (lf 7986405399) (lf 7986405399)) (node (lf 696397) (lf 8265105227498765598796) (lf 696397) (lf 696397)) (node (lf 8523800679) (lf 7453178234893030866952) (lf 8523800679) (lf 8523800679))) (node (node (lf 2885984291) (lf 1080989264223535204) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 9150539922645040398388) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603338648727093284) (lf 1080992560946430042) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3326223) (lf 5903624713299868942348) (lf 3326223) (lf 3326223)))))))
set_option maxRecDepth 524288 in
private def p37048 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf2a950c7d7103d4a7e2c485930b0a28ac3d687ab0f521d843ab8f21011648f429c8b870aca3adc0c781930056117c06f84a3079e4a3e0f685d294571eac3b087570192033c06e81d3039e072c0e28f2b1d6e3b1c2c985890ada4a3c790923d08b614e45158b87035a11cc2e9529d91c622a646e88a8a5374a5c1ee52998f5a1ea494bc30b07a54a4e40f80c30fae1ff293bc3d71e0d2ce63d6929284930c4416340b78f5a1ea40d980b724ee0f4a05bc0b71d6e06ec74e806503662e841e68b3902a1090e121801704912ce613181bb1d3a1eb43b1874f002a00a408a82451daa0dd410e8b4102fe2ce205bd2951d8e06cc05b80b30f5a021c0c78193034206540d18015023a3a047378e9d007602543f687cf106e4a5c131815b00ea394a94bd2951d8e06cc05e80b30f5a1ea493b83cf07aa0f6c1908f06a52b06cc3d681b5036e3adc74e808725254a46100824ca4ef06cc3d687a901a2037c18a830b06224a547748f071dee3cac10085b3079606cc05e80b701660f5494b83211d6e20d40da87cb1d8e208c0f682b502fe05dc5164ba18f5a1ea41e583d5250a4a1c93b82632522034406d80df05f20c5418583111dd23c1c77b805f040202045d080b3064220d43e58823056a4a5479585b3252e3adc0bf81b502ee3b1c0f68a2ca52f1eb40c7819303da047476381b71d394a563d681bf037a3a7475b9293823a064a5d0c26307aa1ea43ea8ec710263c9c8f58f2b25164a240778e53174201c2944c3211077030c41a88d90fe9204e3d580f7064220d43e587f50186123c24892888fab1eb43d480f3064220d441d87cb0faa1fd440980c325163cac2d985b903c20654947818f1d6d4a469439277250a1eb43d483cb0f5e1eac3af874f07a6033c06e81b303a6073c0e581c5058e3cac74e8eb71dee017408988731e42117c1f486110c2e3c2e14d83dc90e73adc763928f251601fc3d687ab0ada2e4c5ac82b3145a060c0d681ab1012203402780ab0f9e1f5423087f710e6111406183e301ea3c2c23e8f26a51f06540cb81991d0239bc946c04f014d4a2e3d5849d09324a2678c923d1e414a1e3d687a901aa035c1e95277a4ee4a1c18a830b1dd23c1c1369280a50f4a143d687a907a6073c0e28e9d1d8e4a1c0af8e52a50f2e8403952858f5a1ea4064928381960f4a940caaf07262a6a93fc06724fb0c5493dc20304b149de93c867924f6004400a8017174209747298ee924ee2a6c1bd8e9d039e054293dd2790cf201d47299277153d01d60318074a4f31d5c3a787a0a4ef09cc13f8ee91daa49ce03383150406096a45fc8e70e4a1f763ee88be974f032c0818ba387ba0f3a5d0c7af0ebe1d3c025804d0c2d2e6e07c807097131ddc3dc91d10f392dfe00c802d04812d6e07c807296a308dc91d4aa78f5a1f6e0438192879b2e6c3d48ba716a21e0c9398ba5079a231c3ed88e30f710f363d687a907962e3c5d383cd07a6074c0f38f2b0ba2164c2aa8b88879b1eb43d48b5b16a20d645d38783171e1eac5d187570e9e0c541858f07079a2e842ef874b09c22dfc2ab87a2879b3ba43af87570c9e1a041368aa687970f3406d83caa4eb1dc42a987a2841f0834107876aa4e70e4c5a852718ee21eca937c09d091549b63bb87ba90872374421526ba44e00ba933c76d09ce154c93352698f061eea933c13d0a092e6e5cd8571171d49963b687a2919323243a55263899e1d0a930c76d0cfa1e343d0525f83da175a92ec8d5119122064708880908b2354422525b86920cd407052598e561eca92bc029005617ca92ac09d03d606b2929c1e9013a06b2928c14d0a291d463af87510f65493e18882c2a49b0c3c162524b8d9a102c24144db91be238445c44d389a6033426d52498ede140a923c01500561052103c207040a0ee2922c3b9248702241028311058948fe258923e8a4f14a42938126a483018c14e80748a6f0fbc29b523f8a36485291ec08b09560fbc22f523b8ee60dc291cc325103248de46c883487731eb41dc52358f521eca919c0cd01ba07ca918c069086e1e5421a480591662012917c437245b18c431c876aa4570d6c1b8522981a603640175227840e08243b5522580d212ac21a522381161eac7279221895a117a90fc78b0f1e16b290ec063021201c290dc73f0e8e0c3490cc4b501c1485e08d84f0a42b071c2d752138f1a1e92908c48f0981483e08081c303e54836080920b80c601c2904c7a923d647d20fcc115028507d60fc80c903e91e9e3b687a6a40f1db43c587a28b97172c902c4a709b1480e3d487ab0f5a3342900c6950d1e1e343d151ff80c6040c14c8072a3fb018c14e8072a3f7218446c8876a3f31e2c3c8868a8a6f022c25584568a6314dc3ad8530a3ef129c26c80c90b6547d6724856d1c9d47ce29985310f2a47c28f2c08b07d247928f8c4a50b6301a41f384368b5b16c406e85aca3df129426c51ed80c6041403951eb838e172c25385b2a3d3018c2528436a3cf018c0828070a3cb11bc2518456a3c7129421a51e189da13bc3b4875306e2477e11f822f005d477618982c6a3b7082c16151d991a2225646e8894a3af1b443d951d58ed21d4c09c8372a3a717743a551d1919e473e47088dea39b1d943ad86530c9a0c5c12c51cb89d213ac01751c9863a1ca28e3c359075d4716105830f04c1150e62285431891) (ReplayFast.packedGroup 6 0x30c0738ebca5bf1eac24d849f25bb3bf491e8efa9767128425184a51dfa3bec34c83e50ada112a5d7c08716712eae02f807d092a0c1440e87d30ff203ac06181b3103e1f5c434881b0f9e21bc4a484ad09623bf477d869908ce0f942234949892a017c3d485b70a1a14a477d8629085124fe3d587a917562ecc5d7493d8f561ea44a4893f0dc224f25d9c6e117654b6e024920c800b020416880e900094b6691e8f14a5af3aac91e8eaea59f1eb43d492cea3fb012c8fe52d5812a0c84969c7ed25a3236c41b52cf838a0f4a037c04900dd4b36024810100f14b2e04584a301c1200e40188cd0ff120f63eb883ca5934b1c75981bf1d054b1e0dd81bd1d314b160018424800b0bfc3d58321251220d4002805d00c21f2c7468e91104648f415b86991d294b0e03f80811d494b0607b80ef1c954afe75381bb1d1d4ae675281bb1d194a3604281a725194a5643784469dab071474ec7ad0f520f741e54e81916620325d3c27904fe39025d1c7ad0f52032407d8ba295531eb43d482b115ca1b845704a178f561ea45558ab10dc22aa2439c31506ff1eb43d483cb07a607141ee40b78f5e1eb43d580b7142e02147408ee9062a0dfc178820b05950dfe774831500ce3a0450b8085016e1eb43d587a90ec61d5c3a7831b06e221cc1e583d3066e0cfc06e81d3039e072c12c8f2b1d3a3adc016845f1e4215b45688abb163e2c8c1bf83870f722c8446f87a10fbe196445c872490e73a0477480671daa285c5d3826304fe21cc7294ee99d023b5477482671d0202dc3d787ad0f524ae40d992951d8e251c17892bd86220f4a95ccee90f5a1ea495c8f0706164af41e980b7142e0b7477b83010102017c0e981cf1e563a7494580c30ff21f4c40e837b25214af605b8a1725723c1c4a38ec7174e1eb43d480ed1ca6018c02383cb066e01ca95cce811dd2285c04280b7059a1ebc3d687ab06360bc418882cb002e00a41e68eb700fe4ae493b80f301ee03bc7638f27243a394a95dc52f02a54ae63d683110f56285c04282cb003e2e9c246928b01c2074c795527785fa017c3d687a9256d3a0650b80b7059a1eb43d482e105ce3bdc783808105f63a040d981d3039e07147958e9d1d8e4a2c02e80f324ee3ba413692b7a5124ad61ea83caa4ef3a040d98a17016e0b8477b808105ce3c1c17d81d31e564a2c0e78e9d00ba071476380f301861fd43e5883501b60354166820324ee0c841318258a4ef3a040e28ec7142e02dc1739276a5670c541e952b18346204a740ca17016e0b9c78392b11ca603bc02d82e11dee0bec16687ad0f520f2c94383d307aa0c54774828504020c8441a87cb103209341bd8e9d02a204540b58e80a563285c0288063174e01c2954c3d706414a8e46c8818a53f018c0374a17816e1ebc50b8089253d285e05b87af142e4a7e17a80b724ba251c763816902de3a04729805523fd39be46d8808942f39bc05b925d128e3b1c0739295061601f416687ad0f561ea416d82cb1daa005c014802d041600f477483cd1d6e066404a87eb0f96201c50b83cf01ba074c0e7845f1e563a7479081130ada060a50bc3cd1daa02dc92e89470ec61d3c19b837104ce39bc7638eb7035a066450b836b02823a0292ec7af0f5a1eac17982f701120c448e94ba7816e1ebc3d687ab0f52031406480cb079e0cf45d382f305ee474e10282ca974f02dc3d680c90f52032c1e7833d127303ec1ee40b7a5563bdc05b8939128e3c1c1688e6f01f64aac77b8939128e3c1c05b82d11cde02141678ed500a24a1c05381a71d0201440b580711ca52d6646c886096af030c4048a2b91b61fda4a3c1c50f5a1ea418583db079d24e6763856b039e058474e49378f5a1ea45d34873808e01ca409c7ad0fab021c0c7456b8f5a1ea494d83ca879b072c55342b3822a054205bc0b70f5a1ea415983d2816f02dc51583cc85670acc18a830b1dd209b478342b38f5a1ea42b580b705660f2a05bc93b126e02dc9558ef70f561d843ab80c903a6073c0e581c51e563a7475b811310e63c8491e894685670f549558ef70f5a15ac5ac87ab17260acc49c893b126e02dc04087a9254e032c06f830b1e0e204c3ea8f271d8e47ac795928b25624a224a3cf190a72144c5c2456b816e4aac77b80810f5a1eac3d4929f128e25245af8bb105660f3495183d50ad6032c06f831506163ba47838b5710261f547938ec723d63cac954837b1d392e8647088c48ad74aac77b87ad0f524a7c1e983cd97420f343d487ab176217743d68b5f25563bdc0e981cf03963cac74e8eb716ae15b42b583ad06fe1a6c8e9925d11554aae3d687ab04930224124529fa5460f5451580b70f52020494f8f2b254e032c06880df05f20c541858ee91e0e017c955529f81024a8c1ea929f145602dc3d687a925520f4a958c0e901de39bc72992af808e01c2954d28b0f56034406f82f9062a0c2c59c8ee91e0e3adc02f92890ada204c07492a91e414ab6239845aa553116c79384731cdd4a7e951929f1e563a7402e8a2b016e1ea41ea92a90196034406f82f906160c447838ef701024aae3ea88131d8e47ac79352a994564a9e3d692a58f520f4a910c08b24414a7e74e805d14561eb43d4928b253e020c2b68eb725460f541e980870f5a063c05b80cb01be0be41858f070faa4a2476380e9034639ba951c7ad0f52)) (q (ReplayFast.packedGroup 6 0x4a9a5a2c0810f5a3c6c97d8ee101ee1c7c93b8df902fe332a15ac7af02ee0aac49e82f103ae02044398bb30eae1d7c32b81cf175e02dc05882ff04c603fc95692fb168a28bc77082011292206c3e78825056e0ad45ae8a8f260224fa5aec2630f521c7436c8f1f1bfa0a740bf8e4901de49da517c7ab145d2d163d782ab05e20bfc13187ab0e321d0414e893f145f1a642b48df6927f3b84724894901de48e249ec1d702ee020443987570ebe195c0e78baf0162098c05b87af0f5a1eac3d48b9116ba2ea45d6893f0d321b943a180ff255a3b84757817f02fa49dc51780f301de4c049048ec083af05dc040887317661d5c3af8657039e2ebc05b80b105fe098c3d787ad24ba2d140d68b6f25760b440748b9116ba4a9c49f8a2f01be1d0c0be893d1d463a7c5ce81d724ed4aee0408e611cb639744a480f3036a4a4a49ec7ad0f5624f45c88b5d175224fc5178699099605f422d8eae96df1eac3d4848d092a128424f92fb1cce3c3c78a808b08b60b442d984cb127d2d160e780b1016e1ea45b78b45092a128424f8f0f23d63c525b7cbaf00ca1ea43b0875701c603dc07780e91cd638b48f5930100e2483c00a85cd25752d1692e817710e61d5c3af8657039e2ebc0588263016e2dbc5a2493f8f561ea45d48bad0db224fa5b7cbb3039e2ebc17f87a923d64bbc1688b6ea5df02047308e5b1cda4bd44a4417790e62ecc05b80b105fe098c0bb92f11dae3bb471f849f01de4bbc97e8e62a5ff1fd446c87eaa5df05dc97752f18f5a1eac0448311058e4bc492e417780ca1eb43d5817701120c4416382cb24ba005c5cd417790e62ecc3ab875f0cae073c5d780b701620bfc13187af25863b5c7528eed093e4bfc082930102ee2a3c3a0829d05e23b2c0fe824f10321f2c41a8a911cc603a416a83249523021402380a682ef0bfc13187af0f561ea438e8ef5053a0bc476581fd049e20743e987f9199a05dc54686d9152105de0bb817d01860c7c5c84ccd8f5a1eac3d48ccd0db23322547c7ad1bf2332c0be8a8ea60301940388047009206ba97fc0b710e61d5c3af865701621ebc3a18ef10e3e358297ec033258a01b412787e1001a1f2c4308424a55b128c95652fb8936127c78652f98fa605fc97952f781861f643ff52c59032207c3e587d70fc221a496252ef90e64bc45d987570ebe195c0e78baf016e02c417f82631dae3bb471f849f01de4bbc95380df255a3bbc1f2842510c221a43e587d70fc2207c0368001049d4bd640e81bd0fa64bce3fc80c2a5df1ebc3a192eea5e302143d687ab06220b1c17082a0a5df4b0417f87ad25863a947768ef11c7e127c38f8df9199605fc976c0c30fea1fe43e587d30fc22194962d2c500d94bae4668864a54f073c95352e98b6614ba970c81f111621a25a2c08117661d5c3af865705fe1ebc3a18b4525c2252440c881d0f961f4c41a87f925ce1c7c7878eb11e46127c0de80c2a5cf1eb43d58e2519960ac419252e181020bfc3d687ab1dc63a8c77284950e3e06f47128ccb01860ac43fe883d06492ece02f80611db92d1604082ff0f5a1eac5a284950e3e38946fc8ccb05620c9441a87cb0fea2064061894902fe3a8a5a2c7a91dc63c3c4a4849f103e1f5c434842508520f942868f1b095a16da4a4c201049d02c643980b7168a252407192e100ca4abc76c81cf25ce3bac1008baf1d4e038c058830500be098c3d587a91c8203b40788ebd1dfe47ac1508f0300a22ecc3e7881b049e18a477d923d1dfa1a64972c56d1a892ece04292df104a21bc5d992ad1dfa1a642b682b708920b34971c46101554ab604287ab25594b8674792e102ca3902970cb451292038c77cc063255d2eae1588cca96ef0f94289842a92932d1404280b725be21cc76c830500be098c4a481b3039e072c7478ea700fe4b824a4cb45010a21cc76c80b725ca4b9c77592a701ae037c4a48bab25c5252610092df060a017c13187ab175e3a9c4a4824f0c3618a477d923d1df23bf406186990fee1f3c4378b391e0615b422583df086d2ce63d48b7692932ebc75392df060a017c3d4881d103e1f4c3eb87f910d2030c59c81bd1d7a3c0c8f589491dfd4b9e04287ad0f560c4416382e10596005c00f8ba300e20a82972c7ad0f5601fc0408ea71dd62a9c188802905954b8e74792df060a017c13192e181861fe43e9881d06f6017c3d687ab049a4a440fd8eeb1e0b0c441654bab810a2ce495f8b53a5623af25a2c0b725be21cc76c830500be098c3d687a924ba3994955807d1dd60f2c5a28b5325c2030c1e980d101be2ce475e8bab1d1e4afc0df88131e063c060f685b297570804182805f0f522ebc77c8ea71df606f43148f03049e47ac5d58efe967306d40db8ea716723a3a77cc7a9175e3a9c0de8f0316ef14a42db4b53a50e1eb43d483cb040201f4182805f04c61eac3fb87f90f9e1f4c412881d2522093c30f86291e0a3bec91e8efd0d320adc1698ecd053a0f74720837b038a3a3c0b981570a463c025a2d287250a1eb43d4925d25563bac73288731db202dc07380eb01ca3af477f8e41038a0f4c06f92e3168a012c90e4b459cca1d8c3a783711d9a0b4c5bb8efb0c522d4c1c28b4496ef39943d787ab247a47c477e8ef909121a642348b76a5c71ebc3d5875f0eae193c32b867f247a135c244804d00e14b8603e81b3038a) (q (ReplayFast.packedGroup 6 0xc9496980988fdb236c3f64a8f8f5a1ea47038cd3056205fc46fc83b06490ae643980b113e202dc3d5923d1dba187477388df057127c607b80e91dc64ab473042b9816e21cc3d5923d1dba127c5d980b105fe098c3d789f1064a20d43e582b9172637fc92e92ad0e8527c63d587af05a2398495687431acd237e3d587a90e3e1b7477192ad24ba39841688bb08b2302dc43981cf175e05dc311862515224b0c05882630f56187c46f923d0b223c7c16682cf05a23b44734829d1c924a142b5928d02d639f246fc0b70c52080405882ff04c61eb43d48f0d11be27c415b88230f9620d41e583d506460c8438f80e91e1e4ab473349f1816e18a405882630f5a1ea437186d70dc22a3c956925d1cce2e645af80e913e12a3e05882630f5e1eb43d487431e1e381c66980f713e305fc93b48df816e18a430f8f1701620bfc13187af0f5a1ea416782d11d9e399c14e92ad0e863c3c96084950e3e1f6437082b119a51f66100805f0f5a1eac3d48dff11be1f2c41a92b5065118963d58ea31d5e18a491e8eaa8c472a440e78baf258605dc30d80b104c621cc05b87af0f561ea424d86990c463a8c02f861f0c523ad475582b51d66189416682cf05a23a8472d829d00a238d407789f10fb21d0c6ff8e2b0b2616246ef8e150a46173a3ecc08500ca03fc25291f1086e02ac75483df08c200e4223887500da1f643f449f1810a0b343d587a90e321c7c36e831d1d62342c07f84a5151e1362312c1cf175e080417f82630f5a1eac3d482b710461f2c41a83cb07aa0c8c19086dd01de2ec44f88e348c4702dc54881cf02ee02c443986250d322e6c77282b51dba188c30e86990ad21ebc3d58ba9042e0b3c1788b9285731fd441182b7057207fc0bf8ec901860a740778e3c8c4b02dc5488699039e2ebc96181770162189430f8b9d075a0b3c2b48ba891bf1fd441180c302fe0aea3efc8930fbe237c3dd4ba98f5e1eac3d48e030dba37fc3a086890d0a38046f785fb24da2e868e788928c4f3c3c15a8f228adf482471c43ad8c3e189431382010d320bfc13187af0f5a1eac3d482b710461f2c41a83cb07aa0c8c36e8bb11c06480c17882330ade0eb410b8e230bf61d2c5d08892973b02dc548869917371eac9724a91839e2ebc9618177016e02c417f826310e61eb43d587a91dae3a9402f86291dda48f415a8a911dde3bcc24d81bd0ada030c3fa87cb106a0f2c1ea83290dba1b5c70141d780a2029a0bbc1cf175e02dc05882ff04c621cc3d58177247a0ad40eb8b9b1dae3bcc7528eef094220260418a9100be073c15a8ef30f5a1ea40de8809256d2a4603280e301de03a471f92af1cc520260e782b51de615b40de808300be2ebc16687f70186038c07780e91c7e398c9808a908fef0b34041805f0f5a1ea43fb87f90f9e1f4c404886f103a093c005800d250a0f4c0c1844501a206542308093015a398a5cdc7ad0f562dbe0448311058e4bc44f8d25d00ca011c5cd41d7839e05dc15a8baf016e02c417f826310e6075c2c8869916723a8c4f88ee49673020402f820112920adc40d8a0391b620924f8c0b710e6098c0588177039e075c2c8869905561ebc3d5875f0eae15b46fb8b930c9e1a0417882311c02304c3d5893d870e31fa2c8c081039e0ad43d5923d175e01947578ee11e3a06f4250927701c60c7e07780e91c924abc73441d781020ad43d5923d175e0bfc13182cd059e0b440eb87190e3e0c7418f85911d5e3b8478e81bd00be252425092928b23098c3d5849b0d32280c2c8805f127a27c22c8c26309361a6450180810f564bbc04285910fa620744a48ee31d463b2407f84a50ada014426c8cfd151f029c517c1ed07b9164604287ab0ff222c406186ed037a16440dc85951d423ac46f38e9f19fa014407f81ed014d280e0408e6d1da63b94791808500a2017c07f80ab1292118423e881b1e121f3c1f1929483af0ad45d782ff04c6075c24d86990dd222c43e9881d14063b94505c05f1291280e13187af0f56282c3a0867f140628bc6fb4a0b8f56282c6ff8a2f929224f62b68ea283af0b4416782cd01020ad43d5923d175e0bfc7348eaf1dc23b4478e805f1292014425081bd103620743e787d310121fe445880c30dd203dc15881d71e350ad62588b3883af02143d5923d175e3abc17f80ff094a029c59c81951e3a12840de80c3030203cc0888ec1251a39f20bbc1cf175e02dc05882ff04c621cc3d787ad0ebe1d5c32b817703ae0ad436f893d0e864ab451782b1195d28be97d8bb30f5637dc37488b10fa620744a48ea30ad23b8236fc2cf059a02045d982ff04c61eac3d4871f199a0c7418f82b11a0e38a46fb8a2f0dbe03fc9568a8f018605fc2ca8eb3168b47ac1ee4a8f810a02045d987f70ff21f3c3e9886f103a252476e8ee11d920f94223805125c528be0408bb31dc63c3c7588949093e4be440e493d8f5a1eac5d58e24856b075c0bb808110e62ecc3ab875f0cae073c5d780b701620bfc13187af056a3a8c10089491032206c3e587cf106a209415b86991d5e4ab43a18eb101ee1c7c97342b58f5e05dc155893d05e2075c040887317661d5c3af8657016e02c417f82630f520ad43a18a2f168a2a3c38f871d199a3b8c7878f250402252424f829d10364b043e79277104a05fc15b8b5d8db237f2547c0850f562a3c052845b01be) (ReplayFast.packedGroup 6 0x1c4a557c7af09961d0a1bfc37f155d2ac63c0858f0f752abe54c87a90f5a2abc0e783d2955f2a643d487ad07a63a0c0e281611d3d2ab60e583d2955715bc1ee4a9d808e03e49054a9b8b123aca50bc1c9175d0dfe54c87a90f5a021c0e589f1175e063c50b83cf06fe02340d889471cf205747474a9986320c2c002437f83961ea43d6837f06620f4a1bfc1cb06fe399250bc1cb0f521eb418d8005126f0c641e9491186b20ec22b7c0fb25190dfe95883dc86474aac18d874f0ec61d7c3ab87a90f5e1eac3d6837f16be02dc43982ff17622ac454e8aa5155624444878a1706461b643728657155e2ab491e8743126e15bc50a89f115360e1c1b98a988adf05fc46f80ef01e615ba50acea50d323aba49bd2870e9e1d8449b8073002a0124023804d079a14240d78aa30b0228525d8c31b10e60dfc5d84bb380e624de0648101126d2ec61368279050a3b2471e8bad809601d25d5c26d1d452ea68fa8e34973b09b47724b9b8f520c645b7c7ad07a52d7e3d683190f520f4c18d8ed496ab1d7c3ab87a90f561c5c389867f0ca52aa625480e0952312d42d9437f8636001418c837e951f012403a49f1822e0f32425c84b13e2395c0cb8e5a93e306740cc8e72909739d474f819b1cb9207e76081b71d29204e4098e83036a3a1a401c1b31d7606d40db8ea5175e3a323f2c8d910451f5e02592408fa71eac777923d1dd91f2e02f82ff01861fe43e9881d0fea1f2c41a87ad0f561ea44a492770c362aa41e58b3107aa1b74194462381120c443d687ab058e0b3493b459187aa0ca21d6c8cd10390c8e3d587a90ebe1d5c5588a171556193c33e86d915590c7e46687e482ef1eac24d849f1dc248f476e40b180ba030c401814e800b21cc05b8263016205dc1d6831f1dc21eac91e8edd093e3a2c02e89f105fe1eb43d48e9d0796071496783d501be0c445478ed7000a020473080c3255a1fd477187cb0e3e20d4194431f8b2205dc05b80b105fe098c43987ad0f561ea43af875700be4a1c74e83cb250a4b3c06880df06220c7c91e845f0cae00641ef83231d223a3424f86291292207c3eb886908490c8e1ea826306f60c8c0b280711c7d0c8e02f82ff0f5a1ea494888190f9620d442580f701d211cc3148c99185e1b641588322863f05dc3d687a907960f54942928700be16441d680b701620bfc1318e950c460dec100824d10321f2c41a831f10970bfc3d687a906420ca415886d918612096470884a8dbf04242e681f68b2b0fa424545918f5a1ea41e581770b2a1b7c2c88e8c8dbf16541d6817710e602dc3d5875f0eae188c91e86570dbe164476b47cf81ba0f4a36fc7ab247a1b7c1888b551dd91b7e3d5923d01161eb43d487610eae0f4c06e81d308be14e401682cb1dda3bcc31485131bb5188e2c88eee8b2b0eb40bb80b701620bfc131887301023a7494285951d2a3b8402e820106f64a4440d87cf104a0adc16682d11cd24a340ae8e7c8b2b21cc0bb8e9d259e037c068875705560f541d680b701621eac3af923d08be195c01583cd0b2a1b7c7458623053a059471e46df8eae1d7c3d5923d0cae0aac13187af0f521b7c3a184b9255a47ac9648a9116be11cc78a84a100092d7e3d58b558c520dec64a4a9185563a4472c849f00091b7e17f82630f562a4474886291c4a2ce436f82d11cb12a461bd8b468b2b1ebc3a08b4715220dec2ca44738f56022c91e845b1cce11cc7874a918f563b84773923d0e3a3b7430e8e24902706dc0dd8e9e8fb3209496883248b2b1ebc3d5875f0eae1d043278e9b0e3a187c71243ad952202dc24d81770162098c3d687ab0f523a741e59285038a4b3c1ea80d101be0c445aa8e8d0d3216540028e5925623a0c1d682cd059e3a2402880a703da16cc74c856d0fb231fa1d6c69901060bfc13183ad16711f663d587630e9e069c1b983851825165605b81771d3a4b3c1888b551d1a1a6406f81c50f5a1ea41e580b10f561f6440992b103da497472c85b305a23a645d8859517251f6605980b702ee3a74967831116aa3a3434c8a910936020c05882ff04c61ebc3d48e83259247ac3a187d91d2d2d560bb8e9d259e0c4406f81c50f5a1ea41e58a91016202dc3d787ab16aa06ec0df837b16be4ae4964869923d61d0c758871f19352d7e3d48aa71026045c0f685b302ba39fa3ecc71f0fb12d5643981771d3a4b3c18887ad0f520f2c1ea81c503aa2a4402f80b7093610fc04180b105fe098c3d5837b02ca2d7c5aa8e3f0d3200149488c7f1c5a207495887d31c6a1fe42b792c101852d5674e92cf06221eb43d483cb07aa4a14943849b04c61ebc3d5829d05e24abc96d8b6f0d3200145aa82cf1cbd2dbe0ae8e7696bf1ebc3af87570e82193c5a386991dea1c7430f8c96968f1eac3d48c9f19361b7464a4a91816e126c0bb80b104c621cc3d787ad0f561ea474585911dae1a6474e83cb038a4b3c1ea80df0c462a3c0b280051c7a398414e92b10e823b9c751871d0ad237fa547c7a9037606fc7518ee51e02204a311ced70f5e1eac3b1874f05e23b241b882cf168e0e145aa459186220dfa0bbc8730f5a1eac5b7817685733b843148f0c82ef05dc0e78baf016e02c417f826310e61ebc3d592c31522188c31285911dc2022c91e8bb31dba127c4f882b90dae1b845478743255a128c8f28e6108b63b6c168803f08c2)))) (q (q (ReplayFast.packedGroup 6 0x1c6430d86530e623b8c77f8a4f079e09bc21383d510d533263af87570f521eac17c87130e2e194c3988ee305fa3bfa435c86b0652214c41f4a4f87be0f9477b8f1a88ab05e4439849102f215943d48e71196e16cc2dc85b70a1a01fc02d8a4f016e32ec664817f01863afc22a4cc98eae107c3af865719a63332527c05b0632293a0bcc179166b0c245b74a4f89221ea43d587130e2e1c6430d8ec682f3107c65b856500fe39c402d8b9d016e127c59a8ee70572219446687f9018606d40bc89471d8221861858ecc82f3107c65b8b9d016e127c03f8e71166a3b9c02d85650572219446687f9018605e40bf81b510c223643f581750f521eac3d6843f19923b140468033012e110474b8a4f23d606b215cc49f083e1ea473885b70a1a016c66883df07ca3bdc15c84289def1eac776c08b08bd3b9e17c8303060a3b5c771808902163b3e94380e099a3127c3d48e710b6e143402d8422966b107c65b8b9d016e127c2b287a91ce216cc2dc85b70a1a01fc02d8cd108aa2cd43148ecf0606251c06181b51d712cd602d8cb70aca1ea473885b70a1a16cc2dc841f173a02dc6688455093e1d5c3af865700fe2cd46664ecf883e1eac3d682b90c52022c22f8ed7005a2c92666c49f199a3b1e21491fb0985115624f841f0f561fd43fc88d9119a21dc43284bd084610a423083df08aa0ae2668c41f196e2e7405b849f0eae1d7c32b85650f5239c42d985b90b6e143403f805b07ca108c430886511b2233443b87f9098612f42208b2d166b05fc06183051d9d2cb638c87a90f561eb466886dd19952cae5958b2d0dc22cd275fc7f9119a21943fa88d910ee016c3d483e51d42108c314850d1db216b438f8ebe99a718a46698ed899971eb46668cca99770bfc1828ed8996f037c5b74cb58f521eac3d68cb719761b8465a4e6b80ce0c240704e5d8f5239ac8f58e5c9993107c3af87570f521eac3d68b9d0cae3b9c8f58ec11d8e3ae434c8cc89dcf3c6c79386991d2d3af63d48ebd23d63bfa762c7a91d8a47ac75d82dd1cb93b1673582dd1de12e763af87570f521eac5ce4e97883e1d7c3ab87ab0f5a3b9c7714e7f862e39fc38946278c4e3a5a75fc5b9098539fe38b86370e8d2e7618687130e2e1ccc32945658ebe1d5c3d587ad173615947958ebf247a3c5477b8e7f1dda06d40bf8ec5128e3c0c4398005173a3b9432b862915c13bb67958e710f521eb477692b31dc93bb6181849f00fe016c1008edb0c523bb47114e7f81ca03c473f4cd38f521ebc3d587ad09721c7c3a18cd30dc2333a77bc5651daa3bca776c26f1e053b9e32b8cc98c52332216ec30705b93b6e73892989dab39c43d487ad25793b4636b8d6a9d9b3b344a38ec29d9f251c0b78eb89d9b022c3d584a302163a5674a845e951b1eac36c86dd199a05f45464e9981da03bc74c8ec09d9309bc3e54ebf8aca15a478e4ea1891e016c1f284249d37016c2124e6581de03947324e879d0e030a74cc9471df93a463d587ad01120b2c00f87af0f561eb404482c7059603841028e909d2b00840704b6f8f5239c45b74b9b9ce22e6a748c0ff05ed3a263d680890f560c4c165802d095e117a743c7f9063e01b273fce6d255a3c8a239cf191d7e398424a819908e51ffe3ff80c29cfb3a642b68e949cf323343e84e758fa6126c77b4a15831e285475b4e738d32112a738c16f038a073c0b28e869ccf016c9764e61a5f63c6424b8f209cbf1fd40614e59a5863a941008e229c571eac24c849d25ad38a67538c2f1d69389696c8f1c9c474a4c1274c2f81ba036c3d487ab185d231e46e88c70e9538569678ec49bbf037406d87a90f561c5c33e87129bb716fc2614d0b89424a2a683c73d069932be3d487ad193f0c2c5564a2b801e030c51587cc9057222c4154c9b8f561eb47668eeb0112474a64cc30d0e2d2eae1028baa992f01940e8851f02a52176466885c9863214c43542dd810a1eac3d682dd058d30be399871297634bfc06142e180a20b841028240925302244944bab8f561eb404482db05912d7e3af87570f521eac5af437180ce0dc25adcaa7022e06c2598c02907992c9618382ca92531eac3d68928905322cc4144aef90fa214c3f94ad59056222c3f841d7810a03f417381d69537251c753497fa5ee21f2494c20b061e0b2a3a7c74f0ec60dca3d1c30904b101be06480d500dd0dfe39a871286e30c2493d418f8f560dfc4bf818f04c61d3c3b187a3178a0dc41b9805513e249f45d58ea31d4e09cc8ff8e348f470e6c0c7437f871e063e3a787630f561eb41bf892b16b6063c57787a30382064c08b8ad507020dcc561418f831e1e8e3d187ab06fe24a40b2815d185d063e5ad87ab06fe2c7449587ad0382063c0f685711649234e46a88d28f471eac1bf87a315861d8c3a7837302522d6c49481c505662ec23fec7fd01851e8e5ad87ab0f5a0dfc49587a31d0607040c98015022e2a6a597c94724b92a6e738816b241a38ca3d1ca170f560dfc58e874f0eae0e7c59787a3153615cc58a4a9b8f560dfc58e87a91662155c2a98b250b5a2a6a5adc7ab0f5a0dfc4958c311d3e285c4f881cb079a063c7438e75002a06c43d5892916b6056c71c4c3182c21eac1bf892902d205bc5d88a17185f39cc71a804917652ec674189f11ce12ebe442889111d1208e411923706412d7e32786530966) (ReplayFast.packedGroup 6 0x201e3f588d9100d030e0588e3d1c7e0c0434c80c31ca52a9e3d791ed090d207e40f8ef2903b1eac3d68b2482b71ea43d5815a8ff3012c8ff425380ba017c74540c38106017c05887ab0f5a0c3415c8e4b02ee123c06187f9119a2074553825303f608041658e3e954f0c3405887a90f56186c38787170e6612cc72886211c892a6e0e180e0948f080c1224a17891e126c79349498112477249fc61b1cb124de02691e6924b0c4c38b486b8dae37f2430cc7d1902196c63d481f8d323caa40cc04b23cd1fee3fd80c290130dec52347d38f521f4c5a386e10dae328a311c75f0eae188a401c10b094a03823e9c7ab18fa32542208c5c8e1b042c372c4a701c11b8e2898d7c8db7003c73c87ee8c4b2ec404c462380e60a7c327445f965a333a0c9c047241905fe13a80f51c4505de0588e3901ea392a03cc04d053e01e2038c0e1002601c20adcb5f0e1d02c63d487ad1ce24acc73887a90f561eb40ad808b0162064c0158b5508bd02c60588e710f521eb40bb92bd1d4905de76d80b11d4e3a8c13787ab02b648f4755843f02ee02fc05980bd00b62e6c05b8625258a25220adce710f561eb40bf8087032600a4782817f1ce2285c76d80b1031e2e6c05b8adf0c464ac492e832302b61a641688e688c4705dc058818f10061a6440f417f9ce21ea43d692bd1ce21ea43d6880882ef05dc0bf86231ce21ea43d692b282ff39c407680f102fe2184435462382ee022c73887ab0f5a188c0c9802b196e117a311c1771db61eac91e80b100b61d7c3ab8ea31d563a9c13782fd0e1a02dc0028657093e18a472c89250c4505de73887a90f5a4acc0bb817f195e21aa0bfc0ef01da02c454d8e9e82ef39c43d487ad02ee0be41e941779ce21eac3d6817f010e064c0148f0510323b6c058818f00b601ac3d487ad173602dc0028adf093e126c0bb86e30db61b943e9826f15ca0ac449f481996de0c4440c808101063bba40cc0b1031e3b6c0bf8b6f06220c6456f80b71532056c34c8ec91dc105fe76d80b11d4e3abc75188190932126c2478eb302fe3ac240cc26f01623abc0418e710f521eb43118809926e20223fac71f097d1c363d5923d016239c402d87a9095e3a2477b802b07d22a9c7548ea71d563a8c9618ea5007203bc137806d0fc223643fa881901862524248861b0c423ac438687311d692b7e77e8eeb0d323c1a439c0ff036121be2e4853490d739c407680ef16a639920adc7ad010e39c40c98117142e39dc0ad8e8c901302c450a437f96b21f8215cc4a906fd02c673887ab01620ae407180ef01e23b6c7328eff010a4ab474c87f7016e2c7c77d84a5166a2cac77547f7863212a476744739cde218a15cc0b11ce23b6c3fb848d01822e6c05b8873000a21ac15c849f02ee2cd473a826f10110ae63fb8d0b05721eac7938f23093e126c239923d1e3521ae96f8f068fef3b6c058886f173602dc439800510d61fdc142880980b601ac3af87570f521eac3d68adf16462c7437082b10d321b6458d893f247a195a3fbcedb173621cc4358005016e21bc15c80b100fe05d4738805b0ebe1d5c3d487ab168a32dc59a8ed704de2c8c58e86e10db22c6c32b841f0fa6202495c80c30fee237a5aac0df07a52d1676a8ef090df0ae476d80b11ce21eac77f8b9b1e0e21cc0028ed9163e3bec43784a5166a3bac34c827316392cd61888e90963f21cc76c80051e0e1d7c3ab87af0f561eb420f86290cae37dc6628b1b04d22c7c155869905623bf45c892ad05e52c7e7758311193521be3d592dc857312e476d80b10f5e2e6c3a188731dd200144378b1f1db62e6c4398ee9000a0ae473887a90f5a2cd495e8eea966b1eac91e8efd01622cae34c8d44963f12e476d80b10ebe1d5c3d487af0f56107c58f874310e63ba432b8b2b149e3b643148b5d1bed2cae38f8a4e963f32dc20f84b91db602c4571831916aa2be414282731db12b8e3d487af0f5639fa570c4c30af612fa527c7a90f56381c6ff86e11bf121be38f8285163d21ae65d8ee890cb0f9473947cb86024a421bfc7a90f560c341bf4473891a1ea405881751cc23c3c95691eb035a11cc530445b8216116a313c8630acb236c437445b81120c1c07044558116116a213c7ab0926123c71242b580b6030c3fa88d90fc201b40008e2282f30d0407040b19ce2159405880e301da03bc07280f11d7a39741858947010a3b0c2538ece816302c44398b35016302c40bc85650f52161415a8edb084e47ac74e44278daa001403f8e710f563b8c77f8f0f0c4e09bc91e81bb1e36126c3e586231de10ad65cd80b682ff02dc3d483191ce21eb45a283ce816302c443987a91ce202c43d6830907a502c625c81790aca1ea47388cb70b6616e42db850d0f5e1eb45cd80b7092a4a643a18cbb000a0ae415a80b10e3e109c0dd817f1d1609bc57144278e3e125403f805b01861fd446c8877098502c603f81751db24afc747811306f602c215cc4b90f5e1d0c3af87570f521eac76e8efb0cae09bc38f8b2a82f305e4439845502f2107c65b856500fe016c3af87570f521eb421380b70cae127c15c8cbb10ca23343fc80c3036a05fc75e800510d647ac75c862904de2b82435c757083e1d7c32b87af1dc61d0c3148cca884f32dc0bc84550aca1ea473885b70a1a0c6420f8cc91ce2016c3af87570f521eac3d687130e2e)) (q (ReplayFast.packedGroup 6 0x3c425e48c98926376a462c0831ce5219604188648fef07143fb48c189322dda401c069100522de2488e9a916b0c0459c48b381962e8a036c05b00d9060603f8180849b017c126409980fa026215bc081056d060e03f8182830b01fc0c2442580c2109204ac07d0129111e041844688470184211442b80c210aa214c0610851094602f8250849f017c127414f80ba053a222c083088911260418448812f01f404b42bb81020aea225c083089522be46a88c8913b235444e489791aa225a417c8dd105d003e466800e914323344504849919a212240bc8cd102d200646688009123236472f47c991b21f22436c8d9115d215e46c886c90ab215c42a485190ae2142419c8571065223e448888e910b224444248ad918222b244fc8c1113d226646088988fa323843e848a791c2229a429c853116d229642988a4911b214c446487d90a621f242fc85310bd222e44588b49147222c4514889916622223e6c8db0f99216e46d885a902b236c40a474b91961d2a3e8c8c50e95003e3e8800e8f9b1f3400747c98f92003a5d4c3110de20efc16547cb80be1f2a07cc0f9008e4a7a3d1c0670f452e6e3c79274972302249264b6f8112493a5afc5c9247d2d763b6921296a701a48f14b47820a47ba2e5c1090b95115e0458456815f021405740ab810a02aa309c76f0c250dd63b9837484b3019c12c44598116116222ec08b08b91ade3d586b684c3019c130425d80ce097212dc06704b5097e033825e8597022416542c381120b0a162c08905890b1e04482c6968b02248ed42c981120b223e3c7a90f8d14163b885048d771eac35d443780d210da0a8c06502a1055e032815680ef018c03b40a9810a02a2053c085014d02b604280ac82ab01940aa415380ca054a308c76f0c2118663b786188c2b1dbc30a46178ede185a285c7710a15141e3b885068a071dc428145098ee2142235cc7ab0d711af63d586bc8d6b1eac35a43738ee60dca1bbc77306ed1e863b687a08f4b1db43d2418d810e06320c5c087031506460438190887301a421c443b80d210ea21ac069086901be21f806e884f12442134b358ee648aa596c3ef24492cae08291fc964b01349064b2380ce471258fc0b11ca52c6e0588e4e95cb02c47264adf8162392a553c0b11c912a5e0588e42952702c47204a4f816238fa520c0b11c7928b60588e3a944702c471c4a15816238ca49fc0b11c5d21ae0588e2c909702c471a483181623942311c1a70c4520a618c8aa89047208c15b481f8d9a1eca40ec1c305670194159480d8bde00ba404c8c110611f4e23f87b28c4703ec04280a923ae029a22fc06503860542221c6d105e110f621e8199032e403221ed035033641e216ec2d1059e40da15cc04b2419063e00e802b086d05fe2e684d882b701a421e40c39052203205bc10909ad01ce13682731f8d01be65789470616020c3d487ab0f5a0f4c94292870796033c06e81b3039e074c0378bab05ba4aac40e81ad059a0cfc00b8713016e030c311807308be063a039d285250e0c2c3d487ad07a603743d583cb00de4aac19f8713019e207400b8083128e06cc0e781d317560b7416680c30c4602dc039886a818702c456f8e3280e70c2c3d487ad07a603743d583cb00de4aac19f8713016e033c40e8017066e251c16e81ad1756074c0e79287250a02c45d48441154e188c65a87d300e63a8c1bd8e8280e705f4527406f86161ea43d683d3039e03741e5875f0eae1eac039806f018631fc701815b02fe0d1414f87131bfe193c59180b682ff0c2c3d487ad07a6073c3d58c7f0572056e0588e3306f638f2061c073031e0c2c3d487ad07a6073c0e98e7d0ada058470a406f80e6063c18587a90f5a0f4c0e983cb128e1eac0d680c302b605fc0378a8482ff1ea43d683d303a6073c3d58e7d0ada3b945498808818702c45d48ae480e70c2c3d487ad07a6074c0e781b301ba033c1e59287250a251c3d580c31096011c221817f142a1c4c1a280728887251c18587a90f5a0f4c06781b3039e030c06e83cb0ebe1d5c3d58a23128e0c2c3d487ad07a6033c0d981cf0186212c15cc047250e2eca0bfc2530366037404187a90f56110c2b68e151dca3bcc40f830104020ae461787171e463ca430d817e90970c2c3d487ad07a6073c12981d3036603744a3831b0f56212c7518e9f1d663a9450a8e5b060238ac714871701ce09d449f484b928e06b418587a90f5a0f4c06781b3039e030c06e83cb0ebe1d5c3d58a411096288e1a2829f0e262c6a425c947035a290418587a90f5a0f4c06781b3039e030c06e83cb250a1eac51186991dd21c4c19f806f14960ac4516406f80de212a511ca231d752a4e70a81991cd92a362c78b8494830c2c3d487ad07a6074c0e787af088239f42b68e151dca207c736837b057206642438a40818702c47198e3d06f6030a527c56d08823b947698267143d117e3d487ab149e117c3d487ab02fa2a5c5468a9288bf1eac3d6845e82b70c2c3af87570f521eac131834505320a7c0ad864f016e2c7c2b68a4f9c06293c591c6dd1bed2c7e7728ef31cda3b4c794830105a6187c59c487590a621d258dc64f016e21ae52786d910d5288e76b8e630332288c13a82671dea47f47654ae5816238e40c787ab035a38b40cc8a8495bf02c471a8e39175238ec7168113007a066407380950306) (q (ReplayFast.packedGroup 6 0x1b241a74ead9d5a3ebc759816f223d3ad61f983f10ed53ace7568faf02ca42f40b5881d20fd3ab6035810311aa3ab2758c10311a93ab683f8ea902d2447a754c06b1673040c49b83db038a2ce2753c74b075d3a7e40e8f6a99a701246694e9d89ce140a6edc2eb1bb53a6e81a8e4b22313a6683c80e720193a5e37e87c69d2312cc21b4e8f91aa420a746c065039e0382745c1d102a1396636186ba9c9f1c1c3e34e3586020f443da87c51fd2187c3738e59141522d61ed8e47154e0c2c18080851c9e03847cf848d04ce0aec0de8fe51c6a12c47f48fd90c5222d450582cd10420d3c42987190dd13a0e009929e9cff178c30848cb8046232a73ec6bf1cf71bc435c4cc98026482a415c3db061607141e4845f023e0ee215dc3010402020402f87fd10560aea061c1131992030a73cc30d0e660d3273bc263253d2a6e0328a9a9ce3041c7384e758e761eca739c1d30791393e1ed830b01fa01441738e4e9ce30f6c0e281f09cdb0ef4070470d8616074c3864e6983a638d2732c1430292046491d4e638e2a1c4c2f486ba9cc3040c9054e5f87c2108a725c03b1c95397637980e09cb7011c1ed830b020601045d582cd1c9f02ac1a78e418d921eca49bc1031df101ae0359107126e3f1c0b7816502d64494864881d210924de8ad8e4f22b639040718937224a05a446a9084926f038c8bb8301153a24da720d15b22ee080403f8301153a41147209125036a05a40b88161033242148c890c9007a045464b81cf2286054c8c987d70a4646548c58621093a236a720d15b060239049064e5990a62082729c11502a5394602c84149053073c03288289c9f098c1338bad2285393630d8436926f4114075918f126e462401f92db2416421402591431c970b4c5d54e418092012c8429143033600f2035c06b1c823f040b7816502d6448c724d0c7103a420a722c3eb08313906720912302d205848418ccf218d390672090c70202390e22f8015241539060ae8e3fa5b6420a719c4b51c6538f61f384349c770bf430f871d0dd138d618c9218904f178c35d43fd87fa089a0c9c5e90ca5025635f86ba80d7025417e8081040201ac16880e9056e209c1d6826d10460e2c3e5406b812a064c817826d1c6a01ac0b78a9d1efd38d67568eaf01f6188c83a816b1df23dfa0c9c1931c6a05840b49025199e403271ac193153a05bc71a4e39896210d271ac16102d23dac6678f509c671f14668403d85a600f2717c357075d38b623680969c5710643668486812b440404a91549c5314a421a4e25894a1352711c7370f653856016841680d701ac87e4dff8eda1eca428c2fd0c3e1c7491c824e829f144c0a7474b90a21d2a6fbc5f70449334618c8714999704cc114802e99771f4c1e44193812a09b4035c19315aa01ac0c9809501de080417d8ccb19760b4401982b70a4a209a665c20105f62ec41688ccb0fca0ada665c7e101de00cc03642bb857633261d583c89977059440e9024976305ac8064b39835e07c2035c19300d62b560b5907902ca3342465c1cf02a106063e285b68187060406182ba80d7064c0778095040202040e280fb199205ac03542dda44e091a035c0fb038a03bc058805f05f6020473d817316720594845907b20ca014403581f70b7217342e49089211a1ecc0de849305da2244055887708c2232a035c1c5016239ec02880fb01de01ac100808107aa208c3d982cd015611fc16e4525863e01b216ec1510052047c56a83730d9a0904241860d054d064e04a820105f602040c982dd206a0b440748dfe85bb0b7407180e91e7a2ddc81b8bb125b6403216ec20105f6020416e85251e790b760808b7705b914961688dfe85bb080417d8ccb05ba14920c9c193153a3e2a59cc20105f60b3c65d8525856e0e2c59c8826832703ec29280f703262a9c7238fe10c463d445d88f9f00a237dc3d947d386321f1a292c0fb012a064c5538e470c463d445d88f9f00a2385416680ab02ba05b47b58fe30fa6391c55381c50a49181e0de8fe48a4b05440ab8121023e2b5429286cd0ed6181c2414e1584020bec0408dff856e208c41383ad071609326fcc3e1084937de1768ddb88fe02aa685c7930f8d334e071920a99a3428c667c1cf0565333618c84b301c1332e0408cbb10460b4481b4cc98ade069c166882307aa07c23ecc2fb0fb20ada65bc877097931763e2831907a12b56014811f06e6091a04ac095196e0a1c13c916b0fae44da04acc5d223e02540b78fae91bb03fc23e80aa812b317488f80f3153a40f40cc83d705a20bec04088dd0002208a01ec03d03fe025456a82b69977020416781ff1045317617d8c5d207a0b440748cbb196e098c08092cd20fe066c01d80950fd61f9415b81ff226e3316025929e997740f465d9137198a41fc15c816b1f5d331696d8faf02ca207485e4cbb81d20b4417d8081007a07fc15b8823104e205c1cb8222996f0a147d743eb87da0fac3b54cb580a20bb4651c4810155326e0de889098bb2a747d78ee11dbe05ac62e4c9585da1eca62ec62320fd30be1e483cb06322ece3c985a10f8d2ec617d82cf00822eae0ff836b056e088c40b88269747042426a4b778096482a59cc3ad0f95188e027862291c34b84212482385f6208a46ec07d25a9189603e862491b7017c71148d980d248ba46ac0492415233603092c49197) (ReplayFast.packedGroup 6 0x44263bf87b8a20f041c882c1c501c1440608381c701c143fe259843aa1fb0c1c16d82050585438e0e2830b07b60f227e6d0e31f9a09cc8af4cc582023312871c28704da0a147db50e18cce3582864c6610cba356a844c0652111431e2a88e4b89ce392a85ec5dd0bf9423682580e1010e0ee2843c46708c64022842c7250fba235a840d085210e1a64840508b8d7a1b0c22b508980d214c2841c4b30f8d41fe08480fb201d0dfe248837f085118fe28d83f30f8e18fc21b40418d32010283dc56d088941e602a8146a0eb1924130504d8d324192825c08906220382822d23d0a6e40f636186b6a06f00dc01c9059196a418281ac1230fb540be3e687e29fd33dd434c8f6a9fc7033406587c50e253f1e04f82f29f830bec0ff82cf056d3dfe24f861d08493cae06f80cd04b63ca600b929e9e4f1c7c1944f2583923c8e08e81529e43146c78fc4b108753bfe2558efe9e3b0edc5b74f1b85d63c6607e80aa9e2f47443dd4f159e2a0f7264fc3dd193e06aa78ac70d0bad3c3e2ed85fa9e1b19ac3ce4f098eba0dca0a4c117031505160a4801502893c1e36c87b89e0b1d943084f0386220f42780c6bf0f653bfe1f784369dfb140c77dc75b24c93be644b88aa9deb085c91d441d8d8e1d1a209c41300321072779c0ff015511de02984771de30fa420a4eef8ece185a775c78f24c93ba61ad83b89dcf08f41ba4ee58f561eca771c35b06e93b861ad83729dbf0d143a04edd846e0dda76dc75f0f653b6627385049daf229c4164ed58816185a769c7730f651a7e36c869e9d9f178c35a4ecd8bce00ba724c7731c913b2e1a283dc9d930c441e74ec790b621e2762c13b0a113b0e2f385e5005d05e619781789d830aec3e34ebf9d72174a75ec6ff01c13ae60f581e501c13ace09e83749d5b0c643884ea9867e0f7274fc2bf0d6d3a6e3b787b29d330cfc3a14e93827a0dda747c8d31155396e25384d101c1392e09e85049c931b143d94aad86220edc5564e4780be21a497592a125e6001c1274e3f810a03ec0704e3580a602a22cac4550b2a3bb2683c7d52131334e3f6886299470f94613c42506ff0dfc0364bb1838e04243724289807203bc144806c975717a435a4735861a1cd4254871095ab047422f49378da2122245ac0cd01963344415c5e90e25209e38d861d0dd1203614d8d0690030c2c720834c80f3040c03c4645822e07040d0818a887b090c122835d06e50ff6075803f08da0262061c79b0ce501ae360882680830b3c0ff87d8807b01ac01e915500823f04061816f224504c61a680df09ad030e0208fc102ca05ac724404780a6328a020c1030082448c0b48e8e8083011c8c1804101d624dc81f4047a5b6420c0b6815d230a431c2e68937035e483a020c7f9227a07f402f91052306099c71f87f9227a01fc088804106d62c948be8937207e066c23680970fde200440b800f07fa04c201ec06b007a038c02380ed01e2039456a80c3016210f475d817302ca413481285cd03860f6c0fb443d8162391c5d880850386019418583db10523a3438681f709920f441a787c705d60aee3a687b2818702c48258ebb1d71011e061803d1d5a01ac02382bb1c6a3e2a15dccd30079011e180843d0ff2038c03b920b04c6011c74c88b501ce3a6a061c0c3007a038c03583db038a07dc15d92db0b9a3f8c0b38e9e857700f4071806b018607141ed81f1034e4b6c79e80eb1fc1030e01e80e31d5a0c0403580c31efe41d43fc90ff00820dac1338b251756392c88482cd205e03e40238377053e487461380aa818700f4071806b0186191441582ba8c8b17341ed81c503ed030e035882b007a030c07a816121bd030e01e80e3101a030c46a8f8a8187203401e80b301c63ab4180820100d60c2c1ed81c503e206540d380c30c89203640690a302ba41e2406c03d0166038c7568301040201ac75980eb06160f6c72d81c51019396e4a38f6b20ca3a4c81287f901f242cc1318e5a901b07c40ca80c28c8b437c075902485770aec845815d21c10aee0b6816720c900f615d8645007917c62f8880c8c8b05bc56a46078c7e19143b542bb807a0aec0b5907502ca207484b42bb80d6041c01e8ead1d520aec1ed81c503ee17340b2881d02e6438215dc06b1d5a00f4754810706160f6c0e281f702ca20740e2817321c2172430390e3037a0aea75dc56f034e013c17582e724e23992754c10706160f6c0e281f103ee0f4475481ae9d7305ac8444ea99c8e0c2c0428e8d091a169475481bd02d64232754c30b0575391e0b2816b20c9181e86f849321c500f6303803d1f1610f471ac161199e3daa21ecf8b02d23d4201ec06b02063ab446a803d21fa05a483a403d8ff2040c1808ef9087a22d401e907b02d2446245ad00d02d240d2303cead060201ac0838607116a4b6c5538e4707b607140f88195034e3cf43d9803d0e763e7c1748b3986160d3a45ac10716723d441ed81c503ee17340b68fe28c0f01ac0838ead060222d496d8aa71efe391c7f081c507b607c40ca81a71e7a00f47cf830b0f660ba41a5834f04c60a6c38c872f1fce3fa424a82bb1c6a181a738c5a10b9d22d603581071d5a3aa47bf8f51038a05747b580651ce222d40d74c278906443c36186cd0bee309a759c10706023f8484487f9229a01041338bab1c960b348258b25008e02ac241830b07b6))))) (q (q (q (ReplayFast.packedGroup 6 0x478c346c6cf0f65023e34680d1011e00f2346d06f0d1e1e8201ec07b20de00f43468601122e261c43f892e807b01ec83788ff11e20344012825900f641bc465808b010a022447b803d123623d403586c50d76248417982f50d72176418d82170daa1c9448485fa91eb249c06980d112561c4436b90f506f645d201ec03d072225f201ec8f101a2009412c807b20de034c1c8803d11ea247c38848f5872223d404389012229247e47a808b010a022403586c512f60bcc17a831b042e1c947878909912e22f247ac08b01121b5436b88f5130124062b48976807b034c068808b0112021c01e86970dae1c448db48f7930e0e3c49748f58d8a1ae2478c07b20de2714478891f0cc626f2478c07b20de23d43c688ff11ee23c247ac65900f641bc3d088f511ff28444c18391125923d603d88f511ef199c33689210c02245a47ac6590f4201ec478c987125e19a4500860110ff0e0c4b24601810a0224367823d05e90abe0428089066e0ab611882ee80f701ec156898f120e23dc2bb898c855b15c44c6419d8d3245820bdc87f1102145203dc8f500f6241c156817b055e067493242af91e2155c2c08932833b0344047c0cf011d05ee48388fb02f647c448388cb01a2033c157817d033a023c932419d810e021480c80930046004c0448557028606742e6860111fe275c4e782b1029a424a47fc08b010a009c0098e2b09091806009808b004e0224043869700d640ac01e8419139e053430046a381a6034404580890eb21e343c591ec855f034406783d30f1649942ab9188855b01ec8f789f703bb241c2bb890c80f747bc03d815993f615c44fb407b91ea01ec0ac81dd055a277c2b989ee855b23d403d815903ba15e42b889da83bb02140438b9b035e04f41c2895a82b3056403d817b11ea232c1568b9b03ba2402156c2ad11fe2412156c17b11ea232c06780c50046004c0f98143033a05f44d841dd81a6033c04389e50b5e341a0acc07b11ea232c4bc82ad055e26c40bd808b010e022401e87a1019e031401180130ada07740f98143033a23c4484815900d60ddc1ee829b087906760438085203241c41bd819d20a9077606780c50026021c5cd89e7120207cc90581dd211e0dec87c42af819e031404480870d2e0abc3518b9b126a279c48081f3056205f40ee90fa8d4705ec06780c50046004c04386a311e205f40f981432416423c1bd90708d470ac406780c50046004c0f98143032e462a157c0cf018a008c009893b13ca2e6c0f9814313e50ab603d897924ca1e842c286a3055a1f1c157856313de15e44ed49798f1e1e2c4f289e70b1227b2476c7110e6f1f1c1e946a3a3c61db43d9817b01a60344067808b0112021c01e83d30d2e1e2c3e387a124ca1cac38882af0cf21cdc3694601810a26a42c6c58d204e118c811458d88ce11a4868407b80f6143406980cf055a1e2c3d092650b5e1f1c157850d0ab10abe3b691e3011602140118025010e06bc3d9898909fa140409e872b090a0d943b586a30c021b4a156c0d1019e0f4a0bdc0d1004a09844bc80918f1a1e82047c78b07a501ee28680d3019e16bc47a88cb018a009c0098087086a482c0f99099029a423c03d89050b0e240a03dc1bd0116021403d808902fa05ec49d88ed13de16340ee909d2036428c85082ad055e023c04883e51455423e847816f1eb542660a690a902de3dc2683c17d21320dec881498981a6031439884d892f3034401282590d02098239bc0d3018a022c0428027002625e420c848509121cdc26c497981a6031404580850d9a1a0c8c14973869a0f7247ac8f512ee15c44bc496f8ab2499247ad1ef130e232c06980cf004e021c48388f512ee05f48f8897312de155c932878d0f16056c4c485b70b26341c8888511221925be4b7890711ea05f406280230026021c0a1920b025a3d0c0b29054a3e3155477551efa3de47c41c988f50aee25da87bc4e70b421e4c299502b811602240358085004e004c36190f69cf71afc73d5019a0320dec81551f1920e0e4c4bc51ef8afa0e4c8f748ff8af223fa8f7c8f523de15e44b751ef810a021c0d7813d073e25328f6c6bb0d7a1afc38a51eb8daa1ee28eec23723271d9c91d50778d9241da87bc419091122662c1857713a1211e44c8846a0e708cc177506f810a022419f91c4920f021404391dc91e7154476c41598116022404388f300d62424158909320e6056487d48f391e60b340098025010e091c483821f20de43dc0ac9090833b06748475077811602142658486a06717742fd49f3920627cc0ccc2b1032f02248c981970332066c83b4197a32602140449005032e40ca8f1c0d1019e4a928eec1ed0359476e2ee82b108821a828e9c90d0aee27da8e8c62f0ed541c6042808721f241c40ce902aa38b1b2c1795195915a213a8c9c0850112021c81690fb033a41ca651c497194539ee04580891cf5464633586671259245e48b894d073a246a48bc3870722245a8c7c7f907b9462e2b88904a31316044ed51858b4217428c1c4d9090d45f64c389a522ef0e044b2515f810a455604381aca29b22bc472514381a6031426c513d861e082c12d512b8d8e1eca894c0530155084610882130ed5448e3b582130771447e25a87c50e291f2602f81fd0f91446604184991121166e2de859aa21f443c2de85c32255443e8d185bf2251) (ReplayFast.packedGroup 6 0xc3c165453d8a9214f469d52238efa2f2a90cc54917d9277e07889de8c7f148431f5037806a40da665c2351995208e04088228c571dfc31546238f5e188a4ebc3e313ad3c9e07b8f268b37124c2cd437f81e20dfa883c0f32551209e24f882690a309c442850e1820a23524f9c30913e506160de8184a0eb19748704f0f8616441a406c10b1019232607a88c8918b126c4624865892e21923fbc1090fed230603088c09d6f123c91f4eaf839a4862755c1c302a53a960e792b29d47196c7874e89862e41d262ec1d318b9376e07f8dda916703f445949bb8162488a494c07f0f56020c757923d1d56020475289291d463a2475b875f0eae26ea767c6c11d9d48be0e6922ea1ef154c87b4b45861e2d128f1c7ad23c54aee02c8416a5730fa428452b7882e140a95ac629119926ee314865713754ac610f82d6a55f155c93252a78aae3bf2952c68101214a6632c87a0a52b0c2412f52938ece194a845c5e30d82184a4dfd08b0d6d0dc61468370919b26fc4665291896a074c3e285b294e315cc2c0857f14e14a360b68f409da3357c7688d649abf1b7436c8d5e8cc7198c330866d15fd198e58286631ac54a2e1dc82db24894a161d2839f17a149f66ae866d15f949ee1ff8af2a4ef196c3338d62a19335748648d58a4eb0814122524f8ed60fac926c5ed005d49061f38b52a47f0f8c2318444a4730ee41e952378c6a3a425c8c20b172148be09287daa457040403b5225808a17dc2015219895a16ca909c6c30bde114435a520f86961b2c1a85209820e0d2c8618350a407073c1e851ff84060982113c1fd049a089c40a881aa3eb014c05350699eaa059483451ef8a8215148e3c5471b6d4706026920aa36f040c68351b180ee01d406680190869279631489e4a1d3036406b86c921d11d4e3a9874d0a71462e06c80d70e561c4a847c1fd211d4626278876a8db70f9436d48078086201a8b0c7650a11447e2af855d222b139c284497f92fe1302888c1fd0499443615891c68c571b7431551038dba442287dc76921f31d7429c50f18402236a505c3011415439e40a8836a1871b2c3d9508f84ca263a838c01d00221dcc3b88146a04f01bc5534f3f9fc211a479f46558bc2184a328c6550eb219427f8c7770f6d3d1e36880a509153bc601080110d921b1c20b4c278f22409a503c3e5088913e610f85fe82f71e2426f817b09f126fe0068001184d269e3c587a0929f1b1c30849238eda48d248ec06500c6423a48cc9231fe23bc42a99071123225a44d6814d1e8e25a44d980b101b2035c06a80c700ca09cc0b5816f21860e1448e8689129e26e44e184bb134e3b4c3618711137e1b5c8568a0720d93d1e06a80c700ce01940b5816f070a416c84d894f140f04f40f949239de20354063806700ca018c4918f6102ba05847a38f8503e604f486c49239fe23bc42a9907112d226b41c78923123a1c6487389b8924705347f8855301b20354034806500c63dc47b485b5071e24743e28f750c52248c3448a06a1cf035c034806500c60dec7b88f69223e18a47ba491d8d022472868c5791355430e4b4838f123941c6034806700ca25a486887a10f1a41c44dc90c321ba188487850d992d20e144a750d1829a26b4811c78f0f413fc67f8806700ca4344875902322e13fc67f8891d21a2499403280690a62036406b878d0f161e9c3448715135a439c4e189b90dba272a7f8c06900ce019486885311fe2459c86c90c29fe30194034853104e63fc44d650f78f1e01a403284e70a6941c606c80d50f1e41c2874c6c30e213fc6034806500c63fc47b885111fb920ae329882b0ca9439e0348065238246c428890f2a1b314444d650d181b203549328eeb20e31e2c2da4fed82ce3d7248cc91920e23fb2847d057211e05a485fc1611e81423e032905700c63d167ae815d1e89415e0b7816b02ca415a838c0d901aa16ca7f6c06316361db47f687b301b2031c26c86c909a93fb6032806321ce05947f6502b90aa23aa813c06900ce1bdc32a4fb18d9e08f4777ceef247538b63668ed292331e2c3d087a90eda409c7118e2c922b24641c2838f1229246648c839b129538b63c587a11c5a019c03280631f61409e3c587a101b2031c033806500c613647168fb19eda3ec4811c37b12d138b6033806502ca439c85f89690f8a38b280cc5e10ca53bc64d58579136538b6034806500c60dec7b690d921d209cc314891d0d0226e2715c1fd10c621a440a92a11146089c12883870ce1341e14f807693e70a4c94f801704b127b635886b30c99263e17e88da919b2334127480781d606f40cd856d1c5a201c4c749e783fa2796182824e93bf12f4292c52510f5275e2478463088a100442e8870939f48a421b49bd87d2115a4c7c1110336060a4c6c20f04b106162b68184931303ec0d180a6930713b44c0c3f70ed525f63b991d6926b07bc49a497b835a06c408b87da92f312bc35683f708b125de2a888f3230a207487b495b899a3afa49dc175076124d626685d2926701940a9802301c124b63d687b2924f1bdc48fc7910f8d246e3bc879c922f17742fc4901838a412a47fc69b253a1eda387c3190e1d23de3bb879c91eb06b40d5804f015523c6309861100b23bc2453c35f026e0dd243fc5dd1126229c34d46bb8dae177c34d408f8da20294179403d80f600f4047807b0eda)) (q (ReplayFast.packedGroup 6 0x35ca544d30f12b62fc43648da125862a249c586c925862a244ad838725c331942b88c66a58b2dec2b88b7ca5871b2496292c3267d4b1619f86c9258936865f886c9261e256c5fc8da115124b826d0c95b17f21b241ea808b067e4afc9bb92e097e34c3c4ad84552742128c5f8838718ae15d46324bf197f22fc451b928f25c129ee3658e9894f329e42b8857714f529e66d0857d14f14c3e4ad930f268a4c6467a534592b64c3c9cb9344a74336ac9cec5751af14e5e1cc930ea71736ac2b88db6a61f256c5ff8bd312b64c3a48dd3610cba246a9c4d361253a1dfa7e3c38118fd26262b98e0092b726241df8fc712b54bfe363892c9f8f1eb496984551d831b246ff495b9d823b5c4c493890d923f1c2e992ff12b54e262b9857f18b2339c1c68d86a6471b2c4964e9b8d8e3a6a98bc659134d3b064c48d8125fe4c2477683e91d821bfc54086c9125a1d541e3908d099e49ba97fc6c925fe3a5a540c58115013f1e36493090f5a022c49692d1078e1d341e293231f8d3b063648ec0a5ff1d34496498993121b24960c57f0ae63442542c64d0cae19fc12c4989a6be16044c492c11dae15cc6098e01150a4a3c97f52c193122bae2b985791bcd2a062b98579150126269af898895133b5c94792c093133a6c9ce8ed70b022bac54489889daf128c9c44a89887e4e2c2e9895b01be033425792bf0e7e2a242b99317172e37cc5438ed703da1b841a5867f1bf54c5e1cc931703da336a98bd2c114a92a262b98e09262e2a229c5c5730afe29c42e98d8703da4e82966c5730afe36224c4d39d0b022c8426585d30ae64b3460b495ba612022c7768595003203ec4968989014e1d541dc81e512b54b3651c81ed261a2f52590c573272d2bae9ce858127164b349d184cb0b9e2bac2578595014a15cc5304aeb8a763a643a1873f067619642b98b2111ee234444a839919f62bac2ee821d0bf54e8e22a84a3095e3a642b9857f27424e4a966d38b273a16042b9857f181e305c51c8bf3014a132c966848b0b9e12bc1fd853b0e7e19649a7d34f122d4e2e9ce8581271615cc2bf8e091512362426585d3262f07b498b477f8dc21dfc3db53a18732339a9ced391272a15cc9ce539f870e2d3a9cec57927370e1c63c5399870e2d329cbc57f17e54b1604782bd25894e562bc85731bd52c86680839516414e4e2bf8d86a72315cc2bc8c0c9b0315cc2bf85791b014e3e2b985791bd94e362b98e08a71715cc60c538989961152960c4cb2712174c1ed92c0a7133bb400c92cd126a029a9c3c4e117c14e16289901293e7040c4f953838afe29da53ac57f14e93be645188689daf177410f869b1df23b5a522c57914893b361cc8a489d831eb4760440f8c32184c2078ecca6ef132c2e9895726ee2f4a9c0c6850e8d326664c8746a6ff036c0f8537d8af22a2a9bdc34701c13b5e2ee90bd0bf60fec32c848b0e7e1d1c04686d506361a6c76b82d8a6ef24d49bb5379868a1d0a9bbc1e7077603829bac4cb0ba54dce92d83dca6e3132c2e7536f89961cfa9b6c78b0f8d4dae34489a697e3160c5f85369870e31c29b3c051015d4d963ae87a093030fd44c053638d121e826b9c02d003235ca9b0c5df0dc21a6a8f5d1eb0e7d4d7e3b6892c9ae70fdc1f486170c221a141204a73882a185a537ca731ae629bc2bd8a7a9ae715f42c18d7294e715fc2bc858114e54d7602880a8a6b729fc2c18d78a6b34c6c5ff9357a68a33d298dd31b26214d56423836ca6a70cec11982f0a6a317e49a7d1d911ed4d361fb85f2a6970e4455a53498bc219dc30952bf89464afa96fc67d25bd2b0e1f784ab08b12b065608ac715864d1e3709108a68b0e0463753438702320a9a0cac507122f2299fc7ad067e0bc417992c1192a3bb43aa802b0772072c0c64fc782f23f1c070533d8f521e4c3b5533b8f1a195a99cc7950cad4cde3b8892ca66b022c8e585030a0a0fa409a802ea667373c640858f21314cc63338beaa65f0e9467e532d87262f2a995ceed0946122a95cc08b005e050495c532981ba0f42993c58f1b913b162068ec4a64b03740a85323857a4c2474b8eed07660f1c1f4908d013e133c245532183da25ea98fc02b0032051a98ec0290fb54c6e1cc9319870e30da98bc3991a054c561c38c38a6270e14641530980424c22985c4ed005d4b16985833f258a4b040108eeca6232f4c987c38d17754bd697a8bd6a61b0e345df530b814a022c2578eed00420fa47a384cf01c2061c0e281aca6130364776530787ee3bb274dc7ad1d354b16052808b067e3a64960846f25894c163c7852ea6071d5c3d953018f22195a97fc39919f94bf62f0867b0c994bee36e866117114be60e4811d03194bde08484d8a5eb0e345e052f1895e1c4a977c571182d4bb64c18eeca5cf19e42f092dea5cb19e404852e38efe1b743db52e18ae22fea96fc78d0c99358636c86e11ac1383e36c86e11c1d4b762c4858f1b2d4b662df897ea5af00bc1b192d589de1daa969c78b1d2d4b4615d8e969bab164c6ea52cd89961652964c59321314b0e15e808b067e4b04776802107d24b0c962c48b099e39b2961c33f2582022c04f8e6ca583131c95fc4af0e85256e188895b20954af61c089849acf22bc45586a09abf357c6b352b3886a195a954c6d917113a3e1c38c869c2f385c1c38c8a92373a3c48d523f8416) (q (ReplayFast.packedGroup 6 0x4d2e9e4838d26954f2655983a317694f1e91e852ea78b152c6aa52238f3a23dc91153c3870e2b4a8f9c81d23e54f060a392e4a77f19945f3521997c648645ee53bda50a47be5f6839719c930fe2b98cf895e330fc1c0838315e12b261cc839d070e2b228c1c085011603140699182a38f15c46d4453da38e14f42a791ef1b3d471e8e393bb1aa9471e8e38d98a77714fc69a53b9886a19429dbc087004a4e8a982d30509154e9625d8bdaa73711549c4c4ad095e4db29bbc393177d4d0e1c98bc0a6831df43bd8bbca67f194c32682570e25150e2a1932b86b64c9609e83728a874c242a18a3aa60b113426c4bd9a6822f624a6c393129928ee5f98a3aa5cb379c969c1c503554ae678d83dca49715742814bf38af615c45f951f789ce4cf2895c0c5019e07dc8af4ff19c3200bc0c4c189274538762a38d349c330d841b1802e9c23021c04281ae9be70e141cd8ac899d734042ba8cea9b1348f422a93250a71150e2a18d89077e4c249af83811b25379e0d581af01f607da6c9c57b0ae2316261fcad9072a30fa6c7d32b091130ee1c283971875362698483851bd5361606f85ae9aff1dbc8954c8f870a323a4e9c6d91fe1150e2a189d31afe36242a189d31afe36146c7839f25a1363e20884090b5a139c2c2921f1232154c28281351b1e00bc91480cf0b65363e3b787ad06c2179c3b54d858a86274c6bf93771b0a274c2a18d7f13aa3a6c1cf8d929b0b274c2d68d830a8635fc6c28e169aff102c9258d7f23ed363632c809093a736344e993090af634426c6c57113a535fe363876f0f5a492c2448e230c2218643b28767274a49124e9c9d31afd362e3638dfe9aff4c246c449d393a627561c28c7893a7379c6c6839f1d36363c36c840b0f5a15d496889d313aa37cc6bf85930f02138c3db8dff11c637ac3048355118e177c0488d8a9be71044204876f0f5a139c98285531db204d46f9878f005e0d843b54df38bce17844e74d8f8816363a6f3cd8d073e3a6c9848d939b1e1b642ba92d11b0635fc2c9878109c61edc4728c5b06aa22bc2ef92e51b15363e2ba8d8e8d3f1b6446888cf1152473c34f85631fe136366f393091b19360e27385530a0535f6329864f12b712cc21a45438a8612b40e985b28a870d9c2a1923d267e10fc4ad93051b26115425792e71b1215c42bd8d7d2686360a4adc95b0a852c9e1c38c8492b715c44ad839f1905256e1c38d488a874cfc4ad87ad087e38642a18dff0d9a36249728deb06aa1e0c69f8575164e362a6f5cc790aea316a2a1c5431c3a0e1c648454392b638642a18deb09ce4cfc91e843f0aea37cc22a845d25a2316c06e802b0eee0d540a88b270a721e546c54df389ce1dbc3d6843f0d9a102c95c8ec50c2e18446f983550f060e1c5938e110cf61e5491382409be70e7c64745438a8637ae9cd8dea8a874cfc4ad8e190db210fc2a14b278d76177c9c488ab0ac222ba2a1c5750a864b4c96845438d9a102c6f985e10c22196433d8543070e0e0c5934543991e150c5c44df39b4237cc1c38c889c331eb46f485751b1e1b346ff8e19070e323295cc76525714ed636c87810f712d763408b5ca6131dbc98453b38af215c46d353b195d636ca927c791249d4eb63d6802f06c2493a9d3c687134d4cfe9d78571266f0e1463f530589ce4c126c6c5751b194c26366892ca573102c28486cd26121d9c2f383f727463bb408b80dd09464e9c0c64d938d9a4cda4adc95b0ee24c249d68ed7261e4c8c2e9845508ba037c06e802d005600641fa83e92572364c28481a1267d36162bd85711b094ebe1c28c8a9237256c48d93ad0aae3b5c2e753ad92b64c3c9bb8d130aea34fa9bbc57b0ae23442993c589264d4c162a99304a687163c9c4491b92b61dc43d6930912363b5c2e9930f08aa117406f80dd005a00ac00c83f507d2364c95c850903421ecc365933fa7460f443ae8e969237246c99f92d1a5a215d42b88d90a5a337ac2bd8d868e931d241b64df39be615c470e8da11c2137ce6fd8da11c1136966f985711c152fc607e80a695174d0c6804a87950e37ac2bb8a8a950f15c42be8a869237256c3d6933f08aa1174251802d07ea0fa448d8e970eba0efc5f885d31b4a14240d093a30d964b425f8c3a519d128ee5fa85751819246e99f845d07ee0fd400c802b005a115425784a301be0e7c984923d12b610fc9bb8bf11b2628ec99a853b275e4cb448d93ad27554ebe1c98bc2a75b2a143ca855ca75730742b88c10a75330642b88c24a74f022c762802f07d2122c9d2c1a50a114e8e1dc831105894e866078571183528ee9d08a3b0aee30329d0c5710afa28e26c9d28f257136266c985710af636229cbcc870ae231ea9bbd33f08aa4d8606e80df07a1364e6c985751bd933a69af8ce90aea33e29afc5710af6339a9a2d1d90f39295652a857114ad369606e8da4a67f256c987c77125bf1b244964dd38b26374a422c845112e0db46ba85fca5a70e1c62d52c38bce08ac309529d8d8e178433b8610a2131e543b54e9987262ed26d2c0cd094607c42e94d7587f604a42844a89951229dc2bd8a8a9513160c2be8d9092b7256c6958d750d924d7c5444d759512256c91e845508ba12bc1fb92df25a634c474c8da50aea35d274cc43f1b431b849b0929d221135ee6d68d738aea35ea5f8c6c708aa117425184af1d32) (ReplayFast.packedGroup 6 0x17062ee88e311ce225441788a90fba42f416c869b0b821c9a475c78109c6164c4754b859b8e37a49da8dec951b0d6c9928d8106b64c940ef8a8d16fb2e342b98b7c951b077c5468b9327d2061c3d68ec10b5a0f4418c830b170a15cc6cc8db91b6a164c8ce4b9399f215cc6784a8d83be2e3c54683b5264a25ba5c2c38b18f12a360ef8a8d170a2e3e61d8bd707162f025c2c13d25c92d8e0458e94962b15cc5fd4a8d8f5a1db43d9878b27fe0f1c1b1835b0a864b949fd8a8d028e03ec08480cd0032015c2d78eed26da1214369872b134d2c2e5e08c2527b23082546c1f727f5218670793db1c3516ee633838b19e105ee0a6817a83bf16ec0ef8b9b0af217161c292e083bf150c0ef85bb15622e6c58a45bb8a8616ec54693a1070a4e5a2ddc5bb0ae24cdc2a185bb161615c45b187ad0b8a3b041c28d928b8b163c3c08571070a2d34640821f0b8a230c4718ad1112a4a944309032908b05349528243216d137626e884496c70e146394b0b8b762c2c2b8838519092c5e1aa8789115d16ee58b85bb0ae22f822ddc1df16160d6c9f4890924760dcc0d281a1042e04f42d683dd06361fe42b88b630b7636025b1c5791b4d2c5e58593a916165002475c35511d52ac63c7876d0f5a0d6c93393e924760dcc3d081a5027206841ee892d06160a6c4068739048a1b4c1a6802d019a10649768484951b077c585854306b64fa4484923b06e606842d683dd0ff215c46fa8c7b1b924c9c84c49099e4a05540148363274523ae8a693d891871b6433487b7174240ca447c02927f516ee3d68ec12666177436c888f0f7a36444718727112a22a425c85ba911f15e496e45bba17a1a6c1fd843f0909077e44781df0b75223e1ad81df10ab4c946c045bba6be0e5c5f943d9a4ce36020efc54303be223c58b85430ae221520efc7ad1d82077c1ec857119fe16ec93390e887b315c4447940507b20e5c5a043d9a80a223c0ef912b0af23f1c3c78b0b0eda230c27385531b063b6409a90f702760fec20293ad0f4a19641ec93dc91870e5c5fc488f83be499c6d143d99212245a0efc7ad1d82150c1ec81df0ae237c20efc3d90a862c2c9628b170ae24c9c5c78def1b92077c36c87810f6e230c4754855872e303a2e2cab11b9a1b643de45c1811a0fec21f940e87b31eb476091c907b221545ca8a8d0af215c45c28b9303be15143c085dd0db217043db88e311d22254454888f0d36171439089170bf601144eb48558ae22d8a1ecd1c90f5a3b04a02857107b243a499585bb872e30521ecc571063a16ec42a8dcd0db2077c3de902b07b121562dd831d0ae21e049e08fc70b831b643db88e711d61f7442a87270b820f629e0c35b27824c949d953c1863a1b646c887b70e4e23ac2e088c390aa4f022ddc31d0ae2163c2dd8dcd0db21c9c46188552815373e2c4858f1b9d502e0ef93c0a80b15c466d51c996164724a00c35b0af215c49928daca7830c741ec52c58ae237d28eac5710af22dea546c58915192ef63c087831779467636c831d233947269d48571072e340a6f9c3971be5471e27e84ff1df9448e10f82d7106640ca44dc7ad22464e8a419c83311352c2e1df8b0aa1d315e48e34c698af231a26d1c5790ae2348a67dcec5080a38625cac57117292c5e2b88cfa96172c2c1cb8b0b0ae25002585cb0b281615c41c58bbe96174cac5858b158af25032585d3c1030e021c585876d125a1b243c585430f5a0d6c1e29411162a48ec1b989a724ca085c3eb81a1034a196414d86810ab243a49b685850a2e16a448c876b01c2176408684b90af2471c58b85fb18d315c46d14b17912a22ec8e492c4962b15e4a088b0b0eda24b43648b1507422c5a58acb0b0eda24b43648543134e1a3c9e080870f162c549b692650b0a24641ad876d0f5a156428b923b06e61dac91381390bd63fc258acb0b0eda24b436485430f5a504458a89a70d1e0d6c9e0878b0daa5014317876b24ca19643b6855927e248ec1b991d50832085c0d2848509721c8c45d889520660e2c63454118af2335a874c6c9280a43a43888ccb09524fc41f68484a81f12e424253c196164fa49e0836327f607146f381f7028e013c066801900ae3bb40848484a81b15c45fc540b8ae22f524b7c78b12dd50265e9838b17754f069e093a2a80f12b42d75405895e26047764b0b877e2c2a7e3cfc7182550061c28c38961715c42a194010af62c2aa00d401134d500e1f58416a8031db43d6868927f9337e66f83a115f94ffe3d693a3077200a401684f104214ff636987b2a7f706ac0d6804f028d4fe618b898ca7ef151469053f58a8234d29f9c39318d933ce63c838b19f12c5658a83a119e54fc6276933c96172c2c1d08ce6a7df12b422a53ed846e18529f5c4a308a94fa61ad924516694f9e09c823f06e94f965fd85731819370e3d087a70f1e1562588cc6507062c426ddc58f25c51dfe6e1877f1b754f8e9e893e180a606ba9efc5710af236b2781cf0307714f7618e8ed10e494f0600b802927814f6e36b8e128a87150c9848d809b2322e48e787bc9af335e46c853d98db21e0c3db4d798af215ec6bc4d919b6e15fc6c853d7895a11629eac5e10c294f2e36393488c331b1c30c4d819b024f2a9e9cecb15a14f460d581af01f602aa9e7c017005a10529e6c57119dd4f2e686857b1a494f2634282390c31)))) (q (q (ReplayFast.packedGroup 6 0x1e044ce838517f1267636c83dd24760c6c10b8b869337352c2b98d3092db25b44cd85731a55266e2b987ad1d82266c696857319ae34845b387810b262b4c10b821f24762f724cdccf7071631c24b6ccdb0716311a4abc5b7098a175a484c1df03da4fa49fd48bd83da48ec1ee87a107760a6c406834d251e215606685b68043008442a48bb917615cc9ce48bba72636aa42ac3bf06f220be2b985751a190de61bc87d18afe34421bccc3f19dd008601083bf06f215cc1c0ccf5071631ba1bcc4611a0238046d58b971ba2177426f83810e9a1dd43c88909190637ec18e865b0dae1c9445d88bd118e22741bc862c870327d41e381df03124edc3d68a8b182e1dcc60d93ff105e1dac5cf83c5183e16142d28ff1260e489c3e8837507f604a463a402183be06249db87ad0eda1e2c9ff882f0ed60efc42a801f002200842f9899d0ae6266c4b683811786255a4cecc73133921563b6878b078a1eb442a876a98eb36ac6e8817b19052e7e1e28543173e174a639c38b12e9316e1ff8d10987f0e2c6324855830e1db49db81df0f5a307c61f85f3002e106442a49a3a57a268a61fc1df030e150c2f68ff10146308c2d28eb9260e06c402b87d098471f1c2e9870b1d71138627084e31b3d307e1f583f70fa1306e09c8372978748ec3d08681048921563e893891dd920be0c387ad0eb613c401083eb07ea0f143e8c543090a068c04e85d30b4a03822a1c4cd098a03820efc7d10a8620bc0ef8e0b178621525fac76919f521563e88543105e077c7058855264a1f4441785430b8a36ba5e1c35b10ab3a3c60d482f90aa0d6c41787d10a86230a42ac7d10a8615c463d882f0fa2150c42a838727412156992885491870e4c1cf8bc290ab1f442a18c68905f1f440ef85431b491f460ef87d106b620bc42a8e17183d215641787d106a61da442a88c30a761414281812907f6308c61d8b6c9187308c5fa88c310aa20bc9cf821f070e32446f58777261e21143338c8c9847230c41787d106b64d0a5facbf5073e230a5fac7d106b620bc46183bf25e9230e0ef882f0fa20d6c6478c2290ab21544178bf5070e230c6334bf5905e1f441ad93e4905f20bc1cf8bf49877087c9aa90bc984b2ae47658bfc98434fbc6c44bf58fa20d6c417857126ed20be5fa81df105d2fd63e8835b03be4bba417c57126251f463e8839f105d1f463e881df191e20ba5c2c7950ed62c4e2f5924c95a71b6418e85c10f6d27762f682550ca520be3e889dd264a2fd43e8882f0726322a4eed34317e920be41787d127c920be5fa882f0fa206249db87ad15a6308491d8217074e2c4c5c290331126473c9a389dc970b308432e89dd8a9a1dcc4ee8db1170a2f02610d3bb1a492c4e2a68b1295a72fd441787770fa2308491d8373042e491442281a10cd6199c5698ecb07263232569c39315a530865fa87d1074a337260ec6670efa2e3a417cbf50fa220bc9929342969f1014284482f8fa220bc5a74bf58fa2077c5fa8c22981f016420b8c0d805a0912601c78117f705349348baf975e14525fad32510a91f462b887d097032a8c7658b8097e70e4c5a54861843621825ebc3a51d311f465eb854f0fa22f5c49e87d117e6368c1df8bd717f62e64642877d17e91f463e8937717ad2fee3bb939917eb087c1c388450cce32049878d9297e72f5c3e88b1697af15c40ef87d12626305a3e8d3250af21f425eac39318fd1dee3bd877d18e52f061148235005d1f4642a87d117270e4c63547d18fa221545c98bc10a9e1ddc5c74bc18cce19ac5e0923b248a0dcc0d08ecb27e52f061c98ace977b49145cfc1a106e52e561c98c3695b72b1c1c38ada972720bc9ef4b8f9dea21125c6c3d106320c543284b4386aa1e0c457485590aa2d0a5c3c5c10f712e1627685eb22112d0e0ef938a962f2c541cc930c962b4c545ea4b0b8dee249c3a0870d0e7d2a3664092df18b127561c58d089213381496f8d8691d72d2c1c38b3c8b770e4c2dd48c38ae631e2430c66b108920be1df882e89ef0d5427b48458f3a4764819482f905e21144308c3f0ae60e3463c4861908a21560ef9394908b20bc67881df074a36da420c38d18c920be2bc87d183be4f341c58c6f0b770e9461b41df8a86077c2dd8c870fa236bc995838518351f462dd81df0a8617162b98de28b77077c2dd85c5275e307a2e2c35b264a16ec0ef93b08b7720bc0ef85bb17361f4458a85730b8916ee2a1882f1562499c0ef8cf30ae616ea417c1df105e21043e8857517ea0e1462d4841905e0d6c42a482f951a0efc2ee81df0f5a3b044758b850fa221044178b429083077c475884118ea0e14601484183be2a343d68ec111d617741df8b850fa216b42a1878109c6164c420821f121221143db88e311ca225458b9033191a196c3348c89254a2b4a422c6d910c22114646484183be2a341df88eb170a1eb476087d10b2616b45e08c2111861b6410d8909157a0534952870f21e51f464ea8c0c89ef177426f87d11126210485e84f706d9230e6018c21177a164c58588c311c62af444a92a51d4630725c2cc91070a3092475c7ad1d822a341df85ad03be0d6c9f4890924760dcc10b813d03420f7418d87f9169e23ac2b98d992592319a475cb8d170a23ac6f44b4fa71e36e2546c1df151a2e3a0c4c029031123ae36c85c0905f2e1c5cf88eb169d) (ReplayFast.packedGroup 6 0x1de24fac1df0aae2fb229ac5351d1614ba4c4cbe10aea2f6a4b6cc150b26302245ec96d073e22f24b6c8bd10662f5a45ec833117a26243ae896c931320cc3d680210ee22a340ef92df131223cc09d88bd09ce140c8f7878f280526260108771151a4b7c41989f5131222f45468021150a077c56881df0ba2175c0e984c90b6d255e3ad85028ef3255c3bc4ad3803e412a568c1e503423c0a546c83323de22f449e81df0f5a37fc36988bd131200843b8877f151a23cc6c181a108f6175a546c1df00421eb46ff88bd0da61dc44c48a8b8efe1de40c385b7098a175c0d08a859df614124fac9e1072e33aa4f0cc170aea2fda4d1c0cb01920f423bfc1df0f5a3c0c0e981e50efd262641988bd240e47ba4b6d26523dd1de63bc81a10ba124f63ae926492370f1c1e287ad03be1dc43d993b711d6007c9d1891b034214143ad926502f5246e2eb847b1dfa05ea475c5430b9e175c2d28eb8917b077c01088330aae47ba441c3e70871218626484d121191a6e2ee869a908b12bc5b14841854e2ddc1514833a65600823dbc66b0cce2c0a3bdd2770db240cc5d087bc8ef3142c23d85ce87ff313c1c38be880430ffc0108b930ae62f5234fc5930f6d0ffe0ef877900420ffc3aa835b0d3e1dec96f857316420e1c419477b86b607b41df871910822cf41ce8b808d3f1de41ff835b00420efc34f43ff8ef200841ff877b108a23ac2b98882908b0efc0ef88410ae607b4422877710c20e4c9e94845964e3062420c1ed10821ddc43088451d962b3a422c71903da0e1c6124841a6d230023bdc3ff0042210434fc69f0ae622f41c38c150ef6306234fc8eb12361a7c6368bbb108a31c234fc77d070e2ff460086670d3e488a48dcbf91b5236b4422c21f0cce1ddc4224841877e1de21ffc5dd03be1de40f680210ee6210496f8ecb127a0efc48d857317322dd455283ff0cd64d4248dc57303da3b2c1c98ad11236321249ec1df03da3b2c49e8b4b07222a8a49ec1df03da3b2c1df839318e22b3c48dc77710c121063bc802110820e4c1df8573117b32043bd8c8490832fcc420839318da199c1df8c710eee23dc34fc7df0d3e2112420cda9183a3192419c57f18b11de6419877906b622f4010483380421de41ad931a8ef31de401088331081242649e8c12906720cc45ec573162d220e9cc8b40908300843bc931b106720cc42085730ee61c642bf838d151921063b992df108215d41c58c56905b249c33f882d078a396a416c9270dee20b2419cb950ee615cc96f857f19cd20b62d28745078a4dea3bcc779004220b441983990ae64c32419c399262120b60108779105a15cc58a482da6322f4a3bcc0210f5a1dcc9fe85bb0ef215cc1d2882c905f2f0491d482d9a0633f467f877b8db2199c5c447798b761de42b9932e8ef3077c2dd93b70ae620b43bc838d19011de62b983c7071a25d441787750ef21dec63e85a1078a150c611482f8cce2e3a416c57319fe307461c47df8db2421447b469f859e1a7a3dbc4e324a11dfe3bf81ac8ac70ffc68e44e18b42249a010c4e10041158606c8dbd17fe31bc6e08dab1b8a17743c186d90ac6159c2b088fe8ac71b645a188ab11ca1a6c2b193d88eff1ecc23f85d28b8317049ab85731515170660b857317fd145600981471c2113861b184e1076a2422270c35b09c213de2b98be1072e336a270c35b09bf50241cb8cd6804300840c4837981b234ba16cc2d90ae6382464182d71c090b662b98d0085af1e0c2e04189a3e2077a0bdc9a312c503662b98d488043008406c88bb03be1eb46ff86d305ae07b4765817b105e1f445888bf882f70b5c0ef87ad1bfe1b4c0f68ecb0eda0f741b9923b1cea1ce40948217251e49843d085850eea05ec2b982d91af6062447287ba8313225c8198af50cbe34a20bdcd2318b606246e6817b18fd06260c487df21790b662ba8d7685af0b5c1bc82d90ae633b41c58c6285b315cc27185930aea300c62b42d7831215cc6b94189a59a36b206cc021276e077c0c482d703da0b6426586c90ba6074c2db80d901be12b425a84b10906121c0ef84cb0d921d0c1a281ed0ba6074c96f874d0ea2028c04e921b08321a440168a8485b30b6416b84f709be13843bf85930ae6370463786d9029a0d5226fce050db236ac6e884df03be07b4641814d06aa16142ad85d086ab1e045d787b685af0b5c16cc9891b790b5e9db81df0f5a13dc28a86c91da60d543d686c91da6132c04e82d905ae1dfe2b98d9e85af0b643c08573011a2e0c4f082d717fd0b660468b9713ea374460b878105af087c16b81870346174c2db84b524361d0c32c831b206620cc16c42d7843e0ee415582d7224620b432c91cf23d5145627b85150ae634045cb8dd11c0a0c743c086d90efe305c10f8b868eff37443c08b971a02170636c831d0f723bd42e045159b3e2e0c67a8dc10f0236ac2c98ad3042e087c91d8bfe89ef4e346e243558d92132c243891b095a16520c4c18903be25b4484818706aa13dc6a285731b3631ac3c0859309c62fea27bce030ae636fa1aac7ad1d8217744cd84f70ae62dec6ce8c6d0f02164c271814d0a2a220c44288c711d20d543bf8bfd0f1a22f25bdc573188634844cec7830b26138c0a68baf27b113de0f687ad1d822dec6a381ed188e34cc5b58783133a2f8410f84f696f7365c5bd8da918ca)) (q (ReplayFast.packedGroup 6 0x4a3c2eb855b0b46167c9b942e18d8e1dbc09e87b30ec21d8c28493e706ea1834205823d01563bcc56440f982da03e4363876f05c2069c3a787b285c31b1c3b787b31446157c0b88ae482ef1b1c3b787b30ec648ea0b6c6c70ede24b45a1876f0d8e05b43d987ab0ebe05dc309865901f228b49a4876105c20f6c0d38ba7127e14141b5853b158e11dc56242e196861dbc36387b30ebe185c0298ed51d5222cc055417796861dbc36387b301f20b840f688b302ed0b865a1876f0d8e05b43d9876101f222cc0bb83db034e1424306840b13a905de1708a4f010201443d5871914463aa41ee8241015600b41018b3108c22904813884b00be0c049568eed137606d456f8177091a4b6223bc8f7119e473c1cf83a7158105b6363816d26922d0c07c87190ede1ecc3d5875f145a185c309805308ee2a9c45980830a5e16e40f68ea907ba2d040558249066a1ccc8138adf02ee11845278b1f142e096c752830316622854409805d12fd14be23b80f90abe2b9490c836b127e069c1ee9295204d05b60288b4301f21b1c3b787b30f5605b40f68ea907ba09045a0802d04064a3c910902682db2d0c3b786c70f66014407c852f116602ac75481a70abe24fc0b68ae48a5f2d0c3b786c70f66014407c80a5048200a40168b310abe2b9429e93fb07b6078c4a1852f0f3619dc418452fa50e1d5c3b08b150a5e38fc263874292db0cfc4b6452fa5223a442974b8187ea115a5bdc13d16c714245b0c76906e52d0e74d83ca90ab032442a4b4189963bca59ed2870f652c9e18c871696431d8c7694b1795ca3b4a58ac0db01be10dc9744b118d8e1dbc3b187b295e315e457d4549988631242a48c5295a7144c69a49d58e8e27543a04a8ba3be27e45454ac981fa1d1a55ac3e713f12ace2a78e1c956304843b54a8d819603241e74a8b82660dca542d1930c2527f6099802e93f30d741af802e9237102448d49f58eee3c5c47b40d581ae035246ec05311b927ae06580cd0e2d27862d185d293ab12a426a49d3894e13524cec31704b515362a6854f1a49246e09e891a8ac315846f3496d92120bc24a1d3c51a5d246e453837506ba00ba484c311059513de36384f691d73b6c30948d381ba3b22419c9fd13f2161c4f5477f814a121a2a5c54b27ed1dee3cb876a8ef33f34145828704ea3eaa2cacdf315660e2c55a41198232046c3b54561838e06aa2a0cbcb07222b1a29fc117035913de3b78ee481ab03541e744df89be13d65788bd889bf2b249a541eb877639b20f2cbbd2475062669885411a7905ee0ef80210a7605ec0f685d1031207942d081eb07fe077c29d81ed0ba216840e985850bae1de448384cb0776150c3cd89cb138613d44d541eb83be14ec0f685d10bae1de426f835b0f32074c2c281df098a1334265890703da0f7491d8e6b042e0eec3868713100620344e589c30ca21dea0f2c1e503bd06260ef80210a7605ec0f685d103d616842eb84cb0ef213dc0c4856089ef008429d817b03d61de4558837883d7077c29d81e583da17440e985d7098a0efc2db41a3a066224c8e78f0682f7008429d81df02f61b2426592df0bae173c3aa81e503d63c0c0d182d7890e1654226922083d7077c96f875503ca07ac26586c9078a16945b1877f0346121a0bdc17b05ae4cac94242d785ae05ec27b80208a2b15cc6a344f593a613d44718895122d13de2a68361873e2f7216bc2d702f600842a68b6107162d2a16bc17b00420d8416b84df8a9a34aa16bc54d06b60b5a1b0c36125090d8e011851486c30d6c99281df0a760d6c9db83c705b2168473883c52112150a16cc2d90ae6151c69042d99a4614fc699417b85b247bc0ef87ad1bfe05ec010853b09be47c41b081df0f5a37fc8f884f686c31da41b083631d8a140c202847b2452173c0e985b689ef1db454544df85b213dc26f45c18ae62f820bdc2d9004214ec0ef817b12da250c4a285c112362fd43b485028b8325144a1853b10662ecc8c28e71078a12a475c417b85b200844b6853b02f617023bfd3a315a60ee20bdc91b0ed20d4c282850302f604a41fd8bf5141e30ec4b242d9804223ac3bf818916e623ac010877f03122424475835b00424cac3bf818905b234ba45ec7950c9d1dfe29d88d303be22f4262835b0ee61dfc2e881870b6d0b5e66b8d2d18860b5c69848eb86b64edc010853b03be0f1c4ce85a1078a4224475499da65600844b687df8fbe15cc697496d804214ec903490993aa3272469c1df06b62b441b948bd83be175c0ef81e507a2037c2db85ce90672e0c2a08b8a8fbf36ac2a08dd080431eb40108771106622f43d9899d0fbe1b4c1cf83bf03be07b43b887ad151a15449a0932d07ba3b2c73a928f0b0a1eec47288d31e1a2ada3efc1df004222f43b887790aa22674419839f25be077c0f6933126820efc3ce88cf239e220448483dd06364cb43ef896d24d924269a08bc5121230ac34f8c06933b22f43d681df00421dc43d989e1133a1b4c0f68a8503be07b42ab8ecb070a0e6c56c499d83be1de42ab83bf133a0e1464e499d8aae15443b892df262635c469d8c53133a35b24f0c7ad00421dc445e87b3106627d436989e1151b077c0f687ad150b175c73a83dc93c322f40ef8021106627d42ab89e093eb27d43bcc7ad03be1dc43d981ed0bae174423d847f03a6140c0d684e7077e) (q (ReplayFast.packedGroup 6 0xbec0ff8037059e09ec19090e7044533fe25a89bc950317a45404cfd8996120a67dc31504b133b624f92b4993303940364c8d86260b2a645c4a50875321e34487a683271c4c0c98714940328044a2821f12c911ae070802504b1058e64381630a0211ac0b849bd86321c4a0b8c16102de05c47b74811804e105a235c1d502c6321c28085d708d614042eb85d1094e1dc4676446b8f5a1ea48f28ea5204e0f720f0c2110585058e0b4816283a33f742b68fd882c705bc64388f303aa058c2e98c911e82321c0a58c8a833f12b44de4163990e23cc0b181751931058e4799241190e058c0b78f4e82c70f54073819f0b72321c4798c8d036a0784408856502de11ac2e381d102c511ae7ab91e5093a3d441f2856d08d611120b1cf5502c63d020e8c8f30b8e074428284eb02a533de31b825a991b318c6464cf385a20bec1904cef84222dba676c3dd0f6611ec73a810b09ad33ae06480dd09ad339e00a8c8899bb00ac00a86c30d82105a64cc16f19163c947a14c9183a2055a647c1691915323682a815f1e85322e0ea9057217d20ee17f883b16b532260158416990300b40158c80990f07548e08c8582060f72640c36507d531fe04082fb059e4a2263ec85f0fe531ee367861098f31b146ff4c758202070c0fb430f84160c3c12c49d393a6012c065929e98e7040c184835098e3379c0e181aa98df01240a34c6d8c3e279c41088a50cdd2f563108bd50849002672384250012003446d46858d8e1a124aec6c112b930662f08c1898d72a741504c658d960bc208ac11502a9318e0e781568f9b13943e64c5b891e12fa62cc23718af4d9491d4c3f846e1b1c8ee861298770d6c3b54c398bd610c43294c2b8ed21d742994c258f561b0c6ff46bb838a04040f9446591c6239c45487dd0d7611943934c238eba48ea60fc8e31e0d30768e585028de74afc37986b4913f227c4734c1ba39e440a342c3450d0a1d0260cc67b0c252e868818ba11d45305e9528c1596460a8a604c0f709264a22603d221278d0b0602c82e0857b0b0415e81de8feb03dc3fa4c0380b63a1a600cc470ae231224e9c28f040609624c2c463244925d624885111cbd1b96082806303a61b924b8c49707ca108a0a7c1bf029d258e08285c713a525762f186b692b31bc435b494b92b225c44a5895912e226cc1c9896312ba24624b8c39f070a26cc4c289190b0e25d24acc97112b12ffe365923492e30e144b848339066246249dc3591275238624f81fd11c1278e99181de92bb161c4ae4833936620cc2c7858913c52ff62c289f497f740bc0364bf78d960cfc3a04bf58d1e1b046ff4bf38d8a3a7a311c7b10c452d6e17f8f268aab1e3c2aa4a818d7e2d6a27bc67f09ed29e65408a7897b31b3476a4bd7822a3aaa5eac2811c55238631488e113c92f2e19e832d01c11f4e02b924702851e963c587d28aab15543d24bc9846248ea5e2c10b07b92f0e49386f70cee1c343a04bbd80ae10525d7c35f06e52aa60848aa8974f07bc5464b9f8d8e1a1430946fd8dfa3af25ccc23116692e3e1869100951b0f0c1e080e093a3326439f48eb85ee0bd419682ca8fef032c066871281ab036c06e871280eb1b1c03a868501aa08dc5424603810a022c2444177a4160aa206ac07501aa05dc9de44f786661bec3a244778eb61d7409341778d0a1b1c3b783451dbe1d443d987470c2211f4205847706c61fda06ac6c700ea1a143b780d5046623aa06ac07501aa251c9de40d58ede1b1c03a868513a205dc27b92c311a62a2c0ef80d5225600bc09a8a8d0c0505de1a2817695171794204861093a31b1c03a876f1b0224b41e5894783da3b2a47fc5730afe2742469c6c708224f2239ec5df11fd180e05593d1036207040fb44df8c8e1daa197c1ed036105de4ea8747019207a407f8ac681f307a41ee407581f2251c03a84df047a05dc59a823d0d8e0bdc197840b09ee0bd43b78b8f11a61cf20bbc0f90d8e01d426f823d05ee3ec45428b3524760ddc399860306ba04f40bb8ecf1515246e208891a972f13ac3ed4b95839606b25c9c45d204d2e3e2438e75165e11da5c5c1c10fb52cc60d881ad022e41e2197c6c70ede24b41974a9389da0fe2197c6c705ea0bdc30b832f0bce178c1654a8b85ea0bdc19782ca89bf251c26f4075928e03e403a84de942f08fc54540758d8e1dbc49687b30ec64f9c03a8a1710d528b60d881ad02662cc250bca1714590c8e549832310d52e1e20484e90a112d6e37786b696871e5496a4b31810e00ba58fd31d058505de363861700ae05da539c7db03590b8604582e082ef1b1c0bb8a7291e323c48bc904705a64512478c8f1059e0b5482048f1a0720b4489f473d8d8e1cf44788eed0bca101c30848f188b21794478473d8d8e1dbc39e87b31dee1154203848a962b194445e8b2c959322f49dc4ac78f662d6c0d649bb81be26ea183c30705852b061c98c32942f2a34185834a937703341a5494781f21b1c3b787b313761dbc36387b3142e07a403b886b128e28b65498323a5560c8c1688a4e942f1dbc23b87b293770cfc92e497f840a0b2249fc38f10270e6c5e4474fa0d205ac0ae8f6e8393072429ec11d02a114be0e587da88ef06b44f881b085c30fa4017417787d2185a0b6cb2706321f3a07cc6c70ede02145a1816d05c203e40f687b302ee4a1c028823d1682) (ReplayFast.packedGroup 6 0xabc03d46758eba1d9c3264569932603440678a01055e0f222b3c0330cea326445287e889eb021404491c488cb36e44b241d188ca0742235c0d3019e155c2a985ae88cb033c06884650cb2269c1e844658cb21194048803c88cb033c06886590112021c1df9365247107460e8828b125d0d2e3669182848f18847ef41d183a219642b382470bc2034c06880cf003603141a58d0308d636da1a5c465069617846d680d301a2033c0448025010e0efc6db92390f461d741a2933e88cb17846d680d301a2033c00d80c508ca01ec8378d0308d6406432887910e2511962f080d301a2033c00d80c506961804681846b20321e348be434b81a203141a7834b279608dc048917c848f119450080d1048e264c06783d1048e196466442478cb207442b3846509ea091c044808700f628142b444f581a203140098089004a021c1a6834b0d8e00f44c983b904821d9c309446583a2159c1238089010e196423284f5007a0efc2b4c82b077113d623281d10c02159c1238dad01a6034427a92990f16230438b85691b6911960e886cf010a02244434247810a022423286cf048e221e11982f488cb0314009929f053211944c98a0088cb0344062865908ca0d3c36386130eb21e848be4465863636b40448087140a0d1403d83b90ece4d943098a0f1426282450886cd0dc2440c23289d88acf07446d680d301a2033c04480870cb2221c6848a0d048e34c41df9239164e0d4c3ae86850f4228444c38a0f1426282488187870bbe368447188c70ace27da698c6591a12264c06880cf07a233264d3917c941b07444438d09141a264c6df8d31199128360428089141934c600980250cb2090469889a7128936fe44380d1004a098432c82a69a130344067808507922804684803c9993221c06880cf0112021c32c9239105715a43ae882a910f07446d6876f01a603440678089004a021c32c85e1199236dc12c8887140236fc91c875d25fe4cfa6dfca01077e269c4d24db781a2033c0448087203222c43c892389993034406783d507a219641e48993134e3322698c085011226564ca8d311e660b3c79c4d3185a20b4c7cc4cc9a2ee261a5c6c99322ed15a606881d11b5a034c38b802504c237043108568941b1b3c1794887810a022483941d1910e0742502c3bf066e01ea500c0d1019e01ec1e448b18eba4a4a443c0c519911bb680085f72011091e0628e8283a3091c0e8865911821bb42b4862110571e84504456981a2034c0678089010e221c38b85691055221e068802504c2022c7d780870112033c2d98fb90c3a28142b486bc8ddb03440128261011602243da888714023ea47d785b31f72125c1f2861d06061bb469888b09403188498b8a0893d33fa47b148878cb2221c31089a71411221e068802504c2221c4658f60910f034401282610f6a221c3e28fb4910f021c7bc81bb01163ebc1f284970a2615b42ce888725d6108a460c0d1004a0984067802311821e2c3c98a0902a627a4310861d1ec23ee428987bf1f6923063ae8a009057034c068808b011247b22d9cfa90d323ee2123c0d1019e022404388c11b6e230406880cf0112021c32c82470c9a15a63b39238848f19644608569105616cc506814b03a2034c06880cf0116004c04480251cc626f43628a010ed214e41e9824704b1280606880cf011236fa415c0d301a220aa2b4c5b3141a052c0e8865914021d9429c87a10116021c4fb89e90a263f942b48f80940316cc506814b1182074406880cf0026009432c86531b8a1da429c8b8d07a60964837824793264a94500824713d2144c7d14dc58112230406880cf1b7f021c91c4a0d941a16ce46086590b662722506c8cb0c36074404580871eb63dc47b5856d093a0f94506844510e234c69758424941b022c7b580851e5e009c009846108d2105c7b345b381a6033c2d985550b6d264e04480871dd1230632c89a7139111ce4608473030925064a08a0d0562264a4cacf371f2e0b547dd46a38f2217a469841d18d4636340438f7d0cb207446e28dbf132a27da6dfc08701120ee41ad8965930e0e144b2499581a2033c4ca83cf02fa241c48641d1810e3df404587911b7e27dc3e281d09b7f02247df808b1fb23f7c32686990bd2283a351cdbf0d4627226e2c0d3019e16cc0438f7d011607444fb46a38cb2269c3d080d301a20094351871704c237067ef861f1f5936fe5048db98cb203440678089010e1e844d38db78eba48e26dacdad01123efc0458fd91fbe1a6450792e71409103e366840e9b6300b4015836499f31b343084cf18d9637fa53fc40b22c22f62529ccf10afa294a48bd345122d29369be8a7e94972934661857d149529362bb85711499295652a857d0aee33e26d6c089011601aa6d5c0fd015136a62bc8abc9b4f15f46db469b887e1a6a6d2c39318a1367e22786b49b3b41bc03d4d9b8cae1a426cccbbb07222ae26cbc39d159d36460f685d09b132d6442c447d88fa38d20cdc19b012d360e2d48e969af7054401482608df71bec3a0483b81ee20ea45ec695117935ce6a38656841b0c5493f8259041a48ea6a3c31513190fd61fa8eec9a631c043264d2d802e3852694c6cf047a1952684c2330d9e0bda681c2330d9e184a5e1c40b0a0519de37b86770d8e2f0c39f4b8f896a2e3a190c7910e02193a13dc05b00ba01847b4422381de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x70c28745118a1a144428990112026172490a450f82020c6449944238a1a037425a90130a263fec0a9801524190a261f08491003610a426185f7200e03dc390850f0c42400c18b828908462284257900d12063b1c4c248a18202018c54d80e11ff6071c9c242898bee01141f0886310b626148068c310fd221a4451859b1e5a10a426184af200e1c84144866e8b3703c403642898c3a405c3109003062e019c61887e900360a2479681012209143e450842489872c9480483e109221fe480086ed008a2f544f9900288532c9480483e1202e000c38d90070ff2130c80040c38202018c061900907c225d42cd90070096400421490170e36130e14088fe88531bb4800900907c2107c29d8659003612441868b8f2026143c211886310b62614912900d08c212bc4bc8a9b0c2a14c469b40c380360404031804d0b360f9480680c3098612bc214862120060c5c88244298202018c24884290a1e39a480940c3809a124480b861d018610a428685110a1e3fec648901281871c6c30e810110d2228c73b80c28b37166c80b80030c3a3dfc38d900710d2228c06182750502400c2dec3712001166e08084910986109421186210a1a144428790031ff6404c18b81c3096a24ca261c01b0202018c248886925d64a8443d859b0b7a401c4db84c28b7b018c787459ba5d621ec43492a110ce2224080849101be12d4809850f0b7a130c80381670ff24a7c7fd900104c60a4c801862103fa093c05e83db24061ed42cd44c381ee1c8426149758006405c39080f712ea12d42579013201a143c48191fb12e125d600190170e42006c080806301ee12444ba886925d64a8443d84c3136f16f480981c701c20be41898317200a400c100862104e2093a4bac3e1020212444ba8e5f084a3fec2868621038624cc18b900293432c9480483e1000640544c3922a933f2c948044987930e267c7964991859e099419248ff8c3a1bb47bf88a19df219ba432c3e510ca21c49758f7e87eb12b41fa486d87c623fc8044853810243c2428c27104ca09bc80a90011e5a1b94595900e8dcf18a424f92eb075a109400689e48dcb000c80a86730fae3cb2339c0f7060a09bc67640018166187c1388a0b1042214c00086970b231a6491e900c80031c7430f827100360bf471d86e7092a12843da900f2026074c33980010402401418886e51e5a01b43f3883d0b220f42339c71d0c3e09c417e824f1042229433983ad10720e9419440078e3a187c13882fd0fea020403f8007200a3ff4428824f076e0c441668821058e214c34b86e88feb0bf402f88db0ffa237c0fd820111160b3480286e91e3a2dbc34b83b327451bae0b28ffa850f395c72a87b280070a1c30e871f01ee1244001842525d61baa001c71f01ee124400186eb90f62642001c3e120120034001871f05fe03dc3758325059a1874248831f075a2284036824f0cde3cb480185f5009a1fd480082cf200a2e4434b882710da21dc4c847f5851e291a375c61d05fe1c7c07b8491107220d441f92eb10da21f47bf8429104e1bac3fa84c307be0f942c7869708c240349eb9012933f0bfc07b826319da400c38f84910522400401b806d0fd221f44c8c7f50af6130a4c3c263052e0a7480188e12001117e3fc826720010ade10082b7201609b44f242b784020c148fe900104ca0b3c127861b1dfe403434c82b7140620dc3ec900f23d200ac22f91071ffd1f6638f87d892cb006c38d871d201e401c185880292c318a41f0849f085521be43785388c6718cc8e8409b813606c24afc0e10dfa3a5c2538742928715344a1495580aa050a4a9c9531c6e0594742495382de0584718494d8a4214643b547d981ee1f62490c92104bd25064a08f8d02ca429a4a0c1731fd924be49782d3059e4082497d01d05a242c2495c0ef01e2432a490d1ff0551244e296876a9217192487f490582de059484f452581e2149448145c38922170c26148798b4a3a5a223c46312061a6443c8565088d240e2318c5a91ff013494f48ef91de44e41458f9491df09fc1408fb6910f072c1dc44658ece1abc91c418b8246062a0eed057191e3d120e8c4e72211066609e8e10832f0e644a9401b9362221c00d89931315006e44381dd00360eac4828dad0bea240c0e88601032e19b476e8085010e06a447789130332248200dc57711fe077400d8085004e008c009802508ca254c09e88fa91831b344604905920607444db86671389065e04280870352242c4a081969207077447f882a91330ac404580850112021c049903f205a11040be89909057006c04280270026009444c882b145a240c2ba8571120920ae4af882b0ae241dc4b0490591fa41dc48248998afa15dc44c907713dd24864958dad124123fe0e883670ad12306205860283bb0774443c56903a120ae4af857512a915a61cf894c83bb077406780c503ee07c4708813d105641dc2b4482b83ba074441583a503a2267c33389a09057033c06281dd03e2384409e8773132615a406880cf0d9a48d41e7456991fe276c2ba89cc83bb264c0e8807b055e41bc30081dd124219b44ff41dda32207460e881dd13ed11960a18a2d028d07760e881dd0ae227ea0e8c1d1004e008c00980251b1a273a0eec1d101a6009c32c81dd0aaa10d20eec98701a2033c4fb81dd134a2e341e441d183a215a423242af9326) (ReplayFast.packedGroup 6 0xa047ff800b03861bac796428182c20a021d6c0dd019213621bfc0f301de0a667ff800b1e59020617f8080850705947964281839e3fea040c71d06510006034801b01c2412c18a830b200a400c803808104020a0c0778001131d09f60788c0284a34a7c796424b8966056a105c01b0416401405a82f9021639ac40184a90946402c80b900d0c3a092c796830f06e2098c450900084970a4c187420b85f60c0c8039017021612a47354183820e2a6a0a7c491006e166c3f4887d01e2053c80b871b15c1053e01b859b0fc22d6425784b5201a404c75089710a263fec30d80dd061235ea061c56d00e3060c2c1844480c705bc7ff400385260a5c80380032029012e00581611ffd002e0258071202a0404801922b04c60a040619011164a002c805824b241a2ddc80280190062400437682011d22256c30d852314163fec40d8815044a0b3c803837b04f9002e06190110416404c5929009050248ac131900300e2405400d810100c618841f0849d084a21a497592a110f6282c802831300163fec0e18a9b155212bc807900d0986401c07b87211205002e801922b04c601c480a862101864044592900907c2082c809849d084a21a49508867100a0dec128800b029d030e03890150502030c807801b00c60a2618c81c51551030e1408071202a006c08080630186402c259910506320a065929017051201c480a90032456098c15c82808513402403890152006187c915826302021c6438d871d201e401c14c90010dda279c4108c31114a0a24808820b0b9a404c5a384a120160f8428d42898f3619c2140d0010dda31b2038c28100e2402a140c10106fe400c14b887700324a7a038c50f202e012c801922b053e401c03884a90846403a025c10100964a7c0258315038a04040318263051e0a5c800901500360eb4070900b050212a48078289133d0a06214921d201d012e18a81c500c6004c025804d20024024140826305260a5c8039015075a402c1f08289201e2aa480b871d11fd0a0600b831504b60a0480a863d0c6e402c287901685030c5400b825b009a012c80086590dda0a049ea8afc875b018c08081c500360c5407084a5201e12cc80b871b0956403432c83ad0e8a2c9424290871a350eb60318101038a006c18a80e10966129432c83db0526483c39f8c7286ff0eb4038427d964a1fe48db901527aa1bb4625424d886e0f9c804424b89660404031890080e3040403181c50496402c2879017063201c2125c0630202240480291fd200248ac14f9007060207f4131824b038a09f4126881b14063f0434b837f0b22405a1d6c3ad20060a5c31e8f2a875b12ac25284b1091a018c08081c506fe405c1d68511200d0eb6182810123fa40040fe824b00be40340419013201e09b407b871f164a4024843827d049a206c41083ad0aca21f49798eb70b1648421bfc319246e12cc01380e08507006c310861f2016333480b427d8202400c1bd8e431ff5093e2db901283ff482c79641b78102192480580610c6e405407180cd0192032c06281ff1e5a041408087d7201e3ffc80384910e420bec167827d11be0c940dc883f202621f40db85c3202107fe0ff82170c92402c31b90150c36038c0668037050601b465187e10fc61f9c80687e5049e205441e900705f60b3c7e08225064a1a5c376872107d2403c2378458849f042c807824f092212548058649202d093e0838fff0216403c07180c9006e186c0408e571caa093c805837f0a1a19bc18190170c82191c451893382be3fea451c153023e2ac2337c05b02be24cc448424f820e3ffc085900f01c6033401b805b0102192480b830302be22442cd8ffb037225d430d82170fc21f9c95188a3049e400c324863d202e4054141871b0cde38f4376424f83fe0c04134824e92eb14a4809496383a60602464c697059521de31e8f2b086d1f5e031810301c1116e17e8301200e116c802451b884a3dfc30d8621202e400c1498f291339082e59290090b92082c8058e570202146c8078063241a01dc5bb801304c6400414490150a1e39a480b451b92c64814760911e84173c8428d91b1254a15720dbc1b3036e06d47fd8ffd0a3e3c8a0eac0f503aa01842478083236e401c10587d725e606dc0da8ffb1ffa06c497c47d7891e0f9497584250c3625c428680f500c2020c10587d7202606e42df851311221fec7fd8877111223244ba8f250e321c7c06580cd1ffa405c38a856d0f6a16623ebd2eb12e214343eb81b7126706d449947d7930a1f5c800498584160184041848f01ea224441a83e525d6109430d83d704f220ec19490170e3238ca105c2f905f60bf417f90052006405c105829719ed108e17e849100c203dc06684b5095e404c806808308463ffc0dc85bf112221dc4bac491097a4704843442381061244030842325d64bcc0df81bd1ff62b547fe442387ca108c4b0c4250c424052499cffb1e4a3ff2450c0371945143e288850f200d144614f922a8a1f04048e0900907c2143c8f3929f130e403a287c10123824024287804b20021444801829700ed144613289610c5221a495089e68a1f040428685111ff6143c8e083e1201114462898511202646dc25390071342403a287c1010386054c00a91e7253e403c4c3829f200d108e1f2849712e2109421190170c52400c14b922a8847143421185111ff6)) (q (ReplayFast.packedGroup 6 0x18c802848d00be04747fe807f001e043c0778071a02e12d42579013201a06f42b683e50ff61ffc740887500e103be100848d023a3ff4007801513ca18a44108853186206f40c0901307ca12b480640b98102018c802848d019a000c801811d1ffa003c01184a51052129c8059017202618a40de88528103000c08e8281053202e480780811e5a03bc07690071ffe0f6c36f851b202102067fe8299201e128c80684a7202615b4252901700163ffc0d480f3200e02042c886508103002c7ff90030532403c252900b0c520764541407990a2401c139845f1e59018e2468003200604747fe800f00c606f40da90131ffe12d4258800b202e402c79686290889018e24680cd0006400c02f811d1ffa01fc00780151cae39543fd87fd25e61ffc74092a111164bac43a8081202e05e425584a32016403c3148181001a0f844f2900904c6214480381b70d2e209c37490150e3201e41a880631e5906de0158029058a475c22e4181819a22dc0ff4179823a3ff403f800f091a000c801805f0ff63a043ff88750102405c97992eb019a043c00a8029201a053c16583ab030a404c25884a72016403c3148ea103fd053e8069017091a01fc007805f0ffe21d497992eb0d2e3b3c092856d202612c4805862907ca1092092c48d00560054225844907c6118420b9008810312340878029096612d4257900b202640342b6818507ca0202060c28104e209dc80387d71e5902f672b8e55017a404c24e8499201640341258671122502f61408e571caa03048058491201e02f424b900c817b02f426784d127ae25e4378876b0a5616d2060c529049502f638887150d5a1efc3b540b9803a008c14080e305320384254900e80c3047c08e802b0942125424f9013201e402c2938b528007048408f80291cae39541308003201600de321864b0ed5000e72a8e570242047c01482610176405c30d8259023a3ff4007800300c23cb401b849f021e00a414c80ef201e401c25184a7052a4034809901507ca15b4212886510c640147378565030a020622583ab119100de72a8e57017601847968263006d018680b849f00c2107c131807f0016144414b8fff200e40540da83d701e61ff441e80808007395472b8121023e00a413080bb202e096400e80230502038405c8f2d0006041480740b98046007414080e101c6048408f802904c20964131811d1ffa003c01bce551cae02ec80b849f0c3601fc14081571cce06f4809851f0c8d003e0148e571caa0be40078037202e098405c8ffb023e048405d40b980960a0a01bc037001e02d417c80290daa0bfc80380b9201a402c130825906e2186c13185112002228479640b985fe401c18190050daa00dc80580b9001e0be401180290502098412c837104c6144414a90011e5a405435189ed04160f445568477201e0d0c0a78e8c806f003c05e8037202d02f60148e88806f008c17c801d050200dc80684ab01c2003c014830305fe4014803826104b218f419c83430b860b0a01bc43f0172003c17c802b002a007401180290502395c72a826104b23a242f48bab0c7a192c13190171d9e1af436186c5202a0bfc16190071c322594401837105261dac80790011e5a472c01b85250836402205cc00f0172405c181900505fe401c5c882df050d02e600782f90052098405c84b3201612bc80683e5096a404c00780c1021e00ac00a801d0046395c72a861b084a218c73780bd075638640c280bb024a3ff205ec0b90e160be414083d28173003c17c801d004600a414080e101720b2c80282fb200e02f40db85bc817b1c441a3825a8173008c17c801d001e00ac00a80291cae395470c80b904c202ee32084de817300ac1d5800f05f2043c0148281024204942778ffb1dda3ff480682610c36192480584730302404a007c2f90056005400e802300520a04801830505fa0c0480b9007200a116c807800f1e1e03843eb8fff1e5a02e470c83b701760b14945817920023f8c3898711006e09a480987c10b7e02f40908932817b186c06080b51cae39543b586072016328c4ef900d08c225e205dd0030602401405c83b70056008c00e80151c32003c18290170052395c72a86af0176404c4b184ef25ae14ac09340bba0060c048028305202e1ac4806869701720edc7fe83ab05fa401c011800f003a3c3c7ff845b201e030405e810f005616fc2b68185101e21d4446844b0b2e0f94286895b201502e680182fd200e0a0401182f9001e00740708301200a00a45b7833d0791003e80182f9050211bc1e98305202e12bc80684b320160f9425a9013003a116c8078301200a0bf480380c1017602e4087802b002a008c1d58e19076e3ff42b681851016203c975887508963adc34b9009251640040fe800f006e3cb403c896088df0c1480b84af201a12cc80583e5096a404c00e845b201e0c0480282fd200e030405e80bb01720be408780290f6a1c1c16282cb05b60eac1db90011ffa07f42b681851016203c007888d006e166479685bf08dd116e1829017050212a422d46ed8f821abc3b54671895e19be3568eec8c8f05cc80845c393463b844d393bc8b23042c683451b801605cc7964511853e0a4c328450f8a1a055a031c3db00c5130e43e84bc853303c407a829888df002c7ff4205840a0b6c162444584e62332214c1611ff5108e10882ca8503) (q (ReplayFast.packedGroup 6 0x99c7d242cb8e9a1d5c8eb42b7805a0b0c164831324250056014801504890ad625d872285570fdc22e42998f563c02143c6cb067e1d1a141c6f51cb90a0630a82718ece0dd2134c40d0a11096e1f48eec84a315fc691424f8b02298205ec0bd209240ec1679042849b0934833816b1ed909360ae81651ea5082e2c38de083ff372c2c78de483b737a46e78e0683b30734a0341d5839a1f6a0dbc1b7215205947c741b782de05847b841b5a46616d20d4c76f0d1906162f485e30d15060e0e0818c83030c04429417182e225020bfc35f02663b9a0bcc6cf0c2d056e2ae8504829f074c2da4125847604fc1ba412183b60c7489291270d32448208eca4d0b02369a087c02f23962d3a079d395271503be368877e81c71b3c1198c1881871d3c0b381732519030618c9104817f15b437140bd817a45ec1699146817b0b5416891408173432483a92771ad9020601c859a80f3475c26b400b9bfe1a52000c00b1e5a000414081510dd501de31b913c8097040c03b400b8016012c7fd4071892237e2031c31504c101862f18616801f18d42d892370e221a2c1f986c10c2d00360848731095205fa005c00105020542004c1b92231001e184826080070f6c0ee400180063cb40058fff000210a2001c6eb0003000c0008319202d000600180010616401a000c00300020c5480140018006032c00a800104c609bc128400186fe002400180df023a3ff403f800f0056000480984a1000e3cb4006900b1c9a0dfc4298311200900361bf8629211e40043728819201d001e004805f023a3ff403f800f25e64bac3fe92a10502001c805862913ca0034287842a800f002408e8ffd00fe003c00180df056a300c30d8039049900060158001092a127c80780bd2015000602f837f0012000c08e8ffd00fe048408f800f00561ff4950837f01be032c1888007200a405410082b713ca3cb4000900a8013000c06f80cb023a3ff4090811f001e00ac00e8023016602fc0de81b520263ffc734800b1e1e0c5480b8f2d200e400c137800119da402a000c2811cae39540008529202a48b40ad4003823a3ff401580630012402c00181bd1c52404a001c023003a0a0403180e100c23ffc83f8079202e060c803871f092a01c40718003200604747fe807f01721fd2030c079202e018404040bd8a522d4a05cc0092016018c0158e4c810304747fe81b500c60024805802b1c9a000c801805f023a3ff403f800f00460074140806301c2038c3fe888b0012402c040900d00f2405c0388121023e00ac72b8e5510a6401477686970d661ba43b589650a5a405431c815a801301e480b807100460074140806301c2038c0019003023a3ff40078629093e0022040c079202e01c4011801d0502018c07080e30006400c08e8ffd001e126c040900b0c52002605c8fff036a002205cc0e3001633b4796408180c600ac21a80810f6a01e480b849b00460074140806301c2038c001900300be04747fe807f023e003c2868527202606f42b687fb11121672040c079202e126c011801d0502018c07080e30006400c02f811d1ffa01fc08f800f021e020480580b90a4e0f4c80983ab037a2d5c0c240b980f2405c24d8023003a0a0403180e101c6000c801811d1ffa003c08780b9049d020603c90170006400c31480bc80f30a0408e8121023e395c72a8081018201e4232876a80f3020403180c30e2a1c6472a8e570502047408f8121018201e480680710046007407080e31ffa003c08783d307a20eac1ea925b200e0ca441b8e6f030a404c29589628187395472b8281023a047c09080c100f2403430d8607017a402a03cc6ad0d6201e43b540c18102018c090811f0056395c72a8b270c36181c80580bd1dda403205ec07100460074140806301c2038c0019003023a3ff40078497001206d47ff800b119a3cb205cc05f00fe06f43fd8e8107a60eac0c2408180e2008c00e828100c6038407180032006017c08e8ffd00fe048408f800f021e00ac0148e571caa1ed43e087c50ed6404c0de866f201a126488c856d0ff61ffc41a8e81111221d40c2859d0756143404082cb200a214c30d871107921c641ea925b0652401a040c6970bd2112c12583e5201501c601180630006400c090811f0056395c72a80c1202a01c446c900a80e3008c14080630006400c038901710a2401c3eb80ee80e3008c001900300c6030480a801d05020384090811f1cae39543198071200a020438a87170e661cc43589007201e40341378f2d001607547ff4081823e0484319802b00521f04376876b058a1c442f983410d96181417b40718056047408f812100c6008c00e828101c2395c72a80032006030480a8633017a038c02f8ffd00fe003c08782ab00f21dac04087c5202606f43fd87ff1d0221d4038866f2019020638a873304da401a03cc7c1247101c60de83e50185018e001900300be04747fe807f001e043c24680810172018c805807900e1018e05c82630006400c0408063200a1234066805f023a3ff403f800f096212ac2599013201a405c0de856d0ffe21d4462886d01df09cc79640b98006400c0408063200a0804246805f023a3ff403f800f0172402c25884ab0966404c8069017037a15b434c87fd0ffe236c0a792a110ea187c58e87cb024a405476e868718260e1c70040b98172403c00190030102) (ReplayFast.packedGroup 6 0x20cc433891d028622344d38091003e272c4dc894708fa270c5d089b490cf26ac4338826906714344238559240e20ca450c60b1bfd051e008801d028e14344a5882713562474433c1ed10cd20ce4198846913f209c42387a7111a3c2c48a488d904e0f7414d801e91173dcc0b790aa91133c6c0d8487b87b605c243bcba113711dfe0b281611f210c16182877e90eb0f84200486d87c22382434c23d0d9e2a12433c58111f121463618ed2908f211c4e347fb8ff60dca41ac9ab0ae626ba06bc83506e9031e09e88351d6501a609e87fb1d65007e413928701ae031c008801f1da60f74174885106990196034806521f5219614c81de90c71b2476948538f02068a428cd7f0489211e1c98968908704f42844083810601fc84b48358ed21422414c13d0a15209e4b4838b132d20862ab90f7129520664828f6702c23e1a40ac6cb1da520462ae81708bf3176c32d85f8901f015c9f0480b870e28d2402c791030a1c0448f8e390cad1ffe32c82a70ca60d1405c465f960a358c32f8d5c8ffb45641398fc48ceb1d9c3ae87630ed2194c9fc86748ff71da428247f586221ab23f3c0df0e6d1f9606680aa8fc31c6c390919a81ef0e1c62540418e3e03dc02047df82020f723dbc7df0f6e49f46ad47df9ada49f43348b048127024c00047d788321054366865489831fe466283dc81330264260407188da00fc1f080711b12100a3e5c4ad17011efe38f80f7088d00262df8008879f033c4c983ce817f118c05f409995de02623ded1cb0a1116362c687bd147a0e4452c47bd87120e8c524458d943228941c68a1a824f1d94093442b8b1a10ac812846d21bd1ee62488495091e46aa3dac10707b60d3a0e3c5d7038e173a323c23106ed0ed63238cd307f903d603f8c9a8013123c07a8009196d062e0e583b503151dfe0728cec8e9f374c70647498b12161c69e473f8b0615fc52e4733a6b616049c1471da3761c748cb473182161362313c50d156615146aa4497892e189c4b8472f974e0f72375c4cb0e8e121c07e86ea8e531da427484eb17823aca37acab31a751bce0158ef68ddb1d743b3864e8dd7121c8fa84828d3722a434d401380262042338c2330676186433880ff05ed1ba60e28cba8dcb29642bb8d008dc73b345184127824e2c4a073c0e701311b7e52985810af2295a359c4cb0e8d1ac614a923f05dd1abe67385088d5b1d743aa87630ed2108a34fc5a92105047e08f81548d2f1d9c3ae87630ed2084491f8c8d0c9d048e09181908d1b1d743e344cf8bd2133a292c2d10a4912ae32d84aa8ce31b1c9c041d18ee20742074c0e919e519be35f86f282f717d40bd40218bea008224bc497140d191e2488e5e86474974191461b8f8a33fa30bc6c919f90c862f483208bf71eac63c45f3867e31922f1c7951871170e35f89588607069c18141838342060a2dec6c11cfd16d63c98d8288fb1a1c62c40ff81fe11f22d8c7a9249d1676365896c8b371e3495941e586b607922ccc7810d3d165e6138b0a85b30b643ef45918d9e4d4a1f8c3e707e214222b2cd331a96163c69f40fb81f638d22a5c05524d5026e1db80c9019614bc58f8117013514c60e5904a8a5b155c2e7452b87ee249a294c4b90e51149e36592708a4b13bc0ef451f829a439228dc34301f106d60e381b48a23178480c864d062e12d2287c5570a0912d625a871289b71ee426d872689df1b4449644a18942140a26fc78d24c913463b88e4086db17ec423836c851f0a3c4e944cf8e022eac35e86c5168912ae2ed92e3113e18aa251c54b27ea349216ac2d5125e407a250c5cf23e61742232cb4908ca0e1459d449f80ae1404923814689371a0c24d436d86ae0db224ecb6d0ae22daa24dc6c70c25126603182a088ef072c1e8446588ca2d9c2b98b6a88cb11942ab847288cb04f42328a2688e724f491d44658afa2db2214c5570f4d0b46361892c80c31b0403042cf807e100463e8096821b087c44a88430e9217ea043c2d1059d019e25a81d3035a021c62e806726e604343d8806708ca0c640e987c5035a31740d8808708e610a47578bc5090d10a63b787710f621dcc2a18429091511ce08681b1035a1dc43d88773022e1f140e98319096a1f6c1db8e63263e115a086c06708ca0c640e987c5035a31740d8811713e2021c25a83d3076a16dc948846f125a1e54086876b0a2e2f142eb4193917e1ef2033c1d30f8a2a440d8907118ba1f140d681b113e2019c0c98659018e12d436a8b3d24b2462c36184d70bae14ec4e58b89138d064e06387c50eda37fc237918b254a1b1473c83dc80cf01a403389f10f8a074c18c84b520e211bc1ee845f03261e542db446f8f8a12d47198299164d043658988b500921cb4397810c88cb4554734445f8e5e1eca22dc7910b4a112e38587c684b712b412d444980d22ad2222cfd308ce3f42215c58d219d10a602b931f08310b56046892f215e0b54862442587420e3c619441f9d6a10d220dc0170052050a1fbc3151ce50fce065937e87570eac57e43d7827204cc58943aba4f62bd2056c0fb01590dfe88b903105a644721a8c49920f50d1e0d6804f03550c9602a8051035d09be182871f04de0c921a0c11b26150ce6252853086531a748ca83ae863b3b0c11e81788627045c0c64183822e060a181c0fb05bf013c05442d184ea23ba167c8ef04e6)))) (q (q (ReplayFast.packedGroup 6 0x21e6335865d15fd20b60c68313002a3b8a3dec5b510651cfe1c98c4a8807249c2d3882c8133026420146f18e7e34320ecc78b078a1bc473d81d926da0f1c2d780cd1376211a008c0110f79049e00881268a9700442a5472980221ca2144c011051121de0088f14863b004418e434180220d02433c0111d7d21860088b1290bb00445c243d780220f5a141c0110505215e00892ca8583004416040c180220302087c011021d211e008895e907b00447614677802219da41ac011183920ce0088a8c8dfb004437e42e180220b82417c011142d07ae00881ea905b00444164827802227e2410c0111235150e0088542902f004443047f380224dca3f8c011178116c600885b0881f004420747eb80224cd23eac01112011f2e008908c8efb004471f474d80223ae23a5c01117611cbe0088cca8e430044734470d80221c3238dc01124b51bd600891de8d4700448f040e180220382017c011005d19a600891ca857f00448e641d98de22fcc15f87670eb239f41dc81d90f8d199e573838317a10bfe86182990041093e1c58aca8133093c04c80d905fe1db427792c08a2b35b468e814b0a2a3552277c4ef05a205ea320cc4b07062f9231bc7730531189e9528afa8c4b160452f45f785620ca22f8d0d32342468c8cf910f15a5170e00880dd19d63afa2dfc6d1246916ee1d28a508b170e4457a45638afe346a29ec01108b62a32298c011126a4a3c2628a8c8a2b12ec8d0426b8bb60d643c3874b122106e6364923481b303640dc826b0f523b0225fc76706ba2dbc2e14493a0ee00443d486c90f661d342658879251e169c92d87c50e850ff61cf8393176d01f603e8c2c875f1ea440a426b837203641358cab1a4e348c62183fd16ce0ebc6d18d24875f0d648f88c251a4234ac27184be84d714540dc80d9092609ac17f89a70cb215cc5b58c4706b20ebc6128d44875f177415883af0652213436b88971a8640cc952821b15f112fe3c485dd05623a9a249c0d907fa06e2201ccd70716310a1fec7a9076b1db48eb424f8ae6093a190c38915b903660dc80d91a4634bc1b087a9195634bc693897d16ce310c3d4832110a234aa190c3590bba0ac419483af0ae21b544268d2517660b6c2718d2081b303640dc8321002215cc4d88c4707222be42bc85811a7e2984517834306620f0c54685430b4a4a3a193c01103da25ec06480dd15190c8604c85bb1a5d02662b98d490132336a17ac6d1014a0bd218fcc510cce314a17fc5731a810b6e1ac877d115d03e600883c3151a2f2c07c429f84620cdc1bb82a9052f4b6c1ee4293870a2f6a13cc6a3064214dc267426f8eb62e043e58e4e84d715cc656425180222a341a1872e844b17a438086bc837306e40fecd110ae634320dfc5830aee34420dcc57504a106ce289856d1a6506063b88298829734bc2b18d5c820f00442f840f5802220ba04cc38d188d023631386f480fb0e1c5e640778e02247a02fcb8b03610176202850280b70edc3ea404b807e124c1fe846d01d61fbc3f9885d10fa012c43a85790979012e008804b07fa1fcc43e87eb10ae1fbc42e8817063e03ac2368493097200fc1fd808d21b6016c8d6801b097a12fc2df871b0e4244bc8d7918d020e070c18680e1044a12bc8b28485235207f45b283e31d6e452c201858b05b6196c33481812301016e1fe87f310fa1fc441e87ef063e1fac075846d00b6459402e805f231a01dc14f882680ef3f6c139808080bf016c8b2805f0096436c1fe87eb01d611b4249803f05fa189407a81b922162b54897405d8022017c24980cb01be0be407a910b0a620c2c18c9181231a46bc137871f1fb626448fe914a80b7016c184805b07fa1fbc18f826b0fe621f4075846d104d016e1fe87ef063e09ac02590db0fe220f43f580eb08da124c01f807d231a01dc02d80f51122442c0d9853c80b7463403b80eb0926023402d8fdb00ba46bc38f8099064e16e42df83d518ea44ba02ec05b1fb60a3c8a5918d0c6e44f41778279121d012e1fe87f310fa1fbc40b831f0fd603ac2368493007e023403e805d037e0ed444882f902964594112826b0096463403bc2ff05f646bc03b9180809711b407583fd0fde0c7c3f9887d076a1fac0df807d0926017444882f9011a00fc40b814b22ca0894149826b00950a4e0b28fda84d7098c14b826a844b124c1fd91ad097a12fc2df871b0e4244bc8d7918d044a098c149826b81023f6a112c1070e320d343d386630f6e190463d414b85f2052c17e8821231907f60fe85f704d60892410c4b907f61614413826301023f6c3fc829f104246b40fe8df6904f3c447898493104e44bc2df84bc904f0f6c9044821a296452481c90b5229e45441dac51307691436008813913f911162228ac119c911161d2838b18a5051e594839f157d05067b282631ebe0a8463f8b231ec501967c3816902c23d347298f66803f111479d4011908e4364008801f08e6155c41a401f908e4364008923b1232161403289b3135e161c4d64011908e004400f91f11359007e42389b3002226b487b90d080234a1c0088847003e050476987a724ca1d6c281860d0f1a481c10b8ef1139626d443b89c28283007c4238557136624642c389ae803b40d40d74011803e14344138847003a00444a5882124ca227c3ad81ed0282141200fc217104e211c00e8011028e) (ReplayFast.packedGroup 6 0x88a01ac26304f604440728f7121ba435401a83e117f503960de816b0281012e3d487710f66142402581b100a64ae2025c50919ce1dc40258b8b035d012e0f4878b0f521ecc0298cb5082e0fac1bb8db080671ea400e80990ee21ecc02585bf0d86054c09a81c102be00cc27384fd09fe0234439875b03d24b6c5eb80e507ea172c24240e58f8e01ec419870b119900ce04c801d0096054c0af8033035a025e09a852e8067057c04c801d0096054c09a81c102761dc42df84610f521ecc0ca864525b609bc3c9879123f201ec08a855d011a492c05c888321da444c7f991ad20a2101423a827b00fe044c0728033005e46d404b81fb0db509be04c801d0096054c0f487710b7e0b3c13783270b52112e5008832864f2074299426f813200740258153059e1dc409e81e902be04d4280826f0b52172c242808b10650b3e3d480990ee200740258153027604f42df82dd02be04d40e087b30d861574046824907821ed4478849c82bf026400e804b02a604d40e0813b0ee216fc042856f013a2a74167875b0eca139c27e8669011a0c9c00e8c6310661f1425888d902bd0c9e04687c710660454385815f81721a2c8988ff302be43b2167c7a90ee21ecc240809d010a04f409a924b0a0609bc13cc5a9106509be3c9863f07860aca0e0c7a90ee21ecc0f68873120e027423f928f0b4a20ca0a9c7a90ee21ecc3618e1102a60704284815b09021e4c0d781b103d2078c5c590350ed6495c41987930b52112a0e0c7a90ee21ecc0a984eb00be12043e0405f80be06ba0a9c1ed065e06ac240847f0a1248bc947404b8f52007404c87710f660c9c02586d30a5a04d409e813b02a6139c0e085690a5e041c0d6933d03d220cc2d487070d19070609d87a90ee21ecc18192b882a70264193804b0f521dc43d986d30a5a134c0ca84f30aba02340e0875b0ed213a413784ff02a609e405c868b087246e48d691a5236a414423183e101d60b3a13cc279099e20120a9c099011a157409d81350f521dc43d986d309a6069418180ab019203340a9841f0b5e01dc2f880b90d1646e487691ad236a444c05f91be83830c9c04c804b0f521dc43d986d30a5a02342ae813b027a134c9258d2d0fd60454452879123f202e48dc81c121d914b60e6855d0f521dc43d984e70a123374285c52f27c50736282850b09d613a420b81cd00a6017a025c32709a60264296813b00961d6c3c9879123f204542ae808d249602e48dc90ed1a5a1fac0e0d1b5038241442338d0f029a31020e0c303153a44c40af8ff280970264296813b026a0704166832709a60074407876509ce13a427e84ff011a170c2b4866910e607a496d8bd71066012c25887c5119a2366980864d04aa1a52466c0b90d1623167f9816521d9012e3e3895b0e1602e434591a52372414402591be8b87170c04c480f813214b40e083270f52203c46288a5013204d4439801d03c607a404c81350ee20acc31f85a901f215a62b489c88c7f1ea429c869f0c7e2534419802506c923163d4855d1149203e04c852d0b871ea400e87710f660c0c407452d864e026429685c2901f0bac1ee45c3864e02642e187c18a12233428545c38b8606bc0d88ce71715170e0e087a901321dc4050880e83830264193813d038214b63ad879302b5070604c813d0f5214b40d781b103822e2c81a87c1114d14b604c813d0f521dc43d982ed06ed0c9e00e8099064e14b43ad8047026a04ec0f685c30f864a3a2e1cceb1de629ca023c7a9065e142446e9129251e032c06480cd008d14b62e187a90ee21ecc36981ed0a5a04d409d88c50b4e23643ed84fd035a3bcc2eb48d9920e041c3d483c103c21dac6d88907020e23142d287c5137d23160f6928f1de621ce29781ac8b871ea43b887b30da604f4784852d920e1ea41e0852d0f8e170c38388728a5b16942d3804684a3116c1284327813200743d487710f66241c19382eb145d007604c801d0a5a30cc995838517a114b604c8771003a14b429288c5072e28ea462c01d26560262296c52d11892336273855c918b007404c932b2779007600e88c511932f441c28c32918b00742b0c3970ac122963b885050a0604ec407cc81082d15861c58bb68a5b02640cbc557240d007600e80990ee21ea409e87b3032e143c2b0922f081a33a4296857b07163102296c38b1891143e3c580d91975065e09e85570a1e01a428584e900b2105c23d84810a5a48bc0d7401d813200744cc89c90332065a0e6c80f082d00769de8099027a229400e83730ac2073481a48bf8af6355244fc89f17d9083e3d4820f00c5229645293bc916f073c29c48b5854a3984151404d854a0a8c0268e60914b007404c813d16f60dcc1bb80590ed21d742248505114a14e42ae48a980b210f2452c1c918e11d3609e8b60803b00749de40478ee21ecc70880470e9a2e5c0d5489f843e2dca439c8670e9a21cc0704891819e036c06e81cb038a170c433847f035903660e592d2808f141428485c9036206ac240805319121f6a00ec09901b21ea42d387710f6604f41e480cb003a2d8428285090b92011c0d8401d827a1dc41bb8373192a00723e0c199027a1dc48eb823b045a500c00840d98132066409e83730ed21d7420680d90f8d103609e850903322d3c206882706e503663e083190b8632ea04cc0d9077e0262446c41b06e9)) (q (ReplayFast.packedGroup 6 0xd24931404780fa01b45368047010101b603e815316e6011c6588d5d001202643b887a909a20a6468e8d6900da2fb444f82b1041e38ba111c2b10bba476c22088ab09ba359a107c5dd109a213c44b8809115a17f495884690d41011e03e80090132011c53687710f5239040fdc5831a39011e03e800901ca314c04c804703e30e145f6407d81ca0efc03e41cd831a0c4c357407d801201f404c83930f5231242688d9283870e1c5f3407d80fa07061c98064837b15d4620407d81321dc400480e517fe25dc39f8493008e0a6403e81bd070e04d20decbdf16762f6c5f08be9176e138c8ed85dd05b622aa023c7a9102a1dc472081ed027a011c0d584eb0a5d06ce29381b28377016433441b38ee221920cac82d2489054e3d480990a4e002209dc6651ab1039604c80090ee203943d48d490aea390468e40e5813200243b883a50f52336c2ba8e4119a901b63b887a9027a18dc40a87b303be1b240e6855d09ce1424673850a806b314c2a38c44801306cc2be8099001200d4072819500da054c09d838517c506ce04c8009006a03940ca806d0366054e3d483bf240e155c0208a4b12fa30941ac81bb0afa354c5b68d5105621774194838f0dae054a0ddc35914d6289c53482b10bba0ca41c786d7143a4a9453341b3870a28d20a9c6271a9d04ee04c819701cb04ec004819501ca054c4058a6c81cb065400480e5035e15f41c98d54835f0e4c53640e581ca0e4c0cac00900c9057e1a1833101c1054e2bb8d4902830e7c5f040e5939200d4629800914da0efc65881411222213444b838f160a0944072414182fa352209dcda51ad904d61cf8bb681cb039404c868b1ac63a8c10b923b06ee0d7409f8063116904461c983a7159503b61c78c5281cb0024036ca650aee350201ac06d001200d2051c4e710b901b6036920700120e9403fc07f14d9025e2ba8a5a80db026403685570012025c2be85771a7d025e531857114c102062be8d5480db00240368035074a01fe2bb8d4880db00242dd8a6c80cb28fc2bb8c46808301042c1857d1a25010e0e98d8507910106531857b14b500e628480d709d613a411d822d005d00d6528857719b500ce2e98ceb197500a60e18156803b033406e81f0801300741df8008802316a407040098066481c04c8029001206b404b80108013026400e8033002204f4014915f0f5200d41da877102761e2c27e82dd0a0204d42a984610f6613cc04e847908fe2a740048c97134e0f7441983c30f8a20042588263052a00e40b2816100ca3e247c28f9310da3e0a01cc0391ed23dac7ba8f5f1ec20f9447040098132004427e81a5006a1ea400e87710f6611e40198a9d08fe0274014915f076a1e2c2808553184a1184279936d049220cc631870b0966083c4d3868f04c606dc004816502c23e247bb81b31f15002613d80391eda3d747b58f631ec20c040044039920a00e4088885f0fd2020403680ed214900a600880330f52007404c8035076a1dc42808c250f6607a40f186230052172c2358485271220ca014d36d0f4a211422584a90909004601a87a901321dc43d98e11008206c40d580a309020044014852e80831ea404c801d00661e2c01a80410aa60ed461284610ee21ecc1ea84f303d2078c1ed80e50eca13ac27d8b971146017c124844b08f211fc54e848d049a010c5af87c5016609ec0a0816502ba3d0c7a58f5900fe06ec41d414182823d9c7b48f651ed63dd47b183e50f7d010e04c801d006600d43d483b50aa61e2c07281e3134e13ac02f8a9d0ee21ecc23f847903d2112c3b288a3172e13ec274846109e64db4385824b0d1e098c126804302ca054c0ae8f5682a705747a18f4f1ea215b42898496808705047a08f671ee23d6c7b580430ada275a0a0d03701e201b43f1885b022205ac8304111880221d41f190d681cb00741ed8099006600d43d487710f66142424081af0aa63c94762920d0f1601041da82dd0aae3094124849d132a059416a40bf956e02d61c28aca80832d842064035813200d4020813510e6026401a8041027600743d4877125721eca020c033240e010400e81ed09a600cc04c8b9b006a2f5c96d830303d204f4280846b10664e2404182931881010600e81ed09a600cc04c8b9b006a2f5c96d830303d204f409a81290f521dc43d9936d07b6481c28084fd00821b4c383844a8083269c32c80990f4a1e2c3b887a90bf6108c9cd82ef042e489c1b2876b0bb20104041c42b02ca007e00f8f3f08c611b479e40419a2a32a41b68bda806b00cc00e8099009613ac01a852f035500d604c801d0066012c275805f153a073427d84e90eca155c2698e1117361ea43b887b307aa07a47558b8b07820f6c4198b7b2712093401a87c501060104059c39b01430e3c5db40838da602ac35e80170585010616680a105da0b9401781fb008205940ae8f491eb23d2c7a886990fb101060418f651ed63d7c7ba80411ec5020e078816b20ca417482f906d0d32208a01ac099003a2a74269824d271212344d38e1117361ea43b887b307aa4db425987070e161b4c34782cd01420bb4172802f03f600d40b2815d1e9a3d5c7a18f51017e3d3a01ac26304f6020c059803520c2417482c906b20ce3d0482f9055008a06f417d827c806b00d407240b3816a02cc4958f6d1ee230247b240e5a12242547ad909306d6) (q (ReplayFast.packedGroup 6 0xbee07f866d02a6008417d82370b750bee01086590caa1b3413d40ff81fe31440a9802105f608dc1c88b0285f703fc01086590caa1b342b14203840600640f68a2f166a3c6c439428f81aa0f4a101c7d7177a014c19741538b820e1c0a940ff80424f2c07f82030f324d6411b82fa840700849e58203046e03fc3cc801b0cee01d42c0858c8483037c564420381fe1e6400d80210cee01d42c08203070e0e3451942038dc628f207fc021279611ac07f8c4306c208dc2c540ff804203fc32c83450f32006c33b807514f2092c13d40ff8cb2008436393cb040608bc1ab929d01fe1052101c65900421b1c9e5929d00b20904101876f051e4c0c2a7428f851e00849e5929d00b209041018799003619dc03a85e10cb210cc3338391083b160452244158a9e0e563ab8ed286af0dc437d8258851f0084363801b0cee1e6403a929d2796177407f80590bc21dbc32c8b7f048218fc24982030dd60d5c1258b2d0df22e743d940ff88d60084363876f125a00849e5929d0f32006c33b80750cb20e5411b8345083a03fc53c86590f2a4f2c94e80590ede092c20a85e319020a3c19143958cb200842f08795072a4f2c94e80590f32006c33b80750c82193c20a927f0bc5193e36384070c9d199e3638b7f0926193e77686ea8c83006c01086770f3201d453c463f870e36a22eec581143100860048799006a1e6c010863f0bba4a1231fc46b004300842df863f0cb204447658345038a170c1e981e504f918fe46180218f32019401083fd0f3201943d6886304f5189e54e82a88be31e6423580348bbb1e6401a806508d62e6417d45bf872616fa2ecc3d30b87032c12b88408b7f0e9461e45bb87262b2a219c6f9086619422d7c0cd069d16a68ea8b7c8adb0c341534569880e33e2035c95d00d61c1c22b45618232050a2a9c05100aa06c22a7c5e120320f9c6be4549a77e2ada2a3c40b19f114ce2d085d28a5b1dbc36692348a532fac3308be689e708dc279452789d249220bbc34f02ed144e19b8a2e8a1f174438685d68a172c242c18a2089f715fc50f44f38036196430a828109c717942f3831e89bb036c064834c8943160450d449d81062bca1d1c3450d0a0e8c20e4497874e0e7c55b44938d8e253c7288612891b4d74179447588163c145e1446b9d52006c32c846997ee0a24143446395ca35fa220c7ad05fd0e661cc8ce0881b00b4200c01904890f96273853887c71d3c6f1413b90f204ec57e43a385120f721cac6f9086619321c1c6690ed5051e3cc83a7028d0de63a28ae301760db63d88746863f04fc18f43658ae615e466143578d924dba1a3c13710c10ca62db85d2864f0ae476543218c9e19442f58e38863f04dc01742fb85f630cc1c88ae685f70e341d18aca85db3b841ad923b045208d45cc87730f5a0d04176885d07ae17a409b827c85db0d0488442e5a4320e1c2a442dda7222f7216dc9f511ae16143ee8529251d0b3e276885c859b07bc149c34307b909f61ad923b046a491477081bf822e050a04bc1bf012e298213dca710de1070e0e18c4c821f1ca4282407f80ca043c03f4099813229b2087c065021e35542b88d48821f11140878009044501961c9806484df1bbc76f4135838a4a0c0f94065826a0192135ca3f0b02310a125c6c90d65087e273821e8493154474e421f91e6154425041358726043c222824b0ee20a6462780090446087c62582490eee367409a8111027a2dec765837706e603641fd81e907a62ddc11a875d0ece245c18a84490ffd092e1c98009021e1114111821084930e4c62a422383da28bc754929703a6072c9479375035a0d1c779421f8a9e3122108cc430af231220f8c5650b12164c69a4047827a011a052c0a50359043e01a807f006a314c108821f0cb202e422281f1139204f45bd837306ee0d7c1ae8059021e112468e88b106e228bc45f421f806a314c0f88211006a32c46ae8c53139204f41c78b7b06ee0dcc58283fb042e0164114835f0c8e17fc087889327a2209449d403587fa0e4c03283930069011e3a68504806b084439f8009063e00d460090c7008d00d609e853b1db200d210ec581147d086e1c98c4284230de41c981b283b307b448388771b2106f63d588508367310c0a9c573188d02662c08d2e81031eac724404798aa314c6238c450b2627d2021c7030e0a0382004c009008e02643d48ec1240e010c025c5570081010e02183bf009501f610882c880971ea404c80090a4e011c3c5804326c63b0402582430ee20a645cd807d27361ea42938c630366054c0408383037a311a040c21f15ba2b2c57c8af716022bcc1ab808082a72adc5db8bdf17c22fa45ed821b02a506ce5a48b6b16762da454f8b7116ca08740a9c14d088242ca040c789044501f63208afc809704f45bd920709f6012a021c04701322e6c0cb82490102010c023878b001202643b887a906b60f1c03e81b3105a054c922889b238e3b8a0a9c6bf03b10206004804301321dc499140438492010c0a986670ac2010e04c804700fa092c124800904de09ac1078043084a0202137c0991736011a021c13d0086143a135cca7064230b2040ca1d15f205f4040424b99be0926004936b008d083e0218926832f1584464415398662edc1ca8aca81cb16bc65d408195962bdc57f84e304d501f604c8197008f03941df804680db) (ReplayFast.packedGroup 6 0x664394448f8f261a7a23bc5e50ad10ece1d987f4888f123c223400f8966003a221c99303d510ce9558cee863b180418e43a5905e0e620e6c13d1dba06640e689470b050d9633d85e1046e4fb476e82ad80ae3992143c115175e0552107c647027e2e6419b82ad050e0d9491f820e870719ec9ea40e383322082067c0cf04622cd40714379809e012435882a086cb0cdc32382311d2604fc14386b1127202a21acc7950ece186441342ad8462110c91f8287979208c41508a9d24160ab406586ac848330bc0e28ceb0a65038e06780e300c908563c887a90705083e1188627055905de3858832819f033c11b8b350482033c33d82370caa1b343d793cb0bc24fb43b981771dba2d441578c230232015c10a8449009a102497e851104ae399427d928f1b0105de12080cf0cf608dc32a86cd279617849f68c2306ee015c026820f04ae2ef41f392fd0fee05da107c0cf0cf608dc2f093ed114e10242088215004a083a10ac827042a00ba120c0cf0cf608dc32a87af279617849f687730f22090476e8b51055e0efc08c8057104e1124204859102850906067867b046e195436685e127da2d4459a835d0866083e45384090822280401741cd8e522d3c20e40cf806a19fc06782af068a3b2c0e281cd048207da080c67f246607cc080810906f20a9a0fbc3450cfe17620e6c6f7124e0f043a58744819f033c01a81f71326100c33f81cc83ef00d406781f706420f2a0fbc4e10795033e06781f703be0d620fbc0cf006a0a1c0fb820f079507de33f801b0f3215342af81f7086217da0fbc79513ba0b241b29186839b09ac19985c2819f033c3cc815b0749033e1b38035019e07343d68476819f031406781f71055073601a81cd0795054e2f681528643249c3c886f70cfe14ac19041cd89ce1e543b987a90dee13cc27b835b03be226c26881cc89ef1bdc279867f0a5628041e486510b2e032c27b86c91c49193e9228641877a0c4a032c79900c90e0e430838282b704f43a6815a8147264c1ad8ee1026e028a31fc5eb27e10f3e06883ce8c3310c432b42ed93260bb201ac7990069096e91e825b0a7111de1ad81d10bd617b423b45f7a25610722f8c199083a10145bd410f833204f408745dd863e1fc41bb43a388620e8a2d4c35d063e09a441343a5874a29522c8c7910c9a0f0c1e0861b0e1603840f4859086cb16a42ee8aeb05620d922eec5dd056232f42b88cbe8bc731a46d745dda76636ca1a3c7910f5213ac3b9923b06e61dac11a834689d71da427584e901e9170619b82a88b7f1f8438e453f83da14fc19745bb89260dca2c8c7910f8e0f7438583430895163611780f684ab04f40638509047e09522c5c1d3252d160e0f68a2f083a0cdc1a1802b00321b4c0558ed3079a06b22a4c3930a91158e2a9854f85ce3c622a4c3a715ad11d636684748a5314a453a8a7c8a5316042c18d768a173ab45d944fb89521c4a279c5ab1a15124e3aa8674891b248415341ff83fe16246ea446f88de1d1223bc31f1dc1065659a835b032911ae9198b2683170d1415482a7062a47fa0a4c18b039605241b9443387260e9461b857f186910761cc823504520db21fec1cf03a614e21d1c76906be14d21ccd23b06ee04e4413438d86e219421b6c8270a1a0dca1acc3a507260b1e51e8581186d0a1e36f838d083a319c2be8a4284d70d6c59a84772489070e91d8373002a255207bc35d11190086285858109f5006e010801b0726124a047c3590bed006e00d808f0cb230fc088408f80420e4c07b401b8042006c27985288037008400d8be70cba2f943cc8075003600845f3865d17ca023c32c8a35058e15f40e18be281ef312c32e8c4c80370e1c07b846b0cca006c56540f788d6197407b41c38d8e132c205824b0916075c30c408f8042023c2a78528811f09ac01081c3050e023c3cc8be70cba01d45f242878d9600843cc865900ea0024032813b125a0cec1b6874109922c9a047c79900ea00843cc865900ca04ec19d808f073219742df41c3838609ac01086590a922f9c32e8be50d9619c2119c48d05e1070e13580210cb2070c1fe865d067608cc07b408f8d962fdc14383bf13d612a44ea8925011d08ce1198c150b2109ae010826b0a9214a45f3865d17ca006e3cc801b0cb20e8c9de426b8a9e008413581c30cba0e1c74d8c4a84d71e640328433004219641358be90a522f9c5ee8b3b176e2f3415885df071a1b1c3c3835917a23b7c36a869d11564e1c457426b8a9e09ac3cc807500c9153e01084f3870e124e626866118a109ae1c3826a80eb1dbc363923500e911ae01081c2886700841fec549070e2b2c3328c4c80430ff40108799088a196469485f086c31e4422d876b086a19d212ac22f0cd10086010879904aa00d41b083fc882b04f45c380690a0a13ac37a436186c20442163cbdb0b0628d212ac02104aa4a74208801b27960ff411786590d8e2a2c101425581fe1e6403283fd022209061ad8ecb24763b840c19244842b095410a894904820b1a1c8c8550ba50d8600d84f31dba2d441abc40906ba0c7a17dc393073e2f1a051c7710145086e6fa85871bb1080e4138153863e0dca010c21b004203fe3cc84448043054c01080ff0cda0bec101823715e208dc3cc801b0cb220bc0ec927f0bc6156a101c2fb02a6008432c93d50caa1b3492382031b01))))) (q (q (q (ReplayFast.packedGroup 6 0x4621eac679061649fc1ea840088c300244cd4401869a070c066876706ba10042cd43d585d20f54590837287ab08ec174878d24fe1dcc0a183d5165a18c4813811887ab4cec3af8ed286ff21fc819437d9bbe15aa1bcc00916062c1c57b885315f90b4e07382d300122b2c5818b0715fa0df40d142d384da01ce0398fcf0d323eea018c6eb01ce1a7c1d5803104da01cc8408f7b100e3f2a14bc97d08250876069821c849b49fc3c6843d00f6006410e80c10b35087630c8177123e12c46b94189800a1a3c11e860b047e06fc0c4819d87b6248c26e41898ee60f740c4926503371d5c6ff41898ab207bc05386ac82af454c0ce915a80633cd41368f38800b00143d0875d24760dcc01887f9052d00c6952847d001203a4002829f0f421d7491d823506e619c4114870f1b8609f4143814300561064058803102de05941ed90ac8063002407487a70e1e00c47ba85cd02c23e4a074ced10cbd039e2d98fae80631e843ae923b12fe002438783db0c321b7c776808300621a72058c063054d00c668d8d170cb63452002c005053a0ddc0248e64800b4a9423e80090e1e098c3b9800519160de413e803102e605bc0b280b1050e039c239837701ee15643d9846509320b242e686d308fe0a540cd40e784c60a6c11a829107ba042409a80a70b9a40a486d90c1060a43ba018c3d5000a0de413e92a5191611f4004870f04c61dcc1b380e9247611cc1bb80f70ec60d7c2ac85c70f660a1c732849905921734369847b08e211fc018829508c2064407340e9a54a11f4004870f05360f7408481c502ae07cc07485cd043a3dba002d2a508fa00243878263000a0de413e817302d605bc0b2828703120ddc07b84651cca12641648019009e0a5421c83db03370dfc85090ad060a406a0c4c379050e09f423e8009254a098c14d823505220f7409a8619059a10ec053800103361e7c87290cd21b6430433990ee800300048369063060a416a002d2a508fa0024387826307aa0014239926505360a44118875d07ba0dcc5eb827d0c3210ec074869b1fea3ecc7ed86e7107103a60c481671ac23dd201dcfeb02ce3db2002d2a508fa0024387826307aa0d9c3cf84c30ab20de4166827d000a0ddc07b828708ca066c24c82c9003200c4027829508720f6c36b92970dbe052430c803b01d2074c22c846d01cd03a67d082d31f8500ee7de82d31f3500161bc827d059a16e43cf847d254a098c1ea8773053608d44bf83dd000a029c0cd81e70292055c3d9824d0d6603a436980eb106e20fc23087ed10fa00ec25e84951eb1130e952847d00121c3c13183d50826220c36d841908c200ac1f4855906f2050c2dc82cd04fa029c1438377056e0a6c34f87b90d6603a407584c3107d0ea60b3837b1f65039e37580e710920ea41a8c9e902c20dec7c240e78fde21c40db86d706a205840738f5f05a63d8a1a8cf891eee3e2c1f083508dd73ef47eb86991fa11b8e3698ed28dbf121491085d28daf3cbc0b08f3083370de43b980a7028639941af811b24ae0a6c191876a81d303a4359403b82ba00ec0cd8f5a81d31b5c0ae8f6301d23d9236dc05700b20dda36bcf4901d23d2a359cf2f02ba0002358c7631bfd1ab619187b28d4304d41ee469f9fde3f8434c8fc28d3b3f9c7e286991ff11a6e7f58fc916b63fd234bcd6d001235743698d71090a1e0436c869b183d04c608581308d1b1b4c5f884848d0b2ccc58c8ad9166e053436c90f48cef2ddc905813f06ed19b633685cd07ba0a6c453923b0ed21d9c1ae82af0bba0fe423893ea8ceb02142758509027e19c62b78293014d19b628086091dc21b4c03d86678a0213ee20284fa8ccb13ac2818505080a04dc27980f48cc32a3c5d683768b7f16fc8e191990e3e46e2327c0df0c9d03563c6820b0fee03540f9929a8c9f0334919897284171dcc10545d5841e0d6c59a864f1dc1082e4c9835b1dc2054c2ea41db8416076a0a7c14f032b0ef40ca414f89ba053c30c81c503e626f4065873682a71d9c2f581528c4b313432d8c4a843b198410e814d0c491986621814d1a41197e6b08d6e8cab0ac45c146278e624bdc1ee41db9bae386c2c981da8417373c10581da8c33037c3e7414f83a62d540a741f9a4760dcc02a81f889b33b8459a835b062618640ca400da40a136400687e68c330b8c1dc45f78c1a0d5c91d4125841e049434a45eda4664bda2f1cf2107f104967d88501024917663b987ad06b62cd477086050bab13f43b545c59f6208f4156c2ad06ed0de619b8647173208c41bc8e648b57357c6b544dd87ba137494b45a98d1e1e843ae82cb0385165e42a85d48b2328a42bb8b748b07160c51c8573146d160e2c0857717f10b5e26582d726e115a60048bee8a9b15bc05384cd0bad14ae2f18c690b890496300823d024a3b9c5c38411104d14461dc88870625095623b86f504a913ee279837289ef157c29a44e396f6066420483a4837f16341ad8b351dc24e8c11f81be8677102441340ef9e8e0b84077431d969615cc5a640118b560042097c6cb06760c72096c12d025e28d2259c4b31085038e11b80e2863b0bc417b8b2318d505e65ec88c109c629fa092c8a7063a05e43b3812489e71da42d4406d8d9201b2225c3bf089504ee09d865e881f1d5434b425588ee103a071c0e30332095220ac1990829016e0e5805a8967) (ReplayFast.packedGroup 6 0x359469c85931a85133e183861919a226fa24cc25701c2114c267861888cb4a9424c4463965a18d435e432788260b8472c42ada54a02c2145c4d719d6200c254865084bb43fc35e41fba40e00ac0aa921f02923004875837b22e1047e3608ed281ef00d400ac1fb14d90016002801501ee047c76581fda5b60dda08fc66101ef005407b8005023e0d14154867f0931047e00a8b35000a005408f81fd0d8e2a120fec015023e06fe62b807e823f005459a8015023e11cc16c81bf01ee0b240fe800506ee15bc12e88f119f618e4940425d95ca17aa08fc1bf002a03dc16481fd000a156c2ac867d0b9a0a1c2318377055a097431186c90e72399400c845d08ca047c4ca41fd802a00141ee862f247506fe00a8005015b17cc1d9923a802b001400a83271759005605681bf03fa1e9c00a82370515005605681bf03fa1e9c00280150d8e0ebe0e1839586b601fa00ac0ad037e07f43d3801483fb00142ad87a101221d5c3ae818b1b16070a0dfc0ad037e11a4002416d83de1bf2056c0ad000a05b40fe80150d9209ea0fecc870d3905b605680050d96005400286cb015a0e5493240ad837e00142ad85590d1219f4341879f0b921734143816d08c6070c364872b06b60d7405684130f8e091430c801908b2020c0fe416d8ee61b2c1d7892d02da29ea34ec68324ca1d740e144638ab61a0c35881c2837f06fc14381dc837f0014765877306de0f741438ea9038606fc363869d08c649fc0b8855b0c3e02444d3861913a1118e0028ecb1d520dbc0e185590946118a34ec6830ab60b642314469a0de11a230fc4cb0e761ecc9f59026848f187c123469ba4760d7424c467380aa489c3b5854b0bca091232fc9c11352262c49888fb113226c2142d0271da509b61e0884680e709b4139807282af039c14281568c7318e413682731f9118e67d9828522b918be3b185eb8e723b4a2d9c76319e116a63bf888a8b23481c3504005800a35142bb8a688b1b15941c7857581062c322b2c08318bd12c66068418892b122c22a40058ee600143cc801b0ab60b642588495050e159491d83770ec61d743b380490ac1159614e82b9098744c40b090ec898300ac00c8142896312c4002879905b2156c00d84bd850e2312258c0050f32156c011858d092a033c11b8edd055e399402b8eef0d9a126453783db0a1d1256088800488f7032c06d81f288b70c2c2e38ceb0e6a1cda1b0c3f90c6a06240738267052d046e269914304a900c63078ed280471e6434580cf0d2900160028031004648ec59a83770ece399402b861500fd030e37688b102ee10bc3894023806200143b9855b05b20a1c0118869046e08fc0df866115ca030c46281430056046c08e8361083f198c6b643618bc20d8493f8619051e2b22200c0df061a2b22011c02306fb0ae48c74023800a0a1c16c855b006205c406180550286008c46287b7017208c413e811d059a079c128887b0b86186407042d58bd6194497883f8859709141a6802d041203346be8ac90f221fda018c00500620b2c91d837706ba39942ad828700920b541b282e390f6126216ac2cb000a0b4e59a807e859700c4002823704620a2e13e807e806300c4145837700924b6c642929e85171304018c031000a1a5491d87631c5a1cca13fc01f01ce0a5c1338b0e8063001434a860b006109d631c81f19d6a48a420f40318ab6005616c8b16800b0014330803101221e843ab875d247649cc00a8779049a38b42d44015934e1e843ab875d2476370c1b980550286045c048802b24e61d643878661251643f413a81ef1da60ba400a834d0c1e33e406f81f084eb1e843ae923b21fa02441b98055028600ac93989a70cc2137430c82cb03e3115c126807180e21a7413a80e680e30a2c13987fd22ea1a648b5404f84e645d2018c005006248ec59a83770ec60d740f8868f04ba01c43878c8d18c60f042e28e650e2238b402b804f019a12a42578e79023e265400f8590823f0b54142827f04e644d2038c5f524760d74002825d08e61d8c1bb8b35023e0ecc2e285591cca38b400c8057009e10e409882d307b617249b686191dda0b8c4ca807101ce007c1338aa085c7062416ac08302ca0b5455042d38872174c9eb82d300e2039c00f826715e50b4e0c4849c826304c4155c5cd07b901c67ce8fa71e663e547d08f9b0c5201c214bcf9f1f4e1a647cb41f1806207c459a867900120a3e18c828e83e30ddc732801908e6156491d87670eba1d8c3b48b35000a1dcc0f8424d95f215d457941f19a8e166c22d8618831309fc139913b22661a6489b414983e215943a48d56806300143b981890f1a19e4932855906fa0f740f781e70b9a052411d80310c5e0c641268ee106e61d8c08f83d312fa325414b81772736020c4e6858111f909360a192cf023105263b981c30ed21d8c3b3835b06de0932018c00503121e341be927f24ca15641ee85c926da173433c877305563b841b981490c321d8c08f83b312fa325414b8455006205ac0b2906d209a4172155c23b0f1a49fc932855907ba17249b68679028600ac15587ad0ebe18642cd42ab8476050c93f83dd17ae085c32c87731da604644be82e305560de41698273050a059485d43d585d23b4a1bec00503120f5433c83db06fa00540e1815506de07721bec3db0c5e1e34174823b16421dcc1b9814306fa)) (q (ReplayFast.packedGroup 6 0x1a0c061401f81e23ed400f8fdd1fee18a468b40f184e6459c8b1916d22d245cc8ab83e101e2111a00bc017244e13f421e40c3848a04fc5b14003800603ec061814f046e02e43458232829f03ec00280c30006009c349803d00b206fc11784750812053a0dfc693051100f62838259027e08bc293803c818703ec00180270f4e481c14380c305360f740da827481870014932875d06e604fc3ad87a7240e1dd43ac864f0d1e07c4313843b045e182c306843f07f2030c10189930b2103ee001855d01f606fc14d87a1134e0a1c90f82758e1e03a40a48ff702ca43ca0dfc55d07ba11ec9198711037e48549b641bf800a175409a40fb800a009c3b980fb045e08fc0df860f081224b403d8202837f03ec11f822f00060014013855d0c9e10ec31381bf0f42269c3ad87590eea07c421f83f9007b080c4c9803c83e303a413a838f15fe2bec57b8b0103e22c1a13ac0e9189a31546228c4f189207c62c7873c837f08fc117864f0f3e182c30285d901860f740e2847b242a23b2061c1d70186080c334849507f103ee2ae8003042e1a3c4d38089071e0afa044cc4d18aa312c5d08c508007022400280cf0006137c157866515110226002800309be0234013808900b203ec11784090816053e10189930cbd03ee26f87b70d2a12f2044c003004e00143b98507027e04dc1b78089045e178407d861124921ebc3ad84e90cd207c491480c501a21934225871281f7000c01380fb011208bc0028507027e06fc1b784df029e023431c824c841f0c8c13a41bf8a062304334414f8bc21dcc31d808d15ca1dac33489931182197a044c4df011103ee00184df004e0014061815301f60164084813b845e0496204820282131a541228a47005a100416540fb800a009c061800309be141c09f8089045e19a492440c3818a03441a640898f6e1a541194003804e00143b9855d254a02443c68679015a000c1ee81c508f648cc0a7877d0f5202249fe4003800a009c2ae92a5012219e4056878d03ae022436980c3050e000a061c13f048a291c6ff802d172502b602c8501087902263b98b63027e13f4122802d244e1ebc6c74027800a083c044923b166a02b43b1802703521a3c0df4027800a02241bb813f24760d743b180ad166a083c07d897d035204ec2ab8125081e009c1ee830305dd009e3b3875d065a0cf43d18d7d004e030a07dc00501120ddc91d80fb0da20424178c3dd06060ecc177413b8ed211cc2818695002611242494109800a022407d86cf050e0f6c00481490b5a06da07dd23b06ba2cd447580fb07660bc207dd23b06ba0ddc09f808504061d9c3b180ad041e0cb419e87a31b56030c5ec83b50d290226002820f047a022407d81090d963aa493884690eae4abc3484109800a03ec044823d042e083c3b9868f085204ec41887b305d249cc1bc40fb811208b411e8217000a083c084868f04b2157407d89a705d249cc3bc82bf95fa2c1c57f8ba11605042619f86cb1d52071423d923303e61df408482f30e862ea44f5428982760024046870f238603a607485aa81f7157493c80fa84b31e9c09d8233801202340a485ad237d03ee6ff855c81130014044808b165a03ec119833f0d963aa495f8ed703de03043a14233847608b4045820300561dcc1f4803906de085433485030aae054c107812524fe2c5418c82d481f70224002822d0476022c10183e904660cfc0eb80fa84670014116823b0116080c1f486690a0618841ee87af038a0c3a07dc22d0476022c3348509067a0cb4174822d0476022c596823d041e1dcc09b836f063e0854978930501f648041c640fb8aba37fc9f781491635022611d822d000a1dcc12c808920de1b2c754866908d203ec938892d03de1d8c484823306e60afc30b40fb838a1b2c23d923303e61df408482f3165e1d0c1d986328113096411d822d047a00141078773011203ec36883dd0026339c20b866907ce49fc26c854909be141434a836f0ca216c41448319096a173a2a4c5570a021a542dd44d984b20014107823d24fe085c26c84df0d2a1edc1bcc77906f22c0226cc259011203ec3688005041e1ebc11d823d002649fc20b83e702a6157499d80d58012035207dc22d000a1dcc3d983dd0ec62cbc1b9808501f60afe202831e8113096411d822d047a0014107877301121ebc1ee81c5061e2d8c09b836f09b23bf428186950eb607c415f44d9800a0f740e2855709b201fa187c23b045a1dcc0f980c502a600e4334836f0a061dac3c6855c8113096411680050ee602243d983dd125a1d8459788b31212140c11985cd0905022612c823b045a00142f686210112021441a4089847a083c26f86950f6e20c4283836f026e08ec116877309120bcc044831f02a6085433483f9061e0a1c30387790aea1a1455985bf0a911886002855d07ba1e3423d9233038a1df41798b2f0416242212cc23d000a083c19f82e904b202443db88311da5141e5b0850684b3001419f82e9047a083c34a832d045a09648138dfe8be707ac5b786bd01820f720b5c0090be500060b2816b0001164e31485928c3b3ecc0b38f60860b18740b9816521b643bc18290288c3b05cc0b290c08bdb17b41ee44cf899e112c38383c30b4a1cda2f9cd1f1a36345c5d08d14848f091c7d6861d1f7109ee2d4816f02ca4284310909a800b00140de827a8b27) (q (ReplayFast.packedGroup 6 0x5f400b800301760f740f38b35000a48ec3b48503004e013c0f785570d2614f41e982f90d2a05e41bb86450ee61d9c3ae8763043a115414785f50ade0d7416485cd0152039a05dc0050006005c91d87690a06155c3b18b35017603566bf807e81771dcc0138003002e2cd4002923b0ed2140c05481630aae1d9c07583c1069a03f40be800301d600143b98027002e2cd491d87690a0602a40b1804f07b6174c2d285570d2a05e422a869307820d3407e861b02460ddc09f835d04060b243b382870b1a0d8406a8393017609fa075c773004e000c00b8b35000a48ec3b485030152058c2ab87670ec60ddc26e8ebb01d605f630a81be81d7009c0018017166a13740f7834d01be001491d87690a060ddc32285570d2a05e422a85f5061a0be43b18ebb0ee602a40b1835d0592039e14383670b1a03ac14b86eb13d2039c022826706f6089a075c18901d603520b1c61f0b9a042c26e83c1069904263b98d4681530014001801724761da4281855706ba2cd467d8063070601fa053cca1193a31dc65287810db2136a00bc0050006009c3b98017009e02a411a8229068a0b342758203014e0c8c08480ad054e1a2433f8e2302c614142e7836f07d61f0c3cb4163802e02a41a28235004e000c16680a70646001402784eb015a0a9c3448109046e1404770807e815b3b2c0f3834504521dcc031831504a207dc1ad8817015904260018005002e02a41a28235004e0b34053832324e23b2c0278229040613ac11b877316c6140c1b785570b92173405682a70e5619fc004807f0f2e110c3b58eb5269a12da075c393017705942158a7719722de46c382b102fa424a056c29100c602ec3a240a9804e013c00b8005000603ac02c80ad02760164607843d0a9a02a2056c501015a2c441b940eb802e001401381f30a061d6c3b092651afe065403f40a98d920b5a012c61f0555005e0138005002e0164027813b004e013c0028003002e016401280eb059a199405486d31da621ac0b1832307b6288a075c059004a1dcc93f843d048a13fc104920108521edc4189227001200d43cb8b0502121de2012c50106e6013c3b188270cce3b4c20486d2802f0014001802716c604dc08080170a0613a402784eb0dea0092027c99300f50096281875b24ca1d8476980eb16c604fc12281bf0da60094266804e81d7182c34a86d3055e199200bc027000600145b181010aae005c07581f3046e07c405c819083e300140f9822900062d8c09f82af040608dc075801709fa0dbc013834703e20a9c19882d5165a1a3414241f1845207c41b7828d04ae0f740f38183247107ce00280030aae03b60768111160903b608880ec83e30b1416480cb01be110a038c071071e15920dfc7b7032320c476980351ad21a5c69d40eb800a0a1c00b80030aae009c2e683dd06e2042c185834d046e03ac089c0b90b5103ae00183dd0216009c185834d055e0a2c027c4c5037d00fe38780e901d6044c8d991a720a63fe4248803f08da013c4ef41138036107a075cfef237a413c8b782770036198c2b34017800a000c0138b63020204dc09f8773002e0a1c0f88237045e182c93f892d246a3b4c4bf807b03221374494884b152e2b7c4358a1504a6290452782030b924b1c01f80eb084e044c180820107be28aa0f8c55716c613f41b78137027e1dcc34a868b04520abc14d82cd0406054c10783230f660fe4369844d037f07ac03f410183ae2aaa00bc5cd07ba0c2c4064003804e0014001923b166a0ddc03d8017018714041ab847300fd005e001923b000a005c3b480c30a0503560418acc818748ec3b18b350ece157462b849b1bfe1ce41ee801f801204d200bc005000648ec1ae8377027e009c59a807b04061d8c00b8357080a1b8a00bc00324761da40028503000a000c91d835d06ee04fc0138b3500f6080c3b387630ed20a1c3b9855d0f66005c00f92a508fa19c423286d3090a0d0c22688330b5a09d200fc041000648ec3b48767000a0d741bb813f004e2cd403d82030ee61d8c3d9801702f2007c5968485007b1a34555401f800600142ae8c5702f21a3c91d87690ece1dcc3b1875d01aa35ca00bc4d30c4e11c425283f88007001400180170aba023457284d1003e08dc765834508f648cc0e28ba303e60314275803d0e8a0024282871706de040201ec005003e08a411a80031d9607140f980c5040600f41f684eb002e15740468ae5046e1dcc33f800900fe1e5c61d403d800a007c0018ecb038a07cc06284eb002e492a00fc003000a005c2ae808d15ca1344013801f1afe303a00fc01f0006001400b855d004e141c01e813f253a291c122840d0412255c6be401f802e15740468ae5000635fc0018005002e15740468ae509a2009c20692bb002e1a440138005000615740468ae50a0e0dbc2f583dd08f648cc0c19215038a491449383d2802f000c93080170d12062a00bc003004e001400b87a724ca1a0c3ad87570eba10347608373027e4ada00bc00324c2009c0028773002e1e844d387570eba1d649398ec106e604fc28080af129e1ecc20692750186007c1ee846b0e89007e93087a10eae3b044d3871908be007a0a7c27b048d03ee0788071093903c60418d18803f10e490f845d0292007c12640c38e760f749198ba2802f000c0138683000a02b43cf8773001216b40a48b1b002e) (ReplayFast.packedGroup 6 0xe62011c00b00060764046803915ca1a54157866503b23b4c361802301e500e60058003004e00e430481d9011a2c5a01cc695021e104a013c0270072000c41482d9001607647d88287009e0e94025802b08ee08dc08d8111001d012e30a82810bce17942864039804e000c7d8804f074a00b414380ed046e19ec171400f9a76314c007851e803f00d400f40278006076400180270ee600de292807e804f000c005802703da364492f84a7178a135a013c0031052360200fc4d30a29003e6b68d1d09763552005c01f0016003c01386c70d06066c3d04027803e000c005800f0db649840138559082610645178ec1005a0fa40319026804f066409e80a91d26199c1b986890b66303a007c0030ab6157409e832f00ea014c013841707ce003a013c1990ccd003e09e81ed035601d44a3877319ce003c60783cd2185003e03a813d065e014c20b83ed03da251c6968cfb0ee60a647598ee30ec61d742ce927116823c6c00785d30ca611ba005c01f0006002c3d392650d061d5c3ae8ec106e604f4209400b803e000c03a8027027a01a40058504804f000c03a801f05b2104c5728862803f000c00f8027006e49845bd8f1f19164a3c2ac4037965a000c2ad855d033204f406383f103da185c01c832f0aa61f9421a4027803e1dcc14c8003004e49845bd855903da241c4a38a2f1d520d2419a828704be187c2e9872103a61fcc2b585a5095a18647698e4106b62cd47709245076e1ce40d280fa804f1dcc14c80030ab6157403a81cd033204f4063850903da0cbc01c875b0ec21d942748553168213447698a470ba63c6c0078d7d08dd007e0018b7b03b2128c5728ed30d92000c5bd81d91b01002e3b084e900b2134420b400586b619049d14003800a000c33b866106861f7a001c77300060a64001801f004e002c59a80ba801700dc0058003046e012c0de80128097002c0028037045208dc36d80270406101407b403b918a05cc0b38f72806f007c01380030b7a0b4c00f800b0452012c058800b003e012c1538229046a000c01d80050b860abc2758203006e114404b40378bd21eac3b983f9006e192c485835b03c21af2025c00b045208d400f80030b7a009c00283310686012c045820308a603841de807e8097002c1a18331051a075c1148235003e00ec01380030f5600143b9804b055e13ac10185ef07f20224061830706b60efc3bd40898bde0fe4145842f01c2140c2ae81e703a6174a025c6c3091100ee11885c0804f007c005800518ae10a43d089a704520a1c156921f02920f6c0db401f803e002c0028003004e00ec1578665012d00ee0c287ab0aba14040de8ed3059a0ddc3238ee11dba004c66e822905360b0434582510c3217ca013c01f000a009c1bb850108e5009e00f86db001611f40028003184a339c00981071a5a0b84952888304c61eac10b823105220a6c05783dd050e012c93292070eba0dcc6ff8027059a17cc30c818307721a9c044816b060a0374253803b07523dac2338f2e81bb18741d48f711ed2164c7ba402788f648cc0da8715004d012e0e285570a0211ec770800907a5007e0058003000a007c0c2804b247601843b4868b0a0648ec1ae8377027e0abc101875d0ed22cd43d5855d1da61b1406e82a1060e118c1fc86a50cad037616682950932079c1ee404b8006007c0c2800b000a08dc34582af09d6140c002800b045208d41578203005613ac14d82370462000c3d587730aba3b4c33a83dd16c6079c1b78313041e0fe435583b900fd007e0018005184a007c025847281872cb412e401f800a000c005847d0f5608c411a82290536013c33483dd040617bc00f8502804f02240a4830507523dc200fc7730aae1e7c3b5835b003d002e00187730532002c59a8003004e315c05dd08b00fd009e1bb8005004e1a546d685f700c1009e0028377027e48ec1ae87670eba1da459a87ab0ee611cc084850100c217ec6ff868f009e080c0138b2d0c6a10cc35e40278ece1da41fc86a52675002e00187730532002a00bc4691d51002e00180050016016400b804f0276009a054c7a10f4e1d7428083728017002c00280030b7a02a4040804f081a2d8c18f807f040e0ef441640a98016000c2de8005050e085c21487a101223094269875d06e604fc2fd840d0c9e02bc0b584570105002e00187ab0016047c34a400b8016001400187ab17ea49fc3d585e90f1a137c33c820b0aae1034327859b0e02029e09a84dc8017000c3d586c5047a002a013c1bd181d005e0408003802e2cd41bb8005004e013c91d80c30005003e3958d9a8007000c00b923b0ec63b4c013804f015202ec15282a1059a1ce4198800f014e12bc41992f0814f000c00b8005247602ec05482a1001e2cb43b18ed3054a1ce43b485030aae1d9c3ae86570d1605e404b400f814e02ec054801705420cc4001800524761d8c76982a50e72009c1bb813f0ed2140c2ab804f06ba080c59a87670eba0fe4346800f0cf610ec78f80dd0e6d029e054801701760a8418d8003000a48ec3b18ed3054a1ce43b485030aae009c1ae8b350592013c14384b90b9a19b45968c8b0c6a033c12880a701aa2a542bb8e0081ab0d440b2816f2146427434c90ac81770014001801724761da428185570ec62cd406a8003000a005c91d87690a0602ec1ee85cd004e0ddc2b785570ece)))) (q (q (ReplayFast.packedGroup 6 0xf6c77080530082150c03ac1cf03b9014e29985d30b464a5a01fc03103ae0dc4027800500060dbc02a807500a60c2c1ed834d021602340e18e2d007247c434985f50fa616f4285803e811b1544287403fa3e21a4c2dc8249007e063c0a14075800a013c01883db014e0a6c11b836f000647c40fc807505da044a03ac005000600c411b80ce808333ac26b84a917664a5a018c377247600c44be804107ba0c0c17b86c505e10106002803112fa023400191f10ee60f6c03a85c50d2a1edc20980f7075644b40b78fd48063023491d835d0ece1d743b48377166a001400191f10ee6013c08d83dd02122dbc40e856f03de21bc0638249006238b403086150a6e1a4c31a821d09ae00140018249008201cc01040318d2a1edc04380bd0061046e0468b3502230014001830b07b60d3426e810b0a6502360028003021e0cdc046410f855e48ec3ae876906ee0f7434d881d00f301e4437408d800a0abc1ed80a706622cd491d875d000602340878e2d06ca143c22d85330ba6168c007410f800a000c59a80cfa3e201fa053c0030ee615443328074811b000c59a83db06620b34157923b06ba1d9c3ae83770ee606f403a85610032133c128800f19d6278203ac551011901062428528800b00143b18373247601543d487ad00061a841b8902700822e6c30c86f302850106002876324761eb43d486a103ae0dcc00180a723c61d5c3d787ab0ec201bc0348075247a157c280848b098e010419140a7800a1d8c91d80a7046208f4054c6950151029e002876324761ea43d68111014d01be553832306e201ba002c00500062e6c53c409f932613d403d407380e6055a01cc773007101e63b9807900aa0dbc114802f0c62190c1534079855218f4150404187fa1c6a002c00514f100f60298730800b01040018863000a043c067811b0d263bfc091803d06e6031c88a403d8006046c77f88630ee604fc09b8255007a10dc4e7822d0c9d00f6202840d085a00f449b809f00f1048e067800306ee48ec0bc813f018e13cc2168627007b120c24286d10d8600f208dc4310235033e4c980cf00f5046e0a984f303a1043e002804110c6000c2738773055e19943338521223e04dc087811b0a960dbc75a411ba47605e41ae868b01620cc408d410f8862043a002c00501d9033e3689182800b01044318003055e1994333911f026e033c0918237046208a43f8868b01620cc41a181d7000a0eb4902815110ae0f943ac8a92800b1214228800500fd048e59a817900fd033e02082af0cca199c00184e7021e054c1fc8451019e2a1a08fc2b30a71046e91d82a506ba0982088c23700fd043e0a981d106be0d742ee40fb8abe250c00f40f7a476021c1ae87a281d71a2c05840238ef2008a073c71b086e0ff206ec79510c2195a061cb8107de030c9188432818f1b6c22440c395862a0477f40bb903a2ebc0a840af8f5648f43ab87610b8e4ab429c81c9035902a63db8830812f392c4a18ae4809739d4025928e811b175c2e8810b1cea129c26b40898c6e077a03ad23d0a6a00ac6034069984200ac22e405986122632029c0df019a0d32025c5a30b3e1c6a01cc22f0bc200ba00fc413003d00de35f8746805f2d0c167802e80632a942b98aa2804f172c19c84d6804700d4582400b857207f2001c00300160df41bb40038016000c09c92db151e0a4c905400f966a0f4a005c003001e009c01b855903da002c7708373006206aa005c0030046003c01380370ab228bc00581390072012c11e847d26121b340ce404b8006002c0078023004e00dc2ac813900720dbc517830b184a012c0d282e701fa4a2c1a6829b0f42269c3ab83d31bfe01360e988908097000c005800f0046009c01b8559027200e45178371050e3094185820506de04cc48381ed0ee606b40e589f10a8625f42e980670096269c04883d31e4205ec2db84ad0b52053c70f80d51925012e3cf829b1c8a19cc1fa8484807328bc185890703da30941cc8b35247600b448487690ec61d9c17a8dff006249540d6834d1bb6120423c92a50bc6174a01bc1990cce2dea013c0030046003c0058773004e07b4517830b009a04e401c847d006e08f42a7834d01922b1c30589a7009500de0268139006d013651781ed06ee158c1974039800604e40998023001e009c2ab8413145e0c2c48381ed00161dcc01b836f0a9e06b40e58ac705d21b4c08380390f42269c048875b155a0f4c061804b059a1cbc3e5845307f1012e0988391069900e651785570f3e0a6c51781ed035a072c4f88ac70ed60ba420684f0806f28bc0f68b3524761d8c6ff8f1b035a00c60e59034804f000c0078559027a2dec74984e326560dcc67387631da6009c0f48cb500bd009e09e83730ec63b4c5bd86db11120f72011c00f00061dcc2ae81ed120e28bc2ad813d16f606c40d586db195e1ecc3338f1a801f003c3d3847324ca1d5c450800f24ca1e9c239800b09be1a3c3ae837300060abc397829103b204f425181fa801f002c0018027001e0764011840706960e92011c7730006003c0ec80368027066409e84fa801f000c0138013082a003c16c8ae50061003e0138003002610549e7924705b2008c005908b02aa07640078111019e013400382a8801f134c00740138826004c696813d00d206ec2824023804e002c00181d90072008c30684070696) (q (ReplayFast.packedGroup 6 0xc00081ed03b228bc00687630ad648ec2d18371251e02bc813400d800a000c0008a2f23e2241c3b987b300960134006800f03520ba4169400d800a0004517830b0006241c20e82cd001a00ac27680e116a205442cf842d21f1003e3b98907145e012c18581d903da0d3408580fd251e14cc197853f0a2e1474007836f0ce500360028001145e0c2c00190c7120e1074166802b09da03840a8859f085a4a3c29c854310ae1d642098a928003001400180010ec60dcc91d813d001a408c0098683047a0062009c003000a00043b18373027a0034811923b23c6007c5e4801324fe0084347833f1d52069c19140218ebe1d5c3d4876108624ce46ef8a91023d007e001800500021d8c1b9813d001a04e491d91e30eae1ea43d787ab0f5a1d8400c93630962103400f81a700de363c034401fa4c2000c1ee861901cd0066001800500021d8c1b9813d001a408c91d87570f521ebc3d587ad0ec200640f180bb034e01bc191825b00d20a6c01e848a80330f7414d84dc801b157c04b4001800a000c0008815001a138c11e817f0d9e3ec430086a324760e641f3875d1bfe13da006c001000a000c3b9801f24ce475c2698413001a232c0458085010626a2006c0050006007c93380010ee6475c20990230f1e004c006802b003213b4347885d10c210c41ad8d73152612bc07c802103d20302010c78f07ba4a6c19e8721116d007e00f899300fd007e00080050006004c016802b003201fc1ad932b1dc22e64013855f01f61edc07783ad056600ea009c399045a08ec1b6400d800a000c20e823117920cdc14f802d005613b4749875d0049000600080051c5a138c6c0400180020014044807f1d8200141ec800280030084027800500061dcc0008373247604cc09e8139001a077c08380131286157c292801e802704e43b9878f07ba1dac0d08207068100360018013000a00041b98139027a04cc91d8021009e000c3b980270f1e3bac1ee8e4503c607a40d3800d1bfe00c4397854b0d1e49fc28c80dd02ee010c147403189da260c3b584850bde1b4a013c7730d2a1a2c167841c80030d6c00180010027408c03f400180260d6c3b3875d06a61da4010804f000a000c3b9865900021a543478eeb07ba078c0f480bb08660834006821d089603041ac80190db60e640288027007e14ac10b8031007243a201fc459093a01cc078403980a2085c2428325087e05d49d9903306fe224c36c8825076232ca018cd511aa6355c62487830345009e6128d808003004c1ae835b06be1d9c3ae87690042013c00280030ee6098c20e8019004a085c1b78291004e4a941ee81e303d202ec21980310826031c1938dff0a72186c240827901d200047ac815d1ee900c60188da31aa6355c6a68ba11a9d00c63b3876910664e2424783f8804f13dc218868a804b119415084f70c7a1a2a009c35b06be1d740278005000604f45bd8013018e4f8c0e481d507c90086002800300420094811808900fd00962f58021809e0094013837106360014001877300620dcc09981390072091410480ed1dd6408c4a686590d1e037436a8e7903d2002426e852508c2008487481930b121f446914039800a0dcc09c813300061dcc20e829b059e408c4a1855f0172333c4624031804a0dc4001875d0ece0d6c1ae836f0072091401e88a900a200fc018848500fe3bac2918083008100c63ae835b006200941b8875d0ece0d6c1b7803906ba0914028803f081a43f491b904480832bcc1c78c40807f001401886950d1e4cec73c81e9036100e61ad875d053600c63d0807e804f001409e8b7b26560dcc36d801306be153c02f4025800a3a4c011cda3004334fc2b98d24800b00843b1923b06e61d5c3b08003000a47c40128231047a02a419f8ea9002e49740f780230d2218d455782de804b00843b1923b06e61d5c3d58761000a000c080806f247a008c1fe856a8047207443740218ee600846bf90c3000a1dcc0108e410046009400191f1181e09241d74023800a008c1ee81e70176008404f800303de1ef48f88b3506ee48ec30c87690eba0d7c43780c70492050c00c8437279601fa012c00500460f740f381ef0042027c3b98003021e08dc1188229046a00941b98341015a2104711802703d6167c10f827d0d7e0a0c9bc4027800a033c001402580060014011810f046e47c41ca402387b600846bf8021067e00141a280230006013c04683490f7a070c1ad836f00ea4a5a011c003000a008419f804f06921ef43b98e41066a0d1459a923b001e18643b4875d0ece073c2d183fd00b210cc61580c3012a00942e94021800a000c8f88031004208c411e927f0d2a008c01883d5004300c4002800323e21dcc027803f07ba07bc0f380bb004e3b841b988f30ed21d743b3835f06ba21bc21980c7007249fc02980c1208a17cc0208e2d047e4d9c26b80208083014c93f840d008210da029c48f0c3101060f791f1043a030445e4039800647c411b87f1086203aa013c005007e0f740f380bb03de013c018800323e20dbc02a8101008249fc0298e2d045e00e4349807102861f4c01585bd08ba01e4098802680f347c43498779093901c6092824880a747c434a8022808301541ee81e70176000c8f8823704520d04075879500f100fe027803f00823b84088402186b21a4c03880208083000c00282cd0662) (ReplayFast.packedGroup 6 0xe2c524857719050056028801d0462008400a401d8002000c002832100a21dcc0298015246a1b4c07188ba8033150c243400d8ae60e2c641400b805a03d2001c0030009001e0288a868007002429680050032001400380010f52002c1188bc90ed21d741ae800300c60a8476982eb06560f248718b9480171ea400e8773001a002c0288d790056009c11a8237000e04f45bd8071006700ec9f1402b8016001c028855d008e35e2013c00b00a2001c7498d7880171dcc0039235003a01440138237046a1b4c015813d00162ecc2d085b50dfe1cb45008866801725fc10b841305b2052c2ad917f0092002c0378893104a15fc01f402b86e64f441af852e804f014400380219d2622ea00ec0050ee648d43608008800f00140038019966a08dc0044007800a0064028936b0e66001c00c805126d625dc5444019803229bc00c800700a2008200cc00700020902005c00b1c41001e003801908fa002200cc0511511003623e936b27f9001e004800700a211f445d4007846e11f43d480510352001c0138b9f11a604dc4e4883c800f11f400380510002003409b813f23a620f45a887690eba0d5c015882700d20062006c23708fa1ea402880010ee60dd45c380d70ed21d7422e801d00fa1414034805c800f00340038060801b001c006896f00e5003603a800706be05543ae800106ee01cc4d39207053a01a40ee400780ea0d743ae87a900021dcc003936b240e155c031800d06de04fc3d986c50066482c59c82a08067032406680e4801b000400392070aae07d403a89a706be05541bb829d03b9001e03a835d00a200341b7813f23a60104019812f000d00ce006805100ea474c1ae836f008204fc25f800786ba1a2c003400d80a201d41ae875d0ed2000432384bf16de017c1bb82350ff64b445b780330a12067c20b8e330019017e02f806a806701a4019407586e601d4030c4c100c2002203ac373027e04dc5e487a90ee60054903878b09fa1dac5008106802b014400a407380a222ea025c04b23ee106c01e407189ce1aba02ec0c501a20d3c02e406f8bfa42f42ed8e2680d31724374405d81a2034c48689a5128a283c508871102410106020805d0fa501865de804080bf1024020405d88120c7a02cc3eb2311015614186b680a71e4438085e9123e014c5d985a70cae0f2459683110449014e1fb807680a3000407f404f8bde1ea43c887011d6a4c04148864c80971444109803da7460c4c06d82c5110d00e60e481aa804f08dc1388b9e803b104419d400b998e0ac45d2400580021dcc005801d004e0a6401c932304d61dcc14c9323166a0ccc06582290f5a35fc0f2800101fe001401e86891c46175c29d82ff1ab900fe0278cb8807700fc02f4027807600e41ad8b350452018c770800b199e000400e8ad1046e2f243d68773004e491413581870196037c002804b23e237fc2db86d30ba613bc23892430e1e312c1c580d51a09012e3458112804f00e41ad8ee10016000400e8ad10f5a1dcc02580271bfe0b444d19361009a135c194404b800200748f88444804f00e4770835b0016333c000801d15a22cd411b932b00761a2c05c855b05b2130a003c007116a009c002403b800200ec00e92a5001600e4995835b1dc22b4408a855b02e200148708596807f02ac06487da8077002c3b980390f5a264c1ad8b351dc2107411a8133059d0076005803913260d6c995841d1792077c00e92131b0100760058039132610741ad8bc903be17bc59a823504524cac3d680010ee600ec025805100a600fc002801c80a72d74017855880a3002c01c932b0076012c000868119a20c64994404f98c22de48868d948097007c64340499b7a19546604041846e0182007c5ef056e003a01fc0cb019a1c5200ec01d062e15b200ec7150b5e1232003c2a9000e0a92005c00b000a00044d1400b8016000401c835b166a3b841148235007600fc643801d0286045c78181d3038a174200ed2650eb63b844c9831f00ba00742e885d7094e268c26b403f801600ec01c835b1dc22cd411a8bc90ee6155c0a18117248a0a6401c835b00023b8459a8235001600ec2ab8143022e3c0c5e480db0772491495287ad0ee60094246879f02321aa46ff401d803a0fcc05b81c707a100f615385c300c500ee0008444803300642e993ef0bc500666458018801700041e7800a80631d741d1400b80162f241ad80388017002c53c402197362a22005c00b000200e41ad8ee104d604dc06d802080571da41ab8502804f032c13040038ee6001454e81030196000a005c0810015007e2ac855f0f1e4d8a005ca790302007c1148235040617bc0158669046e1eac0008773004e00e41ad876b006200ac0aa81f5001600ac0aa8810807300041e5400b8f1a16b40db817100161e7c2d440278002007c1148235040600ac1e5835b004e00c600280c90041009e000801f045208dc11a83cb06b61eac05187730cd2080c2f7876b0f1e1a2c031802b054e0084012c0db01920d3a010c18d1e05007e0008b35079500669f583f88017002c0ed40138eba1da41fe400f88a23962006c5ef0d79002e005800d0cb64c9c10d400d83fe37f42c38ddc8017002c32d83e2801707fc709400596ee482c024837680070bbc17b86c50845000600180010ff2002c1ee400380020ddc96d83dd00023ac41bb4001800a))) (q (ReplayFast.packedGroup 6 0xc6c44985f907f63a8c013802d029a00345f18a2f146a16049538bdc801b01140008be70dba1c8c2ed89510a8a0ad49d285790b1e36ec006887506aa23942108c2510b2139444e87c90031009e8f88b9b05b9003e007802d23e22e6c1c28210802b0e6c05a400f801600cc32c839b070a259c4b58acb254a1a1c62680091896315488186dd0bb61e1447188e511ce225444e87dd1d4618ac316872506d208641108421004e231c3e6881a801700cc04887a10eb61d5c3ac800f002a238c1c2800b085206ca005c3850eda370c624857b1882475c2a38b490c4a002c6254015801e00cc04889a7070a31548818c4c801f00d43d0878f005a1d643d3853b0122269c0008033176e2fbc5f386dd071e053455b803b17ca00f40078015110216645f04015845608e400087a10eb2340c4d38bef01222f9c36e87570eda22e40148a350a36207c5bb80ab01620c6c393801503da10a459840298afa16045f1842917b9003e84586150c261c3c36690b9093e00a4007403d806a000410b86130d9a262201dc001176e0e3c55b89a717de02445f386dd0cb6306c44988b91d461c9410b831b0552305c54e80bd05de2cea01ac035032d00e65f793a70ad100d60018035084a2b2a01ac38b00061094573403380662fac001800116060e846714033870a3142016c033005a2f7a019c385188900be3448016805b000c57b800119b20e24622402b95b20e14562402785fa09948884021836206b408b8c6e803b009c50a401b87562062008c147002100663c28ed10c590046594839b1851003e88d816920f900362c784aa801722540868d7509f1001e2508ae8800b0004002865d0cd6001c1cf801a800b0704002800b145e0cdc24b400b806615c40a04005838217d424b8005128e00d2002c033000a0e7c2bd803e800b070400280070ee24c3c26881b9092e3b2c0f18a9907a5001e2fa8034800b070400281ed03b214ec003804f26ea00345fe803c800f070400281d90a7628bc18d801905f6002c16d88f6800b070400781e303d2125c1b18049000a1b240218345005a09b40058b8913ea161400380470daa00ec39b4007838217d40ef8064800b0704007836305f6004402481e303d20014005801d25f6015c2f48006803b070400783630022078c0f480050d861d4402040058d861d44002883280230bec02483ff00224aa400540118bea0022007c1c10022007400783fb0016012447b88d1112a17fc010836b05b9008602a82dc803b0efc03d80508023003c1fd801100160ffc024934e802307040ef807b001e0fec3d483dd07820f0c24b83ff009200e4017851b122e014c240804d00221eca007c01d03820084361860300a2002c17d800f00920ef45c492fb0daa015c2f48007207a00ac9294057873e4eaa007c2fb03820084361860300a2002c30c8057001e04a464f400f801e1ddc0248b890f3a4bec36a88d1137e01542f493aa80af0c441618aad111d0146361875100a10086010801d9d960072010c02100160bec024877711ee233c8e78f0707fd00860e087990072157c0298a9d02e1007600e8579004101561c3810d06390046008848f0ea5014e1df83c312f500e6667803880a30efc1e1897b013a001422540438d921d42016c7570575001e02186c3207a1ad415e8006803307042fa8051120e1b0c01685a50b4e112c065809d099a49bc197801900ae114420c405182f600b42d285a726420274225404f83da4dd426586c9120e4de4390809d00cd00c664a8b308037006c0188ab6801b003424b40058d8600146cf404d873e4d02006c6c9099600349bc404b946216045dd40498f320b92023c6c31d960ef41dd8b890daa01b49bc84c710ae1f5435c40418c3203043ea903c804300841c38d98807f0e4c5dc403d95b60e742a0403b8d7e036c188805480670e7c9a140318d7e2f9c33f826e805f0d0c1988a0501c100361df8d9d001a3b2a016c9070a6100ae04d805a804f0584511402583da23d2010cd97177500761d393c3157900569d28be2802715dc5df400d83ce05b2005c39f2659001e22780e0800b1c2438380e080071dcc001800706b60014005863f13261074003835b000a002c0068bc9000e0d6c3b980030c7e1e444c987ad009617a408c80f480171dcc00387ad000600143c8835b001a264c00583d70ed604cc09e805909e22f2400a80070026077a00ac00706b6000c3b9804f1669004e3b9800706b6000c3c887ad130200b41e38993080648d41e28015046e013c0094015966a001a009d3a30da606942a184848017003400180050f22001c1ad87ad0ee6002c260841b242e1dac2f48bc90079002e3b98003000e264c1ad8005001a04fc09b800b04290036770800780064a94003805101e6001c028800d027a2a1a003c005000e000c02880010ee613844bb8c2f002a0262006c051000e000c00e800d0026056420e83730abe00c2009c01d00a20474006c647000a1ea40038003000213845d98c2f1402073c01281cb001a0d7c00984310c6a19243f882a2801b000c3b98375045208d4006401d9dba191c002800700a225dc54385f1096601c436d8032802b013491a400d824e00ba003c003254a014400680f3001a056c003800d802a00742f8805100020034680857319e9003600a801d0be20004028800d0701007600080510dca) (q (ReplayFast.packedGroup 5 0xe4c005800924c200343448197031600bc9b1878b0f1e003c2dc800717d2004c00a801117dd00566028c0b167e00a45e74013805e077c35d8eca8023003c00283930016002400693630eea163c0098011001a00141c2839300160024344801b24c222142cc8c108027003c0028385032e0e4c0058009001a001c5f4802f0b721db42be8b3b146a00a44f18bcc802323a43dd400d800a0e14006400f800a0e1400780b30726002c5f18011002a155c55c85731575003e00b8005072600740054005801e0014009801d8d120022007c00f176d00563d380090d12006400080a1003a00cc3d386890029007638c8008800f1a24003401b8a7600141c987a70015006600d8001017d00466f9859500220e3c5da401187421652005c4450022000400540118006004200bc017070a0012003c7a10eb202440038345031600dc3378105003e135200bc017000e2f8a00bc003000a001c1c5838f00022bb2002c005000e3122009c0b31595001600380230afa15c400280131b261e843ab8ec10011004e2b88c82800b1e641cf8445002e001439f84e3177d00460078bec8017125c49f84970055001e0058011002e00640038003003a0e7c009401d80220064629400780320044003849710262b62003c001000d00660088007070a0e4c1c7801900022b1200cc01107260e140018bec802f06bc524839f074e28c40018a188023002c0088a3f000e02442148011001600040a28009003202cc00b8acb16920d140c5824b153a024c6204011801610a40038001070a160a003c00b088a10a40088003003a0e2c1c78006803b0044001802d07420b1a008c011058e0e5c0254011870a0e2c519858117a5002e01a800b03da241c008928f03a61fcc0044011802228bc185890703da002c085883303d6038411184dd0396029426b4011945e0c2c48381ed0016146c289815f1d1a03640e981cb251e06b401290e108fe00744a987b28017002c26480088017002c008401b849e2b9a008c445145e4a3c00885a50b150046222925f251e000429d859f0ab61dc40048a2f0f5a0d142208d7f0021002e3b689a70aaa1e9c21493610c32318c3d08027145e07b400087ad004200240c58ec11b164a54209800b010e006a010ca9d0041007e9309363190e1a240c5875b003e482c46a8268805b28642c08ace8053177c370808e804f1e343ca855a803304b452e812b17b9002e018824280130024005800f873e0e14629400b801200d40008bb707262fb2004c0350002003c00492a50019002601a8001001e002c0198009001b02cc55b400980021964343800917ca000401c8be70dba2edc60d88b90e4a) (ReplayFast.packedGroup 0 0x8003003100061c7800500021092002c39b176d000e0018005070a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37048 : (runProg 6 (evenMask 217) (s37048,get4 s37048 0) p37048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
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
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h64 h76 h91 h94 h95 h100 h109 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s37048 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3415,Z6887,(R u1 Z6 1)⟩,⟨(R u1 Z823 1),Z4688,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1734 u36 36),Z5381,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2587,(R Z5833 u109 109),Z2587,Z2587⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3716,Z7107,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z985 28),(R Z5029 u109 109),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1969,(R (R Z5485 u91 91) u109 109),Z1969,Z1969⟩,⟨Z2701,Z6168,Z2701,Z2701⟩⟩,⟨⟨(R u71 Z365 71),Z4088,Z7326,(R u71 Z365 71)⟩,⟨(R u7 Z1141 7),(R (R Z5134 u36 36) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2177,(R Z5630 u109 109),Z2177,Z2177⟩,⟨Z2862,Z6520,Z2862,Z2862⟩⟩,⟨⟨Z620,(R Z4356 u91 91),Z7669,Z620⟩,⟨(R u28 Z1395 28),Z5274,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5725 u109 109),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨(R u57 Z3030 57),Z6776,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3506,Z6906,(R u65 Z27 65)⟩,⟨Z884,Z4911,Z884,Z884⟩,⟨Z1779,Z5400,Z1779,Z1779⟩,⟨Z2623,Z5858,Z2623,Z2623⟩⟩,⟨⟨Z290,Z3795,Z7195,Z290⟩,⟨(R Z1017 u92 92),Z5062,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1997 7),(R Z5506 u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6240,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),Z4168,Z7423,(R u65 Z428 65)⟩,⟨Z1203,(R Z5170 u109 109),Z1203,Z1203⟩,⟨Z2223,(R (R Z5663 u36 36) u100 100),Z2223,Z2223⟩,⟨Z2897,Z6672,Z2897,Z2897⟩⟩,⟨⟨Z679,Z4460,Z7808,Z679⟩,⟨(R u28 (R u12 Z1411 12) 28),Z5298,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨Z2433,(R Z5761 u109 109),Z2433,Z2433⟩,⟨(R (R Z3119 u92 92) u128 128),Z6801,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3563,Z6978,(R u1 Z43 1)⟩,⟨Z911,(R Z4955 u91 91),Z911,Z911⟩,⟨Z1879,(R (R (R Z5443 u36 36) u91 91) u100 100),Z1879,Z1879⟩,⟨Z2652,Z5988,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z316 7),Z3830,Z7223,(R u7 Z316 7)⟩,⟨Z1064,Z5083,Z1064,Z1064⟩,⟨Z2054,Z5549,Z2054,Z2054⟩,⟨(R u126 Z2803 126),Z6328,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z487 u76 76),Z4244,Z7510,(R Z487 u76 76)⟩,⟨Z1224,(R Z5200 u109 109),Z1224,Z1224⟩,⟨(R u12 Z2246 12),(R (R (R Z5681 u36 36) u100 100) u109 109),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z2926 u128 128),Z6731,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4500 u36 36) u100 100),Z7850,(R u71 Z733 71)⟩,⟨(R u95 Z1588 95),(R Z5320 u91 91),(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨(R u46 Z2469 46),Z5786,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨(R u95 Z3255 95),Z6823,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3642,Z7045,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z969 u91 91),(R (R (R Z4994 u36 36) u100 100) u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1924,(R Z5462 u91 91),Z1924,Z1924⟩,⟨Z2671,Z6052,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z333 71),Z3881,Z7279,(R u71 Z333 71)⟩,⟨Z1108,Z5110,Z1108,Z1108⟩,⟨(R u57 Z2089 57),(R (R Z5593 u36 36) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2836,Z6428,Z2836,Z2836⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z4288,Z7587,(R u28 (R u12 Z552 12) 28)⟩,⟨(R u121 Z1279 121),Z5237,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2296 46),(R (R Z5699 u36 36) u100 100),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨(R u121 Z2959 121),Z6751,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z782,Z4582,Z782,Z782⟩,⟨(R u1 Z1663 1),(R (R (R Z5355 u36 36) u100 100) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),Z5815,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3351,Z6869,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3443,Z6893,(R u1 Z14 1)⟩,⟨(R u65 Z847 65),Z4704,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1746,Z5387,Z1746,Z1746⟩,⟨Z2598,(R Z5837 u109 109),Z2598,Z2598⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3754,Z7158,(R u71 (R u65 Z232 65) 71)⟩,⟨Z989,(R Z5035 u109 109),Z989,Z989⟩,⟨(R Z1975 u110 110),(R Z5489 u91 91),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2710,Z6180,Z2710,Z2710⟩⟩,⟨⟨(R u71 Z369 71),Z4108,Z7371,(R u71 Z369 71)⟩,⟨(R u71 Z1161 71),Z5138,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2187 u110 110),Z5648,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z2866,Z6620,Z2866,Z2866⟩⟩,⟨⟨Z631,(R Z4368 u91 91),Z7706,Z631⟩,⟨(R u28 Z1399 28),Z5279,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2404,(R Z5731 u109 109),Z2404,Z2404⟩,⟨(R u57 Z3034 57),Z6786,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3522,Z6913,(R u65 Z31 65)⟩,⟨Z892,Z4926,Z892,Z892⟩,⟨(R Z1790 u36 36),Z5406,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2632,Z5865,Z2632,Z2632⟩⟩,⟨⟨Z295,Z3803,Z7199,Z295⟩,⟨(R Z1022 u92 92),Z5068,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u71 Z2013 71),(R (R Z5521 u36 36) u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2752,Z6264,Z2752,Z2752⟩⟩,⟨⟨Z440,Z4174,Z7464,Z440⟩,⟨Z1207,Z5181,Z1207,Z1207⟩,⟨Z2233,(R (R Z5667 u36 36) u100 100),Z2233,Z2233⟩,⟨(R (R Z2904 u54 54) u64 64),Z6704,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4472 u36 36) u100 100),Z7819,(R Z699 u94 94)⟩,⟨(R u28 Z1416 28),Z5303,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨Z2444,(R Z5765 u109 109),Z2444,Z2444⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6806,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3583,Z6990,(R u65 Z63 65)⟩,⟨Z916,(R Z4964 u91 91),Z916,Z916⟩,⟨Z1895,(R (R (R Z5447 u36 36) u91 91) u100 100),Z1895,Z1895⟩,⟨Z2658,Z6008,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z320 71),Z3837,Z7242,(R u71 Z320 71)⟩,⟨Z1074,(R Z5089 u91 91),Z1074,Z1074⟩,⟨Z2064,Z5577,Z2064,Z2064⟩,⟨(R u126 Z2812 126),Z6352,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z492 u76 76),Z4252,Z7542,(R Z492 u76 76)⟩,⟨Z1228,(R (R (R Z5210 u36 36) u91 91) u100 100),Z1228,Z1228⟩,⟨Z2254,(R (R (R Z5685 u36 36) u100 100) u109 109),Z2254,Z2254⟩,⟨(R u57 Z2946 57),Z6736,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4508 u36 36) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u95 (R Z1600 u91 91) 95),(R Z5325 u91 91),(R u95 (R Z1600 u91 91) 95),(R u95 (R Z1600 u91 91) 95)⟩,⟨Z2487,(R Z5790 u109 109),Z2487,Z2487⟩,⟨Z3317,Z6835,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3649,Z7049,(R u71 (R u65 Z127 65) 71)⟩,⟨Z973,(R (R Z4998 u36 36) u100 100),Z973,Z973⟩,⟨Z1931,(R Z5467 u91 91),Z1931,Z1931⟩,⟨Z2679,Z6080,Z2679,Z2679⟩⟩,⟨⟨(R u7 Z337 7),Z3885,Z7286,(R u7 Z337 7)⟩,⟨Z1115,Z5117,Z1115,Z1115⟩,⟨(R u121 Z2117 121),Z5601,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2848,Z6448,Z2848,Z2848⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R (R (R Z4322 u36 36) u91 91) u100 100),Z7620,(R u28 (R u12 Z558 12) 28)⟩,⟨(R u28 Z1290 28),(R (R Z5249 u36 36) u100 100),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u46 Z2304 46),(R (R Z5703 u36 36) u100 100),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u121 Z2963 121),Z6757,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z798,Z4616,Z798,Z798⟩,⟨(R u65 Z1692 65),(R (R Z5359 u36 36) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2544 121),(R Z5820 u109 109),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3359,Z6873,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3470,Z6897,(R u65 Z19 65)⟩,⟨(R u65 Z854 65),Z4724,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1758,(R Z5392 u109 109),Z1758,Z1758⟩,⟨Z2607,Z5845,Z2607,Z2607⟩⟩,⟨⟨Z264,Z3763,Z7174,Z264⟩,⟨Z1000,Z5050,Z1000,Z1000⟩,⟨(R u7 Z1984 7),(R Z5493 u91 91),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2716 u100 100),Z6208,(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨(R u1 Z392 1),Z4123,Z7392,(R u1 Z392 1)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5149 u109 109),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2198,(R (R (R Z5655 u36 36) u100 100) u109 109),Z2198,Z2198⟩,⟨Z2874,Z6638,Z2874,Z2874⟩⟩,⟨⟨(R Z650 u109 109),Z4408,Z7719,(R Z650 u109 109)⟩,⟨(R u28 Z1403 28),(R Z5287 u109 109),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2411,Z5736,Z2411,Z2411⟩,⟨(R u121 Z3055 121),Z6791,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩,⟨⟨⟨Z35,Z3531,Z6933,Z35⟩,⟨Z901,(R Z4937 u91 91),Z901,Z901⟩,⟨Z1805,(R Z5430 u91 91),Z1805,Z1805⟩,⟨Z2642,Z5962,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z302 7),Z3821,Z7204,(R u7 Z302 7)⟩,⟨Z1032,Z5072,Z1032,Z1032⟩,⟨(R u71 Z2021 71),(R (R Z5530 u36 36) u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2761,Z6276,Z2761,Z2761⟩⟩,⟨⟨Z465,(R (R Z4208 u36 36) u100 100),Z7484,Z465⟩,⟨Z1213,Z5189,Z1213,Z1213⟩,⟨Z2237,(R (R Z5671 u36 36) u100 100),Z2237,Z2237⟩,⟨Z2910,Z6716,Z2910,Z2910⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R Z4484 u36 36) u100 100) u109 109),Z7831,(R (R Z704 u94 94) u110 110)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5309,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R Z2450 u109 109),Z5769,(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨(R u126 Z3204 126),Z6813,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3596,Z7032,(R u65 Z67 65)⟩,⟨Z941,(R (R Z4979 u36 36) u100 100),Z941,Z941⟩,⟨Z1903,(R (R (R Z5451 u36 36) u91 91) u100 100),Z1903,Z1903⟩,⟨Z2662,Z6024,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z325 71),Z3859,Z7267,(R u71 Z325 71)⟩,⟨Z1079,(R (R Z5094 u91 91) u109 109),Z1079,Z1079⟩,⟨Z2076,Z5583,Z2076,Z2076⟩,⟨(R u126 Z2818 126),Z6380,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4267 u36 36) u100 100),Z7561,(R (R Z540 u76 76) u91 91)⟩,⟨Z1233,(R Z5216 u91 91),Z1233,Z1233⟩,⟨Z2269,(R (R Z5689 u36 36) u100 100),Z2269,Z2269⟩,⟨(R u121 Z2951 121),Z6742,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4524 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u95 (R Z1604 u91 91) 95),(R (R Z5340 u36 36) u100 100),(R u95 (R Z1604 u91 91) 95),(R u95 (R Z1604 u91 91) 95)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5794 u109 109),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3321,Z6857,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3665,Z7055,(R (R Z189 u76 76) u100 100)⟩,⟨Z977,(R Z5004 u109 109),Z977,Z977⟩,⟨Z1953,(R Z5472 u91 91),Z1953,Z1953⟩,⟨(R Z2690 u36 36),Z6104,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u7 Z341 7),Z4056,Z7290,(R u7 Z341 7)⟩,⟨(R Z1124 u94 94),Z5125,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2131 u109 109),Z5610,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2853,Z6476,Z2853,Z2853⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R Z4334 u91 91),Z7627,(R u28 (R u12 Z565 12) 28)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5254 u36 36) u100 100),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5707 u36 36) u100 100),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6761,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z805 u76 76),(R Z4633 u109 109),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1700 65),Z5363,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2551 121),(R Z5825 u109 109),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3378,Z6878,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,Z6901,(R u65 Z23 65)⟩,⟨Z873,(R Z4906 u91 91),Z873,Z873⟩,⟨(R Z1762 u100 100),(R Z5396 u109 109),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2612,Z5850,Z2612,Z2612⟩⟩,⟨⟨Z270,Z3780,Z7185,Z270⟩,⟨Z1008,Z5057,Z1008,Z1008⟩,⟨(R u7 Z1992 7),(R Z5502 u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2735,Z6224,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z421 65),(R Z4130 u91 91),Z7405,(R u65 Z421 65)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5163,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2217,(R (R Z5659 u36 36) u100 100),Z2217,Z2217⟩,⟨Z2878,Z6652,Z2878,Z2878⟩⟩,⟨⟨Z654,(R (R Z4424 u36 36) u100 100),Z7728,Z654⟩,⟨(R u28 Z1407 28),(R Z5291 u109 109),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2425,Z5754,Z2425,Z2425⟩,⟨Z3071,Z6795,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3547,Z6955,(R u1 Z39 1)⟩,⟨Z906,(R Z4944 u109 109),Z906,Z906⟩,⟨(R Z1815 u100 100),(R (R Z5435 u91 91) u109 109),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2647,Z5972,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z309 7),Z3826,Z7214,(R u7 Z309 7)⟩,⟨Z1047,Z5078,Z1047,Z1047⟩,⟨Z2030,Z5540,Z2030,Z2030⟩,⟨Z2769,Z6300,Z2769,Z2769⟩⟩,⟨⟨Z483,(R Z4222 u109 109),Z7499,Z483⟩,⟨Z1220,Z5194,Z1220,Z1220⟩,⟨Z2241,(R (R Z5675 u36 36) u100 100),Z2241,Z2241⟩,⟨Z2917,Z6720,Z2917,Z2917⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4494 u36 36) u100 100),Z7844,(R u7 Z714 7)⟩,⟨(R Z1498 u94 94),(R Z5316 u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2454,Z5773,Z2454,Z2454⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z6817,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,Z7039,(R u65 Z71 65)⟩,⟨(R Z964 u91 91),Z4989,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1920,(R (R Z5456 u91 91) u109 109),Z1920,Z1920⟩,⟨Z2666,Z6036,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z329 71),Z3866,Z7273,(R u71 Z329 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5100 u91 91),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2081 u100 100),(R (R Z5589 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2827,Z6408,Z2827,Z2827⟩⟩,⟨⟨(R u12 Z547 12),Z4278,Z7576,(R u12 Z547 12)⟩,⟨(R u57 Z1248 57),(R Z5227 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z5693 u36 36) u100 100),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u121 Z2955 121),Z6747,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z769 12),Z4548,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),Z5350,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨Z2507,Z5806,Z2507,Z2507⟩,⟨Z3328,Z6863,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3690,Z7076,(R (R Z193 u76 76) u100 100)⟩,⟨(R u28 Z981 28),(R Z5013 u109 109),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1960,(R (R Z5481 u91 91) u109 109),Z1960,Z1960⟩,⟨Z2694,Z6128,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4074 u36 36) u100 100),Z7294,(R u71 Z361 71)⟩,⟨Z1129,(R (R (R Z5130 u36 36) u100 100) u109 109),Z1129,Z1129⟩,⟨(R Z2160 u58 58),(R Z5625 u109 109),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2857,Z6504,Z2857,Z2857⟩⟩,⟨⟨Z603,(R Z4344 u91 91),Z7639,Z603⟩,⟨(R u28 Z1343 28),Z5266,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5715,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨(R u57 Z3020 57),Z6766,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z810 u76 76),(R Z4646 u109 109),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1706,(R Z5374 u109 109),Z1706,Z1706⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5829 u109 109),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3385,Z6883,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3425,Z6888,(R u1 Z7 1)⟩,⟨(R u65 Z840 65),Z4693,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1735 u36 36),Z5383,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2589,(R Z5834 u109 109),Z2589,Z2589⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3718,Z7112,(R u7 (R u1 Z207 1) 7)⟩,⟨Z986,(R Z5031 u109 109),Z986,Z986⟩,⟨(R Z1971 u110 110),(R (R Z5486 u91 91) u109 109),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2703,Z6172,Z2703,Z2703⟩⟩,⟨⟨(R u71 Z366 71),(R Z4092 u109 109),Z7329,(R u71 Z366 71)⟩,⟨(R u7 Z1145 7),(R (R Z5135 u36 36) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2183 u110 110),(R Z5631 u109 109),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z2863,Z6524,Z2863,Z2863⟩⟩,⟨⟨Z621,(R Z4360 u91 91),Z7673,Z621⟩,⟨(R u28 Z1396 28),Z5275,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5727 u109 109),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨(R u57 Z3031 57),Z6779,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3517,Z6909,(R u65 Z28 65)⟩,⟨Z885,(R Z4913 u109 109),Z885,Z885⟩,⟨(R Z1787 u36 36),Z5401,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2625,Z5859,Z2625,Z2625⟩⟩,⟨⟨Z291,Z3799,Z7196,Z291⟩,⟨(R Z1018 u92 92),Z5063,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u71 Z2007 71),(R Z5507 u91 91),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2746,Z6244,Z2746,Z2746⟩⟩,⟨⟨(R u65 Z430 65),Z4170,Z7428,(R u65 Z430 65)⟩,⟨Z1204,(R Z5171 u109 109),Z1204,Z1204⟩,⟨Z2224,(R (R (R Z5664 u36 36) u100 100) u109 109),Z2224,Z2224⟩,⟨(R (R Z2899 u54 54) u64 64),Z6680,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z680,Z4462,Z7812,Z680⟩,⟨(R u28 Z1412 28),Z5299,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2434,(R Z5762 u109 109),Z2434,Z2434⟩,⟨(R (R Z3120 u92 92) u128 128),Z6803,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3564,Z6980,(R u1 Z44 1)⟩,⟨Z912,(R Z4956 u91 91),Z912,Z912⟩,⟨Z1885,(R (R (R Z5444 u36 36) u91 91) u100 100),Z1885,Z1885⟩,⟨Z2655,Z6000,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z317 7),Z3832,Z7224,(R u7 Z317 7)⟩,⟨Z1070,Z5084,Z1070,Z1070⟩,⟨(R Z2055 u36 36),(R Z5559 u109 109),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 Z2806 126),Z6332,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R Z488 u76 76),Z4246,Z7516,(R Z488 u76 76)⟩,⟨Z1225,Z5201,Z1225,Z1225⟩,⟨Z2248,(R (R (R Z5682 u36 36) u100 100) u109 109),Z2248,Z2248⟩,⟨(R Z2928 u128 128),Z6732,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4502 u36 36) u100 100),Z7851,(R u71 Z736 71)⟩,⟨(R u95 Z1589 95),(R Z5321 u91 91),(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨Z2472,Z5787,Z2472,Z2472⟩,⟨(R u95 Z3256 95),Z6824,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3644,Z7046,(R u71 (R u65 Z115 65) 71)⟩,⟨Z970,(R (R Z4995 u36 36) u100 100),Z970,Z970⟩,⟨Z1925,(R Z5464 u91 91),Z1925,Z1925⟩,⟨Z2673,Z6056,Z2673,Z2673⟩⟩,⟨⟨Z334,Z3882,Z7280,Z334⟩,⟨Z1109,Z5112,Z1109,Z1109⟩,⟨(R u57 Z2095 57),(R (R Z5595 u36 36) u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2837,Z6432,Z2837,Z2837⟩⟩,⟨⟨(R u12 Z553 12),Z4306,Z7609,(R u12 Z553 12)⟩,⟨(R u121 Z1280 121),(R Z5239 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2297 46),(R (R Z5700 u36 36) u100 100),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R u121 Z2960 121),Z6752,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z787,(R Z4590 u109 109),Z787,Z787⟩,⟨(R u1 Z1666 1),(R (R Z5356 u36 36) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2538 121),(R Z5817 u109 109),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3352,Z6870,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3445,Z6894,(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z4709,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1755,Z5389,Z1755,Z1755⟩,⟨Z2599,Z5841,Z2599,Z2599⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3756,Z7159,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z990 28),Z5040,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z1976 u110 110),(R Z5490 u91 91),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2713 u100 100),Z6184,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u71 Z370 71),Z4112,Z7379,(R u71 Z370 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5140 u109 109),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R Z2188 u110 110),Z5649,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z2868,Z6628,Z2868,Z2868⟩⟩,⟨⟨Z646,(R (R Z4376 u36 36) u100 100),Z7712,Z646⟩,⟨(R u28 (R u12 Z1400 12) 28),Z5283,(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨Z2405,Z5733,Z2405,Z2405⟩,⟨(R u121 Z3045 121),Z6787,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3524,Z6919,(R u65 Z32 65)⟩,⟨Z894,Z4928,Z894,Z894⟩,⟨Z1791,Z5414,Z1791,Z1791⟩,⟨Z2634,Z5870,Z2634,Z2634⟩⟩,⟨⟨Z296,Z3805,Z7200,Z296⟩,⟨Z1023,Z5069,Z1023,Z1023⟩,⟨(R u71 Z2016 71),(R (R Z5522 u36 36) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2755,Z6268,Z2755,Z2755⟩⟩,⟨⟨(R u12 Z452 12),Z4176,Z7465,(R u12 Z452 12)⟩,⟨Z1209,Z5184,Z1209,Z1209⟩,⟨Z2234,(R (R Z5668 u36 36) u100 100),Z2234,Z2234⟩,⟨Z2905,Z6708,Z2905,Z2905⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4474 u36 36) u100 100),Z7822,(R (R Z701 u94 94) u110 110)⟩,⟨Z1447,Z5304,Z1447,Z1447⟩,⟨Z2446,(R Z5766 u109 109),Z2446,Z2446⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6807,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,Z7022,(R u65 Z64 65)⟩,⟨Z917,(R Z4971 u109 109),Z917,Z917⟩,⟨Z1897,(R (R (R Z5448 u36 36) u91 91) u100 100),Z1897,Z1897⟩,⟨Z2659,Z6012,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z321 71),Z3841,Z7243,(R u71 Z321 71)⟩,⟨Z1075,(R (R (R Z5090 u36 36) u91 91) u100 100),Z1075,Z1075⟩,⟨Z2070,Z5578,Z2070,Z2070⟩,⟨(R u126 Z2813 126),Z6356,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z493,(R Z4254 u91 91),Z7548,Z493⟩,⟨Z1229,(R Z5212 u91 91),Z1229,Z1229⟩,⟨(R u12 Z2255 12),(R (R (R Z5686 u36 36) u100 100) u109 109),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6737,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z4510 u36 36) u100 100),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u95 (R Z1601 u91 91) 95),(R Z5326 u91 91),(R u95 (R Z1601 u91 91) 95),(R u95 (R Z1601 u91 91) 95)⟩,⟨Z2489,(R Z5791 u109 109),Z2489,Z2489⟩,⟨Z3318,Z6836,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3651,Z7050,Z141⟩,⟨Z974,(R (R Z4999 u36 36) u100 100),Z974,Z974⟩,⟨(R u46 Z1933 46),(R Z5469 u91 91),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2681,Z6084,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z338 7),Z3886,Z7287,(R u7 Z338 7)⟩,⟨Z1118,(R Z5119 u109 109),Z1118,Z1118⟩,⟨(R u121 Z2119 121),Z5606,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2850,Z6452,Z2850,Z2850⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R (R (R Z4323 u36 36) u91 91) u100 100),Z7621,(R u28 (R u12 Z560 12) 28)⟩,⟨(R u28 Z1302 28),(R (R (R Z5250 u36 36) u100 100) u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2308,(R (R Z5704 u36 36) u100 100),Z2308,Z2308⟩,⟨(R u121 Z2964 121),Z6758,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z799,Z4618,Z799,Z799⟩,⟨(R u65 Z1694 65),(R (R Z5360 u36 36) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),(R Z5821 u109 109),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3372,Z6874,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3472,Z6898,(R u65 Z20 65)⟩,⟨(R u65 Z856 65),Z4732,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1759 u100 100),(R Z5393 u109 109),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2608,Z5846,Z2608,Z2608⟩⟩,⟨⟨Z267,Z3775,Z7176,Z267⟩,⟨Z1002,Z5051,Z1002,Z1002⟩,⟨(R u7 Z1986 7),(R Z5494 u91 91),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2717 u100 100),Z6210,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R u1 Z398 1),Z4124,Z7393,(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),Z5150,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,(R (R Z5656 u36 36) u100 100),Z2207,Z2207⟩,⟨Z2875,Z6640,Z2875,Z2875⟩⟩,⟨⟨(R Z651 u109 109),Z4412,Z7720,(R Z651 u109 109)⟩,⟨(R u28 (R u12 Z1404 12) 28),(R Z5288 u109 109),(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨Z2413,Z5737,Z2413,Z2413⟩,⟨(R u121 Z3056 121),Z6792,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3534,Z6934,(R u1 Z36 1)⟩,⟨Z903,Z4939,Z903,Z903⟩,⟨Z1808,(R (R (R Z5431 u36 36) u91 91) u100 100),Z1808,Z1808⟩,⟨Z2644,Z5964,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z304 7),Z3823,Z7209,(R u7 Z304 7)⟩,⟨Z1038,(R Z5073 u91 91),Z1038,Z1038⟩,⟨(R u71 Z2022 71),(R (R Z5531 u36 36) u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2764,Z6284,Z2764,Z2764⟩⟩,⟨⟨Z472,Z4216,Z7489,Z472⟩,⟨Z1215,Z5190,Z1215,Z1215⟩,⟨Z2238,(R (R (R Z5672 u36 36) u100 100) u109 109),Z2238,Z2238⟩,⟨Z2911,Z6717,Z2911,Z2911⟩⟩,⟨⟨Z705,(R (R Z4486 u36 36) u100 100),Z7832,Z705⟩,⟨(R u95 Z1484 95),Z5311,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R Z2451 u109 109),Z5770,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6814,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,Z7036,(R u65 Z68 65)⟩,⟨Z943,Z4981,Z943,Z943⟩,⟨Z1909,(R (R (R Z5452 u36 36) u91 91) u100 100),Z1909,Z1909⟩,⟨Z2663,Z6028,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z326 71),Z3860,Z7268,(R u71 Z326 71)⟩,⟨Z1082,(R Z5095 u91 91),Z1082,Z1082⟩,⟨(R Z2077 u100 100),Z5585,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2821,Z6392,Z2821,Z2821⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4268 u36 36) u100 100),Z7567,(R Z541 u76 76)⟩,⟨Z1235,(R Z5217 u91 91),Z1235,Z1235⟩,⟨Z2271,(R (R Z5690 u36 36) u100 100),Z2271,Z2271⟩,⟨(R u121 Z2952 121),Z6743,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z4526,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u95 (R Z1605 u91 91) 95),Z5342,(R u95 (R Z1605 u91 91) 95),(R u95 (R Z1605 u91 91) 95)⟩,⟨(R (R Z2504 u110 110) u128 128),Z5796,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3322,Z6858,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3666,Z7056,(R Z190 u100 100)⟩,⟨(R u28 Z978 28),Z5005,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1954,(R (R Z5473 u91 91) u109 109),Z1954,Z1954⟩,⟨(R Z2691 u36 36),Z6108,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u7 Z342 7),Z4060,Z7291,(R u7 Z342 7)⟩,⟨(R Z1126 u94 94),(R (R Z5127 u36 36) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2136,Z5613,Z2136,Z2136⟩,⟨Z2854,Z6484,Z2854,Z2854⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R Z4336 u91 91),Z7631,(R u28 (R u12 Z566 12) 28)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5256 u36 36) u100 100),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5710,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6762,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z806 u76 76),(R Z4636 u109 109),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1701 65),(R Z5365 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2556,(R Z5826 u109 109),Z2556,Z2556⟩,⟨Z3380,Z6879,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,Z6902,(R u65 Z24 65)⟩,⟨Z877,Z4908,Z877,Z877⟩,⟨Z1763,Z5397,Z1763,Z1763⟩,⟨Z2613,Z5851,Z2613,Z2613⟩⟩,⟨⟨Z287,Z3783,Z7189,Z287⟩,⟨Z1009,(R Z5058 u91 91),Z1009,Z1009⟩,⟨(R u7 Z1993 7),(R Z5503 u91 91),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6228,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4132 u91 91),Z7410,(R u65 Z422 65)⟩,⟨Z1182,(R Z5167 u109 109),Z1182,Z1182⟩,⟨Z2220,(R (R Z5660 u36 36) u100 100),Z2220,Z2220⟩,⟨Z2884,Z6656,Z2884,Z2884⟩⟩,⟨⟨Z657,Z4430,Z7729,Z657⟩,⟨(R u28 (R u12 Z1408 12) 28),Z5292,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨Z2426,Z5757,Z2426,Z2426⟩,⟨(R u28 Z3091 28),Z6798,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3548,Z6957,(R u1 Z40 1)⟩,⟨Z907,Z4945,Z907,Z907⟩,⟨(R Z1816 u100 100),(R Z5436 u91 91),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2648,Z5976,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z312 7),Z3827,Z7216,(R u7 Z312 7)⟩,⟨Z1049,(R Z5080 u109 109),Z1049,Z1049⟩,⟨Z2044,Z5541,Z2044,Z2044⟩,⟨Z2770,Z6304,Z2770,Z2770⟩⟩,⟨⟨Z484,(R Z4224 u109 109),Z7500,Z484⟩,⟨Z1221,(R (R Z5196 u36 36) u100 100),Z1221,Z1221⟩,⟨Z2242,(R (R Z5678 u36 36) u100 100),Z2242,Z2242⟩,⟨Z2920,Z6723,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4495 u36 36) u100 100),Z7845,(R u7 Z716 7)⟩,⟨(R u95 Z1581 95),(R Z5317 u91 91),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u46 Z2456 46),Z5780,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z6818,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3633,Z7040,(R u7 (R u1 Z89 1) 7)⟩,⟨Z966,(R (R Z4991 u36 36) u100 100),Z966,Z966⟩,⟨(R Z1921 u109 109),(R Z5457 u91 91),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z2667,Z6040,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z330 71),Z3868,Z7274,(R u71 Z330 71)⟩,⟨Z1103,(R Z5101 u91 91),Z1103,Z1103⟩,⟨(R Z2082 u100 100),(R (R (R Z5590 u36 36) u100 100) u109 109),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2828,Z6420,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z548 12),Z4280,Z7582,(R u12 Z548 12)⟩,⟨(R u121 Z1268 121),Z5229,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R Z5695 u36 36) u100 100),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u121 Z2956 121),Z6748,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z770 12),(R Z4560 u109 109),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u95 Z1640 95),(R (R Z5352 u36 36) u100 100),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u57 Z2509 57),Z5807,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3331,Z6865,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z194,Z3691,Z7089,Z194⟩,⟨Z982,Z5014,Z982,Z982⟩,⟨Z1962,(R (R Z5482 u91 91) u109 109),Z1962,Z1962⟩,⟨Z2696,Z6146,Z2696,Z2696⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4076 u36 36) u100 100),Z7295,(R u71 Z362 71)⟩,⟨(R u7 Z1132 7),(R (R Z5131 u36 36) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2164,(R Z5626 u109 109),Z2164,Z2164⟩,⟨Z2858,Z6508,Z2858,Z2858⟩⟩,⟨⟨Z605,(R Z4348 u91 91),Z7641,Z605⟩,⟨(R u28 Z1349 28),(R Z5269 u109 109),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5716,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨(R u57 Z3021 57),Z6768,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z811,Z4668,Z811,Z811⟩,⟨Z1712,Z5375,Z1712,Z1712⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5830 u109 109),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3386,Z6884,Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3427,Z6889,(R u1 Z10 1)⟩,⟨(R u65 Z843 65),Z4696,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,Z5385,Z1743,Z1743⟩,⟨Z2590,(R Z5835 u109 109),Z2590,Z2590⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3722,Z7122,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z987 28),(R Z5032 u109 109),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z1972 u110 110),(R (R Z5487 u91 91) u109 109),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2705,Z6174,Z2705,Z2705⟩⟩,⟨⟨(R u71 Z367 71),Z4096,Z7337,(R u71 Z367 71)⟩,⟨(R u7 Z1148 7),(R (R Z5136 u36 36) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2185 u110 110),Z5639,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z2864,Z6528,Z2864,Z2864⟩⟩,⟨⟨Z625,(R Z4362 u91 91),Z7674,Z625⟩,⟨(R u28 (R u12 Z1397 12) 28),(R Z5277 u109 109),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨Z2401,(R Z5728 u109 109),Z2401,Z2401⟩,⟨(R u57 Z3032 57),Z6780,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3519,Z6911,(R u65 Z29 65)⟩,⟨Z887,Z4919,Z887,Z887⟩,⟨(R Z1788 u36 36),Z5402,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2626,Z5863,Z2626,Z2626⟩⟩,⟨⟨Z293,Z3800,Z7197,Z293⟩,⟨(R Z1020 u92 92),(R Z5065 u109 109),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u71 Z2010 71),(R Z5508 u91 91),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2748,Z6248,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z431 65),Z4171,Z7438,(R u65 Z431 65)⟩,⟨Z1205,Z5174,Z1205,Z1205⟩,⟨Z2225,(R (R Z5665 u36 36) u100 100),Z2225,Z2225⟩,⟨(R (R Z2900 u54 54) u64 64),Z6684,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z683,Z4464,Z7813,Z683⟩,⟨(R u28 (R u12 Z1413 12) 28),Z5301,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨Z2435,(R Z5763 u109 109),Z2435,Z2435⟩,⟨(R Z3121 u92 92),Z6804,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3566,Z6986,(R u1 Z45 1)⟩,⟨Z913,(R Z4959 u91 91),Z913,Z913⟩,⟨Z1893,(R (R (R Z5445 u36 36) u91 91) u100 100),Z1893,Z1893⟩,⟨Z2656,Z6004,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z318 71),Z3833,Z7227,(R u71 Z318 71)⟩,⟨Z1072,Z5086,Z1072,Z1072⟩,⟨Z2058,(R Z5561 u109 109),Z2058,Z2058⟩,⟨(R u126 Z2807 126),Z6340,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z489 u76 76),Z4248,Z7518,(R Z489 u76 76)⟩,⟨Z1226,Z5203,Z1226,Z1226⟩,⟨(R u12 Z2249 12),(R (R (R Z5683 u36 36) u100 100) u109 109),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2929 u128 128),Z6733,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z4504 u36 36) u100 100),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u95 Z1594 95),(R Z5323 u91 91),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨(R Z2479 u64 64),Z5788,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R u95 Z3257 95),Z6827,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3645,Z7047,(R u71 (R u65 Z125 65) 71)⟩,⟨Z971,(R (R Z4996 u36 36) u100 100),Z971,Z971⟩,⟨(R u46 Z1926 46),(R (R Z5465 u91 91) u109 109),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2675,Z6060,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z335 7),Z3883,Z7283,(R u7 Z335 7)⟩,⟨Z1112,Z5114,Z1112,Z1112⟩,⟨(R u57 Z2099 57),(R (R Z5596 u36 36) u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2839,Z6440,Z2839,Z2839⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z4308,Z7614,(R u28 (R u12 Z554 12) 28)⟩,⟨(R Z1282 u91 91),(R (R Z5247 u36 36) u100 100),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u46 Z2299 46),(R (R Z5701 u36 36) u100 100),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u121 Z2961 121),Z6753,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z788,(R Z4592 u109 109),Z788,Z788⟩,⟨(R u1 Z1672 1),(R (R Z5357 u36 36) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),(R Z5818 u109 109),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3353,Z6871,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3446,Z6895,(R u1 Z17 1)⟩,⟨(R u65 Z851 65),Z4712,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1756,(R Z5390 u109 109),Z1756,Z1756⟩,⟨Z2602,Z5842,Z2602,Z2602⟩⟩,⟨⟨Z247,Z3757,Z7160,Z247⟩,⟨Z997,Z5047,Z997,Z997⟩,⟨Z1977,(R Z5491 u91 91),Z1977,Z1977⟩,⟨Z2714,Z6188,Z2714,Z2714⟩⟩,⟨⟨Z386,Z4116,Z7380,Z386⟩,⟨(R u71 Z1165 71),Z5144,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2189,(R (R Z5653 u36 36) u100 100),Z2189,Z2189⟩,⟨Z2872,Z6632,Z2872,Z2872⟩⟩,⟨⟨(R Z647 u109 109),(R Z4392 u109 109),Z7714,(R Z647 u109 109)⟩,⟨(R u28 Z1401 28),(R Z5285 u109 109),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2406,Z5734,Z2406,Z2406⟩,⟨(R u121 Z3046 121),Z6789,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3527,Z6920,(R u65 Z33 65)⟩,⟨Z895,(R Z4929 u109 109),Z895,Z895⟩,⟨Z1802,(R (R (R Z5419 u36 36) u91 91) u100 100),Z1802,Z1802⟩,⟨Z2635,Z5956,Z2635,Z2635⟩⟩,⟨⟨Z297,Z3806,Z7201,Z297⟩,⟨Z1025,Z5070,Z1025,Z1025⟩,⟨(R u71 Z2018 71),(R (R (R Z5524 u36 36) u100 100) u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2757,Z6270,Z2757,Z2757⟩⟩,⟨⟨(R u12 Z453 12),Z4180,Z7466,(R u12 Z453 12)⟩,⟨Z1210,Z5187,Z1210,Z1210⟩,⟨Z2235,(R (R Z5669 u36 36) u100 100),Z2235,Z2235⟩,⟨Z2907,Z6713,Z2907,Z2907⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4478 u36 36) u100 100),Z7828,(R (R Z702 u94 94) u110 110)⟩,⟨Z1464,Z5306,Z1464,Z1464⟩,⟨(R Z2448 u109 109),(R Z5767 u109 109),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6811,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3593,Z7023,(R u65 Z65 65)⟩,⟨Z938,Z4972,Z938,Z938⟩,⟨Z1898,(R (R (R Z5449 u36 36) u91 91) u100 100),Z1898,Z1898⟩,⟨Z2660,Z6016,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z322 71),Z3854,Z7244,(R u71 Z322 71)⟩,⟨Z1076,(R Z5091 u91 91),Z1076,Z1076⟩,⟨Z2071,Z5580,Z2071,Z2071⟩,⟨(R u126 Z2815 126),Z6360,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4256 u91 91),Z7552,(R u12 Z503 12)⟩,⟨Z1231,(R (R Z5214 u91 91) u109 109),Z1231,Z1231⟩,⟨(R u12 Z2258 12),(R (R Z5687 u36 36) u100 100),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u121 Z2949 121),Z6740,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4516,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u95 (R Z1602 u91 91) 95),(R (R Z5328 u36 36) u100 100),(R u95 (R Z1602 u91 91) 95),(R u95 (R Z1602 u91 91) 95)⟩,⟨Z2498,(R Z5792 u109 109),Z2498,Z2498⟩,⟨Z3319,Z6837,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3661,Z7052,(R Z164 u36 36)⟩,⟨(R u28 Z975 28),(R (R Z5000 u36 36) u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1937,(R Z5470 u91 91),Z1937,Z1937⟩,⟨Z2684,Z6092,Z2684,Z2684⟩⟩,⟨⟨(R u7 Z339 7),(R Z3942 u109 109),Z7288,(R u7 Z339 7)⟩,⟨Z1121,Z5120,Z1121,Z1121⟩,⟨(R u121 Z2123 121),Z5608,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2851,Z6468,Z2851,Z2851⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R Z4330 u91 91),Z7624,(R u28 (R u12 Z562 12) 28)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5251 u36 36) u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2310,(R (R Z5705 u36 36) u100 100),Z2310,Z2310⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6759,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z800,Z4620,Z800,Z800⟩,⟨(R u65 Z1695 65),(R (R Z5361 u36 36) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),(R Z5822 u109 109),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3373,Z6875,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,Z6899,(R u65 Z21 65)⟩,⟨Z859,Z4904,Z859,Z859⟩,⟨(R Z1760 u100 100),(R Z5394 u109 109),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2610,Z5847,Z2610,Z2610⟩⟩,⟨⟨Z268,Z3776,Z7177,Z268⟩,⟨Z1003,Z5052,Z1003,Z1003⟩,⟨(R u7 Z1987 7),(R Z5499 u91 91),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2718 u100 100),Z6212,(R Z2718 u100 100),(R Z2718 u100 100)⟩⟩,⟨⟨(R u65 Z415 65),Z4126,Z7397,(R u65 Z415 65)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5153,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2212,(R (R Z5657 u36 36) u100 100),Z2212,Z2212⟩,⟨Z2876,Z6644,Z2876,Z2876⟩⟩,⟨⟨Z652,Z4416,Z7721,Z652⟩,⟨(R u28 Z1405 28),(R Z5289 u109 109),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2417,Z5748,Z2417,Z2417⟩,⟨(R u121 Z3058 121),Z6793,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3545,Z6940,(R u1 Z37 1)⟩,⟨Z904,(R (R Z4940 u36 36) u100 100),Z904,Z904⟩,⟨(R Z1813 u100 100),(R Z5432 u91 91),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2645,Z5968,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z305 7),Z3824,Z7211,(R u7 Z305 7)⟩,⟨Z1044,Z5075,Z1044,Z1044⟩,⟨(R u71 Z2023 71),Z5537,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2766,Z6288,Z2766,Z2766⟩⟩,⟨⟨Z473,Z4220,Z7490,Z473⟩,⟨Z1217,Z5191,Z1217,Z1217⟩,⟨Z2239,(R (R Z5673 u36 36) u100 100),Z2239,Z2239⟩,⟨Z2914,Z6718,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4490 u36 36) u100 100),Z7838,(R u7 Z707 7)⟩,⟨(R u95 Z1485 95),(R Z5314 u91 91),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2452,Z5771,Z2452,Z2452⟩,⟨Z3211,Z6815,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,Z7037,(R u65 Z69 65)⟩,⟨Z947,(R Z4983 u109 109),Z947,Z947⟩,⟨(R Z1918 u109 109),(R (R (R Z5453 u36 36) u91 91) u100 100),(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨Z2664,Z6030,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z327 71),Z3861,Z7269,(R u71 Z327 71)⟩,⟨Z1088,(R Z5098 u91 91),Z1088,Z1088⟩,⟨(R Z2078 u100 100),(R (R Z5587 u36 36) u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2825,Z6400,Z2825,Z2825⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z4272,Z7572,(R (R Z543 u76 76) u91 91)⟩,⟨(R u57 Z1239 57),(R Z5218 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2274,(R (R Z5691 u36 36) u100 100),Z2274,Z2274⟩,⟨(R u121 Z2953 121),Z6744,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z758,Z4528,Z758,Z758⟩,⟨Z1606,(R Z5344 u109 109),Z1606,Z1606⟩,⟨(R Z2505 u128 128),Z5797,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3324,Z6861,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3670,Z7062,(R (R Z191 u76 76) u100 100)⟩,⟨(R u28 Z979 28),Z5008,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1956,(R Z5474 u91 91),Z1956,Z1956⟩,⟨(R Z2692 u36 36),Z6112,(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4064 u91 91),Z7292,(R u7 Z343 7)⟩,⟨(R Z1127 u94 94),(R (R Z5128 u36 36) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u46 Z2147 46),Z5615,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z2855,Z6488,Z2855,Z2855⟩⟩,⟨⟨Z599,(R (R Z4338 u91 91) u109 109),Z7632,Z599⟩,⟨(R Z1339 u94 94),(R Z5260 u109 109),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5712,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3018,Z6763,Z3018,Z3018⟩⟩,⟨⟨(R Z807 u76 76),(R Z4642 u109 109),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1703 65),Z5366,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,(R Z5827 u109 109),Z2560,Z2560⟩,⟨Z3382,Z6880,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,Z6903,(R u65 Z25 65)⟩,⟨Z879,(R (R Z4909 u36 36) u100 100),Z879,Z879⟩,⟨(R Z1764 u100 100),Z5398,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2619,Z5852,Z2619,Z2619⟩⟩,⟨⟨Z288,Z3787,Z7190,Z288⟩,⟨Z1012,Z5059,Z1012,Z1012⟩,⟨(R u7 Z1995 7),(R Z5504 u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6232,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4142 u36 36) u100 100),Z7411,(R u65 Z424 65)⟩,⟨Z1197,(R Z5168 u109 109),Z1197,Z1197⟩,⟨Z2221,(R (R Z5661 u36 36) u100 100),Z2221,Z2221⟩,⟨Z2885,Z6664,Z2885,Z2885⟩⟩,⟨⟨Z663,(R Z4438 u109 109),Z7731,Z663⟩,⟨(R u28 Z1409 28),Z5293,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2427,Z5758,Z2427,Z2427⟩,⟨(R (R Z3092 u58 58) u64 64),Z6799,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3550,Z6965,(R u1 Z41 1)⟩,⟨Z908,(R Z4953 u91 91),Z908,Z908⟩,⟨Z1817,(R Z5437 u91 91),Z1817,Z1817⟩,⟨Z2649,Z5980,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z314 7),Z3828,Z7221,(R u7 Z314 7)⟩,⟨Z1051,Z5081,Z1051,Z1051⟩,⟨(R Z2052 u36 36),(R Z5543 u109 109),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2771,Z6308,Z2771,Z2771⟩⟩,⟨⟨Z485,Z4236,Z7506,Z485⟩,⟨Z1222,Z5198,Z1222,Z1222⟩,⟨Z2243,(R (R Z5679 u36 36) u100 100),Z2243,Z2243⟩,⟨Z2923,Z6725,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4496 u36 36) u100 100),Z7848,(R u7 Z720 7)⟩,⟨(R u95 Z1582 95),(R Z5318 u91 91),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2459,Z5784,Z2459,Z2459⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z6821,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3635,Z7041,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z967 u91 91),(R (R Z4992 u36 36) u100 100),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1922 u109 109),(R Z5459 u91 91),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2668,Z6044,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z331 71),Z3875,Z7275,(R u71 Z331 71)⟩,⟨Z1105,(R (R Z5103 u36 36) u100 100),Z1105,Z1105⟩,⟨Z2083,(R (R Z5591 u36 36) u100 100),Z2083,Z2083⟩,⟨Z2830,Z6424,Z2830,Z2830⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R Z4282 u109 109),Z7584,(R u28 (R u12 Z549 12) 28)⟩,⟨(R u121 Z1270 121),Z5230,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2293 u76 76) u100 100),(R (R Z5696 u36 36) u100 100),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u121 Z2957 121),Z6749,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z771 12),Z4562,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z5353 u36 36) u100 100),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2512 57),Z5810,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3335,Z6866,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3696,Z7094,(R u7 (R u1 Z195 1) 7)⟩,⟨Z983,Z5017,Z983,Z983⟩,⟨Z1963,(R (R Z5483 u91 91) u109 109),Z1963,Z1963⟩,⟨Z2697,Z6148,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z363 71),Z4080,Z7301,(R u71 Z363 71)⟩,⟨(R u7 Z1135 7),(R (R Z5132 u36 36) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2166,(R Z5628 u109 109),Z2166,Z2166⟩,⟨Z2859,Z6512,Z2859,Z2859⟩⟩,⟨⟨Z609,(R Z4352 u91 91),Z7661,Z609⟩,⟨(R u28 Z1350 28),Z5270,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5717 u109 109),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨(R u57 Z3022 57),Z6772,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4670,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1720,Z5379,Z1720,Z1720⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5831 u109 109),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3388,Z6885,Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3441,Z6890,(R u1 Z13 1)⟩,⟨(R u65 Z845 65),Z4698,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,Z5386,Z1744,Z1744⟩,⟨Z2596,(R Z5836 u109 109),Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3753,Z7127,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z988 28),(R Z5034 u109 109),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z1974 u110 110),(R Z5488 u91 91),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2707,Z6176,Z2707,Z2707⟩⟩,⟨⟨(R u71 Z368 71),Z4100,Z7347,(R u71 Z368 71)⟩,⟨(R u71 Z1158 71),(R (R Z5137 u36 36) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2186,Z5643,Z2186,Z2186⟩,⟨Z2865,Z6532,Z2865,Z2865⟩⟩,⟨⟨Z628,(R Z4364 u91 91),Z7683,Z628⟩,⟨(R u28 Z1398 28),Z5278,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2402,(R Z5730 u109 109),Z2402,Z2402⟩,⟨(R u57 Z3033 57),Z6785,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3521,Z6912,(R u65 Z30 65)⟩,⟨Z888,(R (R Z4925 u36 36) u100 100),Z888,Z888⟩,⟨(R Z1789 u36 36),Z5404,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2631,Z5864,Z2631,Z2631⟩⟩,⟨⟨Z294,Z3801,Z7198,Z294⟩,⟨(R Z1021 u92 92),Z5067,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u71 Z2012 71),(R (R Z5509 u36 36) u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2749,Z6252,Z2749,Z2749⟩⟩,⟨⟨Z436,Z4172,Z7443,Z436⟩,⟨Z1206,Z5176,Z1206,Z1206⟩,⟨Z2226,(R (R Z5666 u36 36) u100 100),Z2226,Z2226⟩,⟨(R (R Z2902 u54 54) u64 64),Z6688,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z689,(R (R Z4470 u36 36) u100 100),Z7817,Z689⟩,⟨(R u28 (R u12 Z1414 12) 28),Z5302,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨Z2437,(R Z5764 u109 109),Z2437,Z2437⟩,⟨(R (R Z3123 u92 92) u128 128),Z6805,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3568,Z6988,(R u65 Z62 65)⟩,⟨Z915,(R Z4962 u91 91),Z915,Z915⟩,⟨Z1894,(R (R (R (R Z5446 u36 36) u91 91) u100 100) u109 109),Z1894,Z1894⟩,⟨Z2657,Z6006,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z319 71),Z3835,Z7232,(R u71 Z319 71)⟩,⟨Z1073,Z5087,Z1073,Z1073⟩,⟨Z2059,Z5575,Z2059,Z2059⟩,⟨(R u126 Z2809 126),Z6348,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z490 u76 76),Z4249,Z7520,(R Z490 u76 76)⟩,⟨Z1227,Z5204,Z1227,Z1227⟩,⟨(R u12 Z2252 12),(R (R (R Z5684 u36 36) u100 100) u109 109),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z2930 u128 128),Z6735,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4506 u36 36) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u95 Z1595 95),(R Z5324 u91 91),(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨Z2485,(R Z5789 u109 109),Z2485,Z2485⟩,⟨(R Z3258 u128 128),Z6833,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3647,Z7048,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z972 28),(R (R Z4997 u36 36) u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1928,(R Z5466 u91 91),Z1928,Z1928⟩,⟨Z2677,Z6076,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z336 7),Z3884,Z7284,(R u7 Z336 7)⟩,⟨Z1114,(R (R Z5115 u36 36) u100 100),Z1114,Z1114⟩,⟨(R u121 Z2112 121),(R Z5600 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2847,Z6444,Z2847,Z2847⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R (R (R Z4321 u36 36) u91 91) u100 100),Z7615,(R u28 (R u12 Z556 12) 28)⟩,⟨Z1288,(R (R Z5248 u36 36) u100 100),Z1288,Z1288⟩,⟨(R u46 Z2300 46),(R (R Z5702 u36 36) u100 100),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u121 Z2962 121),Z6756,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z794,Z4596,Z794,Z794⟩,⟨(R u65 Z1689 65),(R (R Z5358 u36 36) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),(R Z5819 u109 109),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3357,Z6872,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3449,Z6896,(R u1 Z18 1)⟩,⟨(R u65 Z853 65),Z4716,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1757,(R Z5391 u109 109),Z1757,Z1757⟩,⟨Z2605,Z5844,Z2605,Z2605⟩⟩,⟨⟨Z261,Z3762,Z7173,Z261⟩,⟨Z999,Z5048,Z999,Z999⟩,⟨(R u7 Z1981 7),(R Z5492 u91 91),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2715 u100 100),Z6192,(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨Z387,Z4121,Z7386,Z387⟩,⟨(R u71 Z1167 71),Z5146,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2194,(R (R Z5654 u36 36) u100 100),Z2194,Z2194⟩,⟨Z2873,Z6636,Z2873,Z2873⟩⟩,⟨⟨(R Z649 u109 109),Z4396,Z7718,(R Z649 u109 109)⟩,⟨(R u28 (R u12 Z1402 12) 28),(R Z5286 u109 109),(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨Z2407,Z5735,Z2407,Z2407⟩,⟨(R u121 Z3047 121),Z6790,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3528,Z6926,(R u65 Z34 65)⟩,⟨Z899,Z4932,Z899,Z899⟩,⟨Z1803,(R Z5426 u91 91),Z1803,Z1803⟩,⟨Z2640,Z5960,Z2640,Z2640⟩⟩,⟨⟨Z298,Z3818,Z7203,Z298⟩,⟨Z1028,Z5071,Z1028,Z1028⟩,⟨(R u71 Z2019 71),(R (R Z5527 u36 36) u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2758,Z6272,Z2758,Z2758⟩⟩,⟨⟨(R u12 Z456 12),Z4184,Z7470,(R u12 Z456 12)⟩,⟨Z1212,Z5188,Z1212,Z1212⟩,⟨Z2236,(R (R Z5670 u36 36) u100 100),Z2236,Z2236⟩,⟨Z2908,Z6714,Z2908,Z2908⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z4482 u36 36) u100 100) u109 109),Z7829,(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5307,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R Z2449 u109 109),Z5768,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨(R u126 Z3197 126),Z6812,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3594,Z7030,(R u65 Z66 65)⟩,⟨Z940,Z4975,Z940,Z940⟩,⟨Z1900,(R (R (R Z5450 u36 36) u91 91) u100 100),Z1900,Z1900⟩,⟨Z2661,Z6020,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z324 71),Z3858,Z7266,(R u71 Z324 71)⟩,⟨Z1077,(R Z5092 u91 91),Z1077,Z1077⟩,⟨Z2072,Z5581,Z2072,Z2072⟩,⟨(R u126 Z2816 126),Z6376,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z519,(R (R Z4266 u36 36) u100 100),Z7557,Z519⟩,⟨Z1232,(R Z5215 u91 91),Z1232,Z1232⟩,⟨(R u12 Z2261 12),(R (R Z5688 u36 36) u100 100),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u121 Z2950 121),Z6741,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z4520,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u95 Z1603 95),Z5331,(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z5793 u109 109),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3320,Z6838,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3663,Z7054,(R Z188 u76 76)⟩,⟨Z976,Z5002,Z976,Z976⟩,⟨Z1951,(R Z5471 u91 91),Z1951,Z1951⟩,⟨(R Z2689 u36 36),Z6100,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u7 Z340 7),Z4052,Z7289,(R u7 Z340 7)⟩,⟨(R Z1123 u94 94),Z5123,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2125 121),(R Z5609 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2852,Z6472,Z2852,Z2852⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z4332 u91 91),Z7626,(R u28 (R u12 Z563 12) 28)⟩,⟨Z1322,(R (R Z5253 u36 36) u100 100),Z1322,Z1322⟩,⟨Z2313,(R (R Z5706 u36 36) u100 100),Z2313,Z2313⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6760,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z804,(R Z4624 u109 109),Z804,Z804⟩,⟨(R u65 Z1698 65),(R (R Z5362 u36 36) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2550 121),(R Z5824 u109 109),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3375,Z6877,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,Z6900,(R u65 Z22 65)⟩,⟨Z864,Z4905,Z864,Z864⟩,⟨(R Z1761 u100 100),(R Z5395 u109 109),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2611,Z5848,Z2611,Z2611⟩⟩,⟨⟨Z269,Z3778,Z7182,Z269⟩,⟨Z1006,Z5053,Z1006,Z1006⟩,⟨(R u7 Z1990 7),(R Z5500 u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2719,Z6216,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z418 65),Z4128,Z7398,(R u65 Z418 65)⟩,⟨(R u71 Z1174 71),Z5154,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2216,(R (R Z5658 u36 36) u100 100),Z2216,Z2216⟩,⟨Z2877,Z6648,Z2877,Z2877⟩⟩,⟨⟨Z653,(R (R Z4422 u36 36) u100 100),Z7723,Z653⟩,⟨(R u28 (R u12 Z1406 12) 28),(R Z5290 u109 109),(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨Z2423,(R Z5753 u109 109),Z2423,Z2423⟩,⟨(R Z3069 u91 91),Z6794,(R Z3069 u91 91),(R Z3069 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3546,Z6953,(R u1 Z38 1)⟩,⟨Z905,Z4942,Z905,Z905⟩,⟨(R Z1814 u100 100),(R Z5433 u91 91),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2646,Z5970,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z308 7),Z3825,Z7212,(R u7 Z308 7)⟩,⟨Z1046,(R (R Z5076 u36 36) u100 100),Z1046,Z1046⟩,⟨Z2024,Z5538,Z2024,Z2024⟩,⟨Z2767,Z6292,Z2767,Z2767⟩⟩,⟨⟨Z476,(R Z4221 u109 109),Z7495,Z476⟩,⟨Z1219,Z5192,Z1219,Z1219⟩,⟨Z2240,(R (R Z5674 u36 36) u100 100),Z2240,Z2240⟩,⟨Z2916,Z6719,Z2916,Z2916⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4492 u36 36) u100 100),Z7842,(R u7 Z710 7)⟩,⟨(R u95 Z1487 95),(R (R (R Z5315 u36 36) u91 91) u100 100),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R Z2453 u109 109),Z5772,(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6816,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,Z7038,(R u65 Z70 65)⟩,⟨Z950,Z4984,Z950,Z950⟩,⟨(R Z1919 u109 109),(R Z5454 u91 91),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2665,Z6032,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z328 71),Z3862,Z7272,(R u71 Z328 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5099 u91 91),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2079 u100 100),(R (R Z5588 u36 36) u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2826,Z6404,Z2826,Z2826⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4274,Z7575,(R (R Z544 u76 76) u91 91)⟩,⟨(R u57 Z1242 57),(R Z5221 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2280,(R (R Z5692 u36 36) u100 100),Z2280,Z2280⟩,⟨(R u121 Z2954 121),Z6745,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z762,Z4540,Z762,Z762⟩,⟨(R u28 Z1623 28),Z5345,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2506 u110 110) u128 128),Z5799,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3326,Z6862,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3689,Z7070,(R (R Z192 u76 76) u100 100)⟩,⟨Z980,Z5010,Z980,Z980⟩,⟨Z1957,(R Z5479 u91 91),Z1957,Z1957⟩,⟨Z2693,Z6124,Z2693,Z2693⟩⟩,⟨⟨(R u7 Z344 7),Z4068,Z7293,(R u7 Z344 7)⟩,⟨(R Z1128 u94 94),(R (R Z5129 u36 36) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u46 Z2154 46),Z5616,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z2856,Z6492,Z2856,Z2856⟩⟩,⟨⟨Z602,(R (R Z4340 u91 91) u109 109),Z7637,Z602⟩,⟨(R (R Z1340 u92 92) u94 94),Z5264,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5713,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨(R u57 Z3019 57),Z6764,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z809 u76 76),(R Z4644 u109 109),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1704 65),Z5371,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2576,(R Z5828 u109 109),Z2576,Z2576⟩,⟨Z3384,Z6882,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,Z6905,(R u65 Z26 65)⟩,⟨Z882,Z4910,Z882,Z882⟩,⟨Z1765,Z5399,Z1765,Z1765⟩,⟨Z2620,Z5853,Z2620,Z2620⟩⟩,⟨⟨Z289,Z3789,Z7194,Z289⟩,⟨Z1015,(R (R Z5061 u36 36) u100 100),Z1015,Z1015⟩,⟨(R u7 Z1996 7),(R Z5505 u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6236,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4144 u36 36) u100 100),Z7417,(R u65 Z427 65)⟩,⟨Z1198,(R Z5169 u109 109),Z1198,Z1198⟩,⟨Z2222,(R (R Z5662 u36 36) u100 100),Z2222,Z2222⟩,⟨Z2888,Z6668,Z2888,Z2888⟩⟩,⟨⟨(R u46 Z667 46),Z4448,Z7799,(R u46 Z667 46)⟩,⟨(R u28 (R u12 Z1410 12) 28),Z5295,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨Z2432,Z5759,Z2432,Z2432⟩,⟨Z3105,Z6800,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3551,Z6976,(R u1 Z42 1)⟩,⟨Z910,(R (R (R Z4954 u36 36) u91 91) u100 100),Z910,Z910⟩,⟨Z1871,(R Z5441 u91 91),Z1871,Z1871⟩,⟨Z2651,Z5984,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z315 7),Z3829,Z7222,(R u7 Z315 7)⟩,⟨Z1058,Z5082,Z1058,Z1058⟩,⟨(R Z2053 u36 36),Z5544,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 Z2800 126),Z6324,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z486,Z4240,Z7508,Z486⟩,⟨Z1223,Z5199,Z1223,Z1223⟩,⟨Z2245,(R (R (R Z5680 u36 36) u100 100) u109 109),Z2245,Z2245⟩,⟨(R Z2925 u128 128),Z6726,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4498 u36 36) u100 100),Z7849,(R u7 Z723 7)⟩,⟨(R u95 Z1583 95),(R (R Z5319 u91 91) u109 109),(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨Z2463,Z5785,Z2463,Z2463⟩,⟨Z3254,Z6822,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3641,Z7042,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z968 u91 91),(R (R Z4993 u36 36) u100 100),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1923 u109 109),(R Z5460 u91 91),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2670,Z6048,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z332 71),Z3880,Z7278,(R u71 Z332 71)⟩,⟨Z1106,(R Z5107 u109 109),Z1106,Z1106⟩,⟨(R u57 Z2086 57),(R (R Z5592 u36 36) u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2833,Z6426,Z2833,Z2833⟩⟩,⟨⟨(R u12 Z551 12),(R Z4284 u109 109),Z7586,(R u12 Z551 12)⟩,⟨(R u121 Z1271 121),Z5234,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z5698 u36 36) u100 100),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u121 Z2958 121),Z6750,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u12 Z777 12),Z4564,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1659,(R (R Z5354 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u57 Z2518 57),Z5811,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3341,Z6868,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3707,Z7101,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z984 28),Z5019,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1966,(R (R Z5484 u91 91) u109 109),Z1966,Z1966⟩,⟨Z2699,Z6160,Z2699,Z2699⟩⟩,⟨⟨(R u71 Z364 71),Z4084,Z7314,(R u71 Z364 71)⟩,⟨(R u7 Z1139 7),(R (R Z5133 u36 36) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2171,(R Z5629 u109 109),Z2171,Z2171⟩,⟨Z2860,Z6516,Z2860,Z2860⟩⟩,⟨⟨Z615,(R Z4354 u91 91),Z7663,Z615⟩,⟨(R u28 Z1351 28),Z5271,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5718,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨(R u57 Z3029 57),Z6773,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4684,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,Z5380,Z1729,Z1729⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5832 u109 109),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3390,Z6886,Z3390,Z3390⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37048 ok37048)
