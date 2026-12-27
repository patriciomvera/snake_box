import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s40106 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2023635) (lf 7010510422517748121612) (lf 90117)) (node (lf 85837127663780156267462668) (lf 1116976279800709144) (lf 7969885257028256448574) (lf 85837127663780156267462668)) (node (lf 3557105689) (lf 9150395794262824747036) (lf 3557105689) (lf 3557105689)) (node (lf 9076798002144061571222) (lf 8265096210403906191418) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 614411) (lf 3227913) (lf 6493974572352735019030) (lf 614411)) (node (lf 88253503491431971867082756) (lf 1035926879402246196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161633475) (lf 6863008542915004121128) (lf 14161633475) (lf 14161633475)) (node (lf 14832804045) (lf 123159664394326) (lf 14832804045) (lf 14832804045))) (node (node (lf 10805715085) (lf 3522869) (lf 7305676349792728727578) (lf 10805715085)) (node (lf 129205167038635) (lf 1117015861950873696) (lf 129205167038635) (lf 129205167038635)) (node (lf 129206509478091) (lf 7896026213243641315372) (lf 129206509478091) (lf 129206509478091)) (node (lf 1603345245797105700) (lf 909804098797781004) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 118208171548823) (lf 3359083) (lf 7969759141945038684196) (lf 118208171548823)) (node (lf 132503030849709) (lf 8264961083723387158552) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101206733) (lf 8486466143189543338036) (lf 15101206733) (lf 15101206733)) (node (lf 1071986469458690218) (lf 7969741112153366380552) (lf 1071986469458690218) (lf 1071986469458690218)))) (node (node (node (lf 1204359) (lf 8121147479) (lf 7969786150348663422988) (lf 1204359)) (node (lf 2214846491) (lf 1053928081825431563) (lf 8191327254005001420868) (lf 2214846491)) (node (lf 105015911211163) (lf 7822338307344378200092) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691900407449987498008) (lf 128655343566906) (lf 12691900407449987498008) (lf 12691900407449987498008))) (node (node (lf 95118293049477) (lf 3162391) (lf 7674611229068567592982) (lf 95118293049477)) (node (lf 1368103) (lf 1116992772206690358) (lf 1368103) (lf 1368103)) (node (lf 15369674949) (lf 102265856147496) (lf 15369674949) (lf 15369674949)) (node (lf 14967038111) (lf 125359358771296) (lf 14967038111) (lf 14967038111))) (node (node (lf 12013707411) (lf 3178821) (lf 7453376403172240179226) (lf 12013707411)) (node (lf 11068316686594672508940) (lf 1117021359777448042) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 12249052438445024641036) (lf 9150539918246993887276) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16577847527) (lf 1103496267982045206) (lf 16577847527) (lf 16577847527))) (node (node (lf 1677910025) (lf 3359091) (lf 8781505954281794551846) (lf 1677910025)) (node (lf 12148170899) (lf 116558433779736) (lf 12148170899) (lf 12148170899)) (node (lf 1745107) (lf 8855473082258443518004) (lf 1745107) (lf 1745107)) (node (lf 62129856929895) (lf 7969903241739952013320) (lf 62129856929895) (lf 62129856929895)))) (node (node (node (lf 10000343173) (lf 17249018073) (lf 6493929535256949604372) (lf 10000343173)) (node (lf 14966579355) (lf 1026913083346157608) (lf 8781650092559614853200) (lf 14966579355)) (node (lf 4094009373) (lf 8634085118581622439964) (lf 4094009373) (lf 4094009373)) (node (lf 16711950553) (lf 126457528238156) (lf 16711950553) (lf 16711950553))) (node (node (lf 385031) (lf 3522845) (lf 8781505945485701529622) (lf 385031)) (node (lf 1035927981531652230) (lf 1026932871938015243) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15503777987) (lf 8412679160297501147176) (lf 15503777987) (lf 15503777987)) (node (lf 123710025212113) (lf 9150666050922397696102) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 86321931657363) (lf 3490125) (lf 7969741125347505913888) (lf 86321931657363)) (node (lf 1062944631225090188) (lf 8412417942723020161048) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465227) (lf 7527091336166825705524) (lf 5436465227) (lf 5436465227)) (node (lf 15504023721) (lf 972886379418288198) (lf 15504023721) (lf 15504023721))) (node (node (lf 119307817394327) (lf 3441021) (lf 7305793452179133595690) (lf 119307817394327)) (node (lf 4228309031) (lf 128653061865496) (lf 4228309031) (lf 4228309031)) (node (lf 102762974726246480931749908) (lf 8486421108292781178934) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856716849) (lf 7969660049559096819724) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1630343) (lf 17249018081) (lf 7231979442191768993812) (lf 1630343)) (node (lf 123705863905425) (lf 1080958476085461003) (lf 123705863905425) (lf 123705863905425)) (node (lf 499745) (lf 6641602578033813061672) (lf 499745) (lf 499745)) (node (lf 120960373571738) (lf 8855464092651374805076) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 1433759) (lf 3260715) (lf 8191327228716233981974) (lf 1433759)) (node (lf 97318121824393) (lf 1080980466318344203) (lf 97318121824393) (lf 97318121824393)) (node (lf 1712325) (lf 128654135607336) (lf 1712325) (lf 1712325)) (node (lf 9445746397716005126304) (lf 666609718516678668) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 7822122132367603810436) (lf 3162463) (lf 8191237162221244547104) (lf 7822122132367603810436)) (node (lf 16040468655) (lf 8412490000317058220056) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 7822338320538517733428) (lf 16040714443) (lf 16040714443)) (node (lf 1117024664420122792) (lf 7969660047360073564168) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 10671595675) (lf 756688309610414104) (lf 8781505959779352690736) (lf 10671595675)) (node (lf 1107986125593821334) (lf 6862963500321660567580) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 52232641372183) (lf 8412724203990356328502) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445818464107209818288) (lf 7453178237092054122508) (lf 9445818464107209818288) (lf 9445818464107209818288))))) (node (node (node (node (lf 155659) (lf 1728691) (lf 8781397853597086302220) (lf 155659)) (node (lf 86322065875085) (lf 810733703893778460) (lf 8781560010671462629438) (lf 86322065875085)) (node (lf 991257) (lf 7822239228152575868956) (lf 991257) (lf 991257)) (node (lf 1777753) (lf 116560715481146) (lf 1777753) (lf 1777753))) (node (node (lf 1663115) (lf 3178765) (lf 7969714098252183502870) (lf 1663115)) (node (lf 125905692598437) (lf 1080962875676033076) (lf 125905692598437) (lf 125905692598437)) (node (lf 55531042086981) (lf 8264961092519480180776) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690001999) (lf 125358687682646) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 11879456905) (lf 3440955) (lf 8191120065332397817882) (lf 11879456905)) (node (lf 8633913991695816810634) (lf 1053967664244621323) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13893198019) (lf 100067101294636) (lf 13893198019) (lf 13893198019)) (node (lf 15906676901) (lf 1103464382010146836) (lf 15906676901) (lf 15906676901))) (node (node (lf 118209782210711) (lf 3506539) (lf 7969786163542802956324) (lf 118209782210711)) (node (lf 132503030800529) (lf 9150422813661565763608) (lf 132503030800529) (lf 132503030800529)) (node (lf 123709085556881) (lf 117659824472116) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175177963) (lf 7453250292487068925960) (lf 16175177963) (lf 16175177963)))) (node (node (node (lf 1597587) (lf 16712130791) (lf 8781505939988143390732) (lf 1597587)) (node (lf 2080595991) (lf 10470088732) (lf 8781560015069509140550) (lf 2080595991)) (node (lf 104466155389082) (lf 112160655638556) (lf 104466155389082) (lf 104466155389082)) (node (lf 119311441764505) (lf 8486457149184428113996) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 6346382602072256233604) (lf 3293463) (lf 7305703369191469744150) (lf 6346382602072256233604)) (node (lf 88858040197222780681601030) (lf 12214951990) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111747289221) (lf 8633995053186144632872) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332690051153) (lf 9150666047623862812768) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 14161207443) (lf 3211591) (lf 8781541976481743814682) (lf 14161207443)) (node (lf 97318390292621) (lf 1117024657037197323) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 8412724198492798189612) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781927) (lf 1103500666699710496) (lf 16577781927) (lf 16577781927))) (node (node (lf 2214797333) (lf 3375481) (lf 7969885243834116915238) (lf 2214797333)) (node (lf 1482805) (lf 9150548914451132366872) (lf 1482805) (lf 1482805)) (node (lf 14430134467) (lf 128654940913716) (lf 14430134467) (lf 14430134467)) (node (lf 13503521126143666798638) (lf 5534689831825006821388) (lf 13503521126143666798638) (lf 13503521126143666798638)))) (node (node (node (lf 13221601413) (lf 1007709) (lf 8781325800401094754324) (lf 13221601413)) (node (lf 1318945) (lf 1116985075625295912) (lf 1318945) (lf 1318945)) (node (lf 105015911309487) (lf 8855464061865049227292) (lf 105015911309487) (lf 105015911309487)) (node (lf 9150593986187843240088) (lf 136353133035596) (lf 9150593986187843240088) (lf 9150593986187843240088))) (node (node (lf 81605370723245044590002182) (lf 3195173) (lf 8191237156723686408214) (lf 81605370723245044590002182)) (node (lf 22542605918217) (lf 1080976068271767563) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023044291) (lf 8412724196293774934056) (lf 127008023044291) (lf 127008023044291)) (node (lf 141302345490641) (lf 136355146301546) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 117110136283283) (lf 3244369) (lf 7305703374689027883040) (lf 117110136283283)) (node (lf 3288719399) (lf 6346436649659320827928) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 8412535051706494795828) (lf 5302214727) (lf 5302214727)) (node (lf 2040039) (lf 5682227753418909384712) (lf 2040039) (lf 2040039))) (node (node (lf 119307817394313) (lf 3383707) (lf 8781541985277836836906) (lf 119307817394313)) (node (lf 7986405399) (lf 6346436651858344083484) (lf 7986405399) (lf 7986405399)) (node (lf 119311307415701) (lf 8265096208204882935862) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175194349) (lf 6493929530858903093260) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 9740061023700435124228) (lf 3187075) (lf 8781505944386189901844) (lf 9740061023700435124228)) (node (lf 1008894837821505680) (lf 819754097288069172) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 4765294659) (lf 9150359772062875484200) (lf 4765294659) (lf 4765294659)) (node (lf 6510321741) (lf 9150621005030519259220) (lf 6510321741) (lf 6510321741))) (node (node (lf 1187857) (lf 3391789) (lf 6493974574551758274586) (lf 1187857)) (node (lf 11879653541) (lf 14228185172) (lf 11879653541) (lf 11879653541)) (node (lf 1613961) (lf 6715425585324827770924) (lf 1613961) (lf 1613961)) (node (lf 6913040483) (lf 693631316683603980) (lf 6913040483) (lf 6913040483))) (node (node (lf 1237015) (lf 3375457) (lf 8781541979780278698016) (lf 1237015)) (node (lf 12819226791) (lf 7822230218754297856024) (lf 12819226791) (lf 12819226791)) (node (lf 8781650092566125297862) (lf 8633995059783214399540) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13355992209000575549482) (lf 7305586267904576503816) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 102815008776339) (lf 819738704125280280) (lf 8191246178216592326704) (lf 102815008776339)) (node (lf 3691421737) (lf 8412490002516081475612) (lf 3691421737) (lf 3691421737)) (node (lf 122610110881991) (lf 123157516910646) (lf 122610110881991) (lf 122610110881991)) (node (lf 974931) (lf 6272613637970259607564) (lf 974931) (lf 974931))))) (node (node (node (node (lf 548883) (lf 958549) (lf 7674611223571009454092) (lf 548883)) (node (lf 121506840682637) (lf 918820095219302428) (lf 8191327250706466537534) (lf 121506840682637)) (node (lf 33539064422427) (lf 100066027552796) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526963769431) (lf 123157785346106) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 81000833945388945089052676) (lf 3162383) (lf 7231871356900223533078) (lf 81000833945388945089052676)) (node (lf 125906229502117) (lf 1116991672963498036) (lf 125906229502117) (lf 125906229502117)) (node (lf 14295802051) (lf 8855256902879259574312) (lf 14295802051) (lf 14295802051)) (node (lf 12913153249393488019486) (lf 9150639020528540401750) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 14027202705) (lf 3350935) (lf 7969786158045244817434) (lf 14027202705)) (node (lf 26941055131685) (lf 1117018061242564708) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 8486340038001930223660) (lf 44535388921925) (lf 44535388921925)) (node (lf 56631493189671) (lf 1103486372243030036) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 7896026205551489900678) (lf 3260783) (lf 8781505953182282924068) (lf 7896026205551489900678)) (node (lf 1080961229026328720) (lf 9150503878454858579992) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16174948497) (lf 8855446060660679245876) (lf 16174948497) (lf 16174948497)) (node (lf 16175177957) (lf 7969786148149640167432) (lf 16175177957) (lf 16175177957)))) (node (node (node (lf 1409359877) (lf 16577781943) (lf 7969903243938975268876) (lf 1409359877)) (node (lf 6375596055) (lf 810740301231980584) (lf 8781623065464292442182) (lf 6375596055)) (node (lf 4094124085) (lf 8634031075386093895708) (lf 4094124085) (lf 4094124085)) (node (lf 16711885015) (lf 8486466156383682871372) (lf 16711885015) (lf 16711885015))) (node (node (lf 7527046286980775231620) (lf 3277083) (lf 8191147084731138834454) (lf 7527046286980775231620)) (node (lf 88859811120685952352403462) (lf 1053944576715079738) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 7896161319033439420456) (lf 1630279) (lf 1630279)) (node (lf 53332555800657) (lf 126459138850916) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 1220629) (lf 3342663) (lf 8781587012478017601562) (lf 1220629)) (node (lf 130303739125901) (lf 6198808653873847435288) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886822541) (lf 9150611975841031946284) (lf 130305886822541) (lf 130305886822541)) (node (lf 127008828350631) (lf 1103496269055787046) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 2214797321) (lf 3473785) (lf 8781587019075087368230) (lf 2214797321)) (node (lf 3557072917) (lf 9150593950447406153752) (lf 3557072917) (lf 3557072917)) (node (lf 1744981) (lf 7822257256844736544822) (lf 1744981) (lf 1744981)) (node (lf 131407411994799) (lf 6124985642184786214924) (lf 131407411994799) (lf 131407411994799)))) (node (node (node (lf 1105927) (lf 2105589) (lf 6125039689778361270292) (lf 1105927)) (node (lf 6509830173) (lf 11274616843) (lf 6509830173) (lf 6509830173)) (node (lf 105015844192414) (lf 8855473069064303984668) (lf 105015844192414) (lf 105015844192414)) (node (lf 14832722075) (lf 117661971955796) (lf 14832722075) (lf 14832722075))) (node (node (lf 1433745) (lf 3227943) (lf 7969885235038023893014) (lf 1433745)) (node (lf 3288670245) (lf 1008922871206674443) (lf 3288670245) (lf 3288670245)) (node (lf 13356277897) (lf 123156577386536) (lf 13356277897) (lf 13356277897)) (node (lf 123709890961569) (lf 1103463281693196296) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 99516071190661) (lf 3391829) (lf 8781442900588476366880) (lf 99516071190661)) (node (lf 4228243499) (lf 8264898033328603856920) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 9150404814656219037748) (lf 7449731143) (lf 7449731143)) (node (lf 16175112361) (lf 7453115184498247565320) (lf 16175112361) (lf 16175112361))) (node (node (lf 972861642219094152) (lf 116557292929035) (lf 8781559999676346351658) (lf 972861642219094152)) (node (lf 100617327796375) (lf 7822176177757792567324) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002017000365523092) (lf 9150539923744552026166) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419363537) (lf 7674521151578461880332) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 11342520453) (lf 3318163) (lf 8191327227616722354196) (lf 11342520453)) (node (lf 2885984291) (lf 954862082686615563) (lf 2885984291) (lf 2885984291)) (node (lf 6644359235) (lf 7822230227550390878248) (lf 6644359235) (lf 6644359235)) (node (lf 6241755165) (lf 9150666041026793046100) (lf 6241755165) (lf 6241755165))) (node (node (lf 5435957261) (lf 3522861) (lf 8191075029336124031002) (lf 5435957261)) (node (lf 1400875) (lf 1008923973604081750) (lf 1400875) (lf 1400875)) (node (lf 1777801) (lf 8264952087519248678956) (lf 1777801) (lf 1777801)) (node (lf 15772459235) (lf 738667312957390860) (lf 15772459235) (lf 15772459235))) (node (node (lf 47830836371475) (lf 3514795) (lf 8191291205416773091360) (lf 47830836371475)) (node (lf 1450033) (lf 8486313005409049673752) (lf 1450033) (lf 1450033)) (node (lf 62127843418129) (lf 8265096207105371308084) (lf 62127843418129) (lf 62127843418129)) (node (lf 131407546245291) (lf 7969687068957837836296) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 6862900449933387776138) (lf 963853892201398296) (lf 8191291214212866113584) (lf 6862900449933387776138)) (node (lf 450585) (lf 6715425576528734748700) (lf 450585) (lf 450585)) (node (lf 122609976631495) (lf 126456051843126) (lf 122609976631495) (lf 122609976631495)) (node (lf 1007667) (lf 7453205258689818394636) (lf 1007667) (lf 1007667))))) (node (node (node (node (lf 1138821) (lf 2007253) (lf 7010555458514021908492) (lf 1138821)) (node (lf 990879889489084556) (lf 1008892087766876188) (lf 7969903274725300846660) (lf 990879889489084556)) (node (lf 94905178124558541550665754) (lf 8412553052910864777244) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332287332377) (lf 9150620990736868098106) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 112709673787525) (lf 3293455) (lf 8191102048734865047574) (lf 112709673787525)) (node (lf 1026919682631073957) (lf 954863185889493046) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 125908377182403) (lf 8264979106917989695528) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101321375) (lf 136353804124246) (lf 15101321375) (lf 15101321375))) (node (node (lf 1812111379) (lf 3473729) (lf 8191210137324945391642) (lf 1812111379)) (node (lf 24741897609229) (lf 15436144742) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 7822338316140471222316) (lf 44535388872717) (lf 44535388872717)) (node (lf 13208400238163494748198) (lf 936830094608564244) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1677910037) (lf 3408241) (lf 7305766428382346068006) (lf 1677910037)) (node (lf 3959857203) (lf 8412670144302153367576) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 8634103146174271488052) (lf 5839167571) (lf 5839167571)) (node (lf 15906676909) (lf 7674728314962298044424) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 4630618117) (lf 8121147481) (lf 8191291194421656813580) (lf 4630618117)) (node (lf 12819112095) (lf 954855489308098600) (lf 8781587038866296668234) (lf 12819112095)) (node (lf 499757) (lf 8265105201110486532124) (lf 499757) (lf 499757)) (node (lf 123709622493337) (lf 9150611993433217990732) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 647185) (lf 3391773) (lf 7453340372176197894166) (lf 647185)) (node (lf 819750800968704134) (lf 12482723851) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12027736550504854511622) (lf 8855392010868080934952) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 12986944728738600517712) (lf 131956697071716) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 46732801187861) (lf 3260747) (lf 6493992592248802672672) (lf 46732801187861)) (node (lf 130303739076749) (lf 6862891440528599253016) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 126455380754476) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 135805189808295) (lf 1071953476190060592) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 88520954929301) (lf 3219847) (lf 7453277332776530870314) (lf 88520954929301)) (node (lf 134152566751380) (lf 8634112137980363456536) (lf 134152566751380) (lf 134152566751380)) (node (lf 48933972254741) (lf 7822338321638029361206) (lf 48933972254741) (lf 48933972254741)) (node (lf 1080995317913600174) (lf 7231790286609372577804) (lf 1080995317913600174) (lf 1080995317913600174)))) (node (node (node (lf 581639) (lf 2007261) (lf 7674566191972782178324) (lf 581639)) (node (lf 123705863954589) (lf 954857684640038923) (lf 123705863954589) (lf 123705863954589)) (node (lf 516145) (lf 128653330300956) (lf 516145) (lf 516145)) (node (lf 14161633435) (lf 8855446078252865290324) (lf 14161633435) (lf 14161633435))) (node (node (lf 1695883) (lf 3408169) (lf 8781559988681230073878) (lf 1695883)) (node (lf 10920688686960707141640) (lf 1035944471588290644) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1777863) (lf 8634112146776456478760) (lf 1777863) (lf 1777863)) (node (lf 141302345375905) (lf 1103486371437723656) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 117108525670533) (lf 3539285) (lf 8781505950983259668512) (lf 117108525670533)) (node (lf 7449600047) (lf 9150341748868272947224) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 8412553066105004310580) (lf 14966989007) (lf 14966989007)) (node (lf 2040049) (lf 5534689829625983565832) (lf 2040049) (lf 2040049))) (node (node (lf 85231410240267290920763402) (lf 128651921014795) (lf 7231979457584931782704) (lf 85231410240267290920763402)) (node (lf 135801968320663) (lf 9150341751067296202780) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232775721031) (lf 8486466144289054965814) (lf 52232775721031) (lf 52232775721031)) (node (lf 17248952529) (lf 6125012663782550487052) (lf 17248952529) (lf 17248952529)))) (node (node (node (lf 6198790635083801870468) (lf 3482023) (lf 7674539171474529533974) (lf 6198790635083801870468)) (node (lf 29140078370853) (lf 1008905281637974068) (lf 29140078370853) (lf 29140078370853)) (node (lf 15235326147) (lf 8633886966795087544360) (lf 15235326147) (lf 15235326147)) (node (lf 1810589) (lf 8486511197877514797142) (lf 1810589) (lf 1810589))) (node (node (lf 3288604689) (lf 3326257) (lf 7453232287984164061210) (lf 3288604689)) (node (lf 90068884478223274941366282) (lf 14362001419) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 9150395803058917769260) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15772442819) (lf 792710508485935116) (lf 15772442819) (lf 15772442819))) (node (node (lf 84023517546408279848181766) (lf 3457381) (lf 7969741127546529169444) (lf 84023517546408279848181766)) (node (lf 7583703085) (lf 98966247473176) (lf 7583703085) (lf 7583703085)) (node (lf 12396716473473078771728) (lf 8855392017465150701620) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 131407411962027) (lf 7969732104954111623176) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 15944730714125) (lf 1026904284635267083) (lf 7674728344649111994430) (lf 15944730714125)) (node (lf 8120623129) (lf 8264952078723155656732) (lf 8120623129) (lf 8120623129)) (node (lf 135804653068439) (lf 131953610063926) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023669) (lf 6272631652368769122316) (lf 2023669) (lf 2023669)))))) (node (node (node (node (node (lf 155653) (lf 2023603) (lf 7231871351402665394188) (lf 155653)) (node (lf 85837127663781805736230924) (lf 10201653272) (lf 8191246185913173721150) (lf 85837127663781805736230924)) (node (lf 8120606745) (lf 98966515908636) (lf 8120606745) (lf 8120606745)) (node (lf 9076770979996205891734) (lf 8412670162993851039802) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 1155211) (lf 3260681) (lf 7010483406417541988374) (lf 1155211)) (node (lf 88255274378863047984037892) (lf 1035926879670681652) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15235375299) (lf 7527091329569755938856) (lf 15235375299) (lf 15235375299)) (node (lf 14832803997) (lf 8486529212276024311894) (lf 14832803997) (lf 14832803997))) (node (node (lf 11879456909) (lf 3227961) (lf 7453250302382673575962) (lf 11879456909)) (node (lf 129205167055019) (lf 1117015860944044043) (lf 129205167055019) (lf 129205167055019)) (node (lf 13758980291) (lf 8264961094718503436332) (lf 13758980291) (lf 13758980291)) (node (lf 13134604253569890156580) (lf 1103496267310956556) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 118209782161559) (lf 3391851) (lf 8191120070829955956772) (lf 118209782161559)) (node (lf 97318390276241) (lf 8412535036313332006936) (lf 97318390276241) (lf 97318390276241)) (node (lf 16174948557) (lf 8634040095779488186420) (lf 16174948557) (lf 16174948557)) (node (lf 1071986469458493610) (lf 8191102041038283653128) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 1597575) (lf 8121147447) (lf 7231979437793722482700) (lf 1597575)) (node (lf 2214846487) (lf 1080949679992307723) (lf 8781623064364780814404) (lf 2214846487)) (node (lf 102816351084699) (lf 8265060165114212745244) (lf 102816351084699) (lf 102816351084699)) (node (lf 12691900407449987481624) (lf 136351925076026) (lf 12691900407449987481624) (lf 12691900407449987481624))) (node (node (lf 112710479093893) (lf 3211543) (lf 8781415873493153955862) (lf 112710479093893)) (node (lf 56628003282983) (lf 1116992772475125814) (lf 56628003282983) (lf 56628003282983)) (node (lf 14295801989) (lf 7822338313941447966760) (lf 14295801989) (lf 14295801989)) (node (lf 1008928926440472734) (lf 9150621011627589025888) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 14161191059) (lf 3227973) (lf 7674737332057157451802) (lf 14161191059)) (node (lf 11068316684945203691532) (lf 15704580202) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12249052440094493409292) (lf 116559775957036) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16040911047) (lf 765696607303057434) (lf 16040911047) (lf 16040911047))) (node (node (lf 48929945346057) (lf 3391859) (lf 7305793449980110340134) (lf 48929945346057)) (node (lf 12550856883) (lf 8265105198911463276568) (lf 12550856883) (lf 12550856883)) (node (lf 14295916739) (lf 9150620987438333214772) (lf 14295916739) (lf 14295916739)) (node (lf 62129856897071) (lf 7969930263337716285448) (lf 62129856897071) (lf 62129856897071)))) (node (node (node (lf 11074084997) (lf 1153058410315284696) (lf 7010438369321756573716) (lf 11074084997)) (node (lf 12819095703) (lf 1035920282600914984) (lf 8781650096957661364312) (lf 12819095703)) (node (lf 1564735) (lf 8855446047466539712540) (lf 1564735) (lf 1564735)) (node (lf 15101272217) (lf 9150639015030982262860) (lf 15101272217) (lf 15101272217))) (node (node (lf 385055) (lf 3211553) (lf 7305793441184017317910) (lf 385055)) (node (lf 1384489) (lf 1026932874555457612) (lf 1384489) (lf 1384489)) (node (lf 14430101703) (lf 8634040089182418419752) (lf 14430101703) (lf 14430101703)) (node (lf 123710025179345) (lf 131956831289446) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 99516071190675) (lf 3539277) (lf 7453250305681208459296) (lf 99516071190675)) (node (lf 1062946280693858444) (lf 8633778871607937433624) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465223) (lf 7822239241346715402292) (lf 5436465223) (lf 5436465223)) (node (lf 16712081639) (lf 972888578441543754) (lf 16712081639) (lf 16712081639))) (node (node (lf 119307280507017) (lf 3473789) (lf 8191237167718802685994) (lf 119307280507017)) (node (lf 4228309015) (lf 9150666008041444212760) (lf 4228309015) (lf 4228309015)) (node (lf 102762974726248130400518164) (lf 9150503894947532996662) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 202317723713616) (lf 8191020978444014092300) (lf 202317723713616) (lf 202317723713616)))) (node (node (node (lf 1122313) (lf 17248952545) (lf 7453340371076686266388) (lf 1122313)) (node (lf 725166411895472272) (lf 1116987273641295883) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 401441) (lf 6715389554328785485864) (lf 401441) (lf 401441)) (node (lf 122059885199514) (lf 9150611997831264501844) (lf 122059885199514) (lf 122059885199514))) (node (node (lf 1695903) (lf 3309867) (lf 8781623039076013375510) (lf 1695903)) (node (lf 11879653543) (lf 1117009264881107028) (lf 11879653543) (lf 11879653543)) (node (lf 14027366537) (lf 9150666016837537234984) (lf 14027366537) (lf 14027366537)) (node (lf 9445746397715736690848) (lf 1103463281961631756) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 7822230218758660702340) (lf 3277151) (lf 8781532972581023940640) (lf 7822230218758660702340)) (node (lf 11745452199) (lf 9150359763266782461976) (lf 11745452199) (lf 11745452199)) (node (lf 14966972615) (lf 7896125296833490157620) (lf 14966972615) (lf 14966972615)) (node (lf 1925227) (lf 5903633718300100444168) (lf 1925227) (lf 1925227))) (node (node (lf 102814874558611) (lf 774702701744422923) (lf 8191237171017337569328) (lf 102814874558611)) (node (lf 1107989974220062870) (lf 7527046286976412385308) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 103367511432038939215151174) (lf 8486511180285328752694) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974965) (lf 7674539165976971395084) (lf 974965) (lf 974965))))) (node (node (node (node (lf 286731) (lf 1108019663920054450) (lf 7231889365801174908940) (lf 286731)) (node (lf 121506572230805) (lf 819740903148535836) (lf 7969930293024530235454) (lf 121506572230805)) (node (lf 8120508441) (lf 8264961085922410414108) (lf 8120508441) (lf 8120508441)) (node (lf 53332287348821) (lf 9150548933142830039098) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 1155085) (lf 3195149) (lf 8191075027137100775446) (lf 1155085)) (node (lf 99517145063557) (lf 1116991671687872519) (lf 99517145063557) (lf 99517145063557)) (node (lf 11953868503918561476612) (lf 8412535045109425029160) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 53332690001951) (lf 8634112172065223917654) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 14026940553) (lf 3473723) (lf 8781415875692177211418) (lf 14026940553)) (node (lf 1053944578930204810) (lf 1080989262411497483) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 15772246211) (lf 7527109346167288709164) (lf 15772246211) (lf 15772246211)) (node (lf 15369543845) (lf 720657312494387220) (lf 15369543845) (lf 15369543845))) (node (node (lf 6715326495144419672198) (lf 3539307) (lf 8191147092427720228900) (lf 6715326495144419672198)) (node (lf 797232803100295312) (lf 102264782405656) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 132505178579089) (lf 8412724202890844700724) (lf 132505178579089) (lf 132505178579089)) (node (lf 15906726117) (lf 8191120055436793167880) (lf 15906726117) (lf 15906726117)))) (node (node (node (lf 873778601320824964) (lf 16712130775) (lf 8191237151226128269324) (lf 873778601320824964)) (node (lf 4228112411) (lf 10469212171) (lf 7969930297422576746566) (lf 4228112411)) (node (lf 102816283967642) (lf 8265096193911231774748) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101272279) (lf 8634031101774372962380) (lf 15101272279) (lf 15101272279))) (node (node (lf 7526974222789667537028) (lf 3326231) (lf 7453277321781414592534) (lf 7526974222789667537028)) (node (lf 88859811084653856798556166) (lf 954865381221548043) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907840311429) (lf 8855355982071061905448) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332690018385) (lf 131956428636256) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 12013756563) (lf 3227975) (lf 7674755346455666966554) (lf 12013756563)) (node (lf 130304007577771) (lf 16107233392) (lf 130304007577771) (lf 130304007577771)) (node (lf 121509793849485) (lf 9150593961442522431532) (lf 121509793849485) (lf 121509793849485)) (node (lf 15503777959) (lf 1103503965234642976) (lf 15503777959) (lf 15503777959))) (node (node (lf 48930482233365) (lf 3408249) (lf 8781541983078813581350) (lf 48930482233365)) (node (lf 3557187621) (lf 117657945423896) (lf 3557187621) (lf 3557187621)) (node (lf 14430134419) (lf 9150666023434607001652) (lf 14430134419) (lf 14430134419)) (node (lf 13503521126143398363182) (lf 5682263784414951669772) (lf 13503521126143398363182) (lf 13503521126143398363182)))) (node (node (node (lf 11074183301) (lf 1007677) (lf 6051225691885624573972) (lf 11074183301)) (node (lf 2214830105) (lf 1116985075893731368) (lf 2214830105) (lf 2214830105)) (node (lf 105015911309471) (lf 9150611967044938924060) (lf 105015911309471) (lf 105015911309471)) (node (lf 14967087307) (lf 8265105231896812109908) (lf 14967087307) (lf 14967087307))) (node (node (lf 1187979) (lf 3309861) (lf 8781532967083465801750) (lf 1187979)) (node (lf 3288670247) (lf 1117004867103031372) (lf 3288670247) (lf 3288670247)) (node (lf 8486466157489704943750) (lf 8634085125178692206632) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123710025113761) (lf 136355548954736) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 86321931657349) (lf 3260753) (lf 7674638256163890004000) (lf 86321931657349)) (node (lf 4228259887) (lf 6641584554839210524696) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 8486322028001467220020) (lf 6375989323) (lf 6375989323)) (node (lf 1892521) (lf 5903588682303826657288) (lf 1892521) (lf 1892521))) (node (node (lf 720660063086346376) (lf 85770966892555) (lf 7674755355251759988778) (lf 720660063086346376)) (node (lf 34638307581975) (lf 6641584557038233780252) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002018649834406084) (lf 8412670160794827784246) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17248952559) (lf 7231799293808627335180) (lf 17248952559) (lf 17248952559)))) (node (node (node (lf 9740061028098481635332) (lf 3195139) (lf 7674755343157132083220) (lf 9740061028098481635332)) (node (lf 1008894837821472912) (lf 837768496066019380) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5033730115) (lf 94569274638376) (lf 5033730115) (lf 5033730115)) (node (lf 6510321693) (lf 126458065109076) (lf 6510321693) (lf 6510321693))) (node (node (lf 1140957193) (lf 3440941) (lf 7010483408616565243930) (lf 1140957193)) (node (lf 11342749833) (lf 14227767307) (lf 11342749833) (lf 11342749833)) (node (lf 1777873) (lf 6862999537914772619308) (lf 1777873) (lf 1777873)) (node (lf 7181475939) (lf 720652914045222924) (lf 7181475939) (lf 7181475939))) (node (node (lf 30238650343447) (lf 3408225) (lf 7674755349754201849888) (lf 30238650343447)) (node (lf 16040452263) (lf 7896017195049270280216) (lf 16040452263) (lf 16040452263)) (node (lf 1712209) (lf 9150503893848021368884) (lf 1712209) (lf 1712209)) (node (lf 13355992209000575352874) (lf 7969669054559328321544) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 10671579283) (lf 918817896196046872) (lf 8781541988576371720240) (lf 10671579283)) (node (lf 3691421721) (lf 8486276978811053899804) (lf 3691421721) (lf 3691421721)) (node (lf 135804653084887) (lf 8486529194683838267446) (lf 135804653084887) (lf 135804653084887)) (node (lf 974899) (lf 6493974566855176880140) (lf 974899) (lf 974899))))) (node (node (node (node (lf 548899) (lf 958517) (lf 7969759128750899150860) (lf 548899)) (node (lf 121506572181645) (lf 954848891969896476) (lf 8781623061066245931070) (lf 121506572181645)) (node (lf 34638576050203) (lf 7527109337371195686940) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348761) (lf 8634103149472806371386) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 81000834017446539126980612) (lf 3211535) (lf 7305658333195195957270) (lf 81000834017446539126980612)) (node (lf 125905692565637) (lf 12080701492) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369543875) (lf 9150404808059149271080) (lf 15369543875) (lf 15369543875)) (node (lf 1576312102153994270) (lf 128657222615126) (lf 1576312102153994270) (lf 1576312102153994270))) (node (node (lf 7674638256168252833928) (lf 3375425) (lf 7231979445490303877146) (lf 7674638256168252833928)) (node (lf 33538393350187) (lf 15301927012) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535388921869) (lf 8855274919476792344620) (lf 44535388921869) (lf 44535388921869)) (node (lf 61029808136231) (lf 1103489670777962516) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7896026205551422750854) (lf 3285391) (lf 8781623046772594769956) (lf 7896026205551422750854)) (node (lf 1080961229026295952) (lf 112160387203096) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132506252353681) (lf 9150593965840568942644) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175177933) (lf 7969849198544423469064) (lf 16175177933) (lf 16175177933)))) (node (node (node (lf 2483101701) (lf 16577650871) (lf 8191264172823892541452) (lf 2483101701)) (node (lf 6375858207) (lf 819747500218302504) (lf 8781650087062056714310) (lf 6375858207)) (node (lf 4094124077) (lf 8855392004271011168284) (lf 4094124077) (lf 4094124077)) (node (lf 14564384921) (lf 9150548943038434689100) (lf 14564384921) (lf 14564384921))) (node (node (lf 139275) (lf 3293467) (lf 8781442895090918227990) (lf 139275)) (node (lf 100617059377319) (lf 1080966172666970123) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027664488512300269574) (lf 8265096200508301541416) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 53332555800609) (lf 9150639028225121796196) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 29139004497941) (lf 3162443) (lf 8191327230915257237530) (lf 29139004497941)) (node (lf 97318390243469) (lf 6346382606463792283672) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132676) (lf 125355869110316) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 135805726941383) (lf 936845487368699952) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 48930482233353) (lf 3506553) (lf 8191327237512327004198) (lf 48930482233353)) (node (lf 93091568025196665124454420) (lf 123155503644696) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48933972369477) (lf 8412553067204515938358) (lf 48933972369477) (lf 48933972369477)) (node (lf 1080995317913796814) (lf 6272559594774731063308) (lf 1080995317913796814) (lf 1080995317913796814)))) (node (node (node (lf 73735) (lf 2105581) (lf 6493974571253223391252) (lf 73735)) (node (lf 6509830169) (lf 810742500255236140) (lf 6509830169) (lf 6509830169)) (node (lf 105015844126878) (lf 9150620974244193681436) (lf 105015844126878) (lf 105015844126878)) (node (lf 14967005387) (lf 8412724220483030745172) (lf 14967005387) (lf 14967005387))) (node (node (lf 1695889) (lf 3260711) (lf 8781541974282720559126) (lf 1695889)) (node (lf 26940786647049) (lf 1008922874092453972) (lf 26940786647049) (lf 26940786647049)) (node (lf 14564335815) (lf 8634103139577201721384) (lf 14564335815) (lf 14564335815)) (node (lf 123709890896033) (lf 1103464381204840456) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 117108257235077) (lf 3424597) (lf 7674701306558673305632) (lf 117108257235077)) (node (lf 7449468971) (lf 8412471985918548705304) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 100067638165556) (lf 7449862223) (lf 7449862223)) (node (lf 2040037) (lf 7674476113383164837896) (lf 2040037) (lf 2040037))) (node (node (lf 972865490711134344) (lf 117656804573195) (lf 7969930282029413957674) (lf 972865490711134344)) (node (lf 105015642742935) (lf 8264898035527627112476) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834291348) (lf 116560447045686) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16175177937) (lf 8191029985643268849676) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 92919001391241) (lf 3326211) (lf 5903651740395191353366) (lf 92919001391241)) (node (lf 2886000675) (lf 954862086377865268) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 7896017203845363302440) (lf 13356277955) (lf 13356277955)) (node (lf 1843421) (lf 131955623329876) (lf 1843421) (lf 1843421))) (node (node (lf 2214731785) (lf 3178801) (lf 8781370839695903424538) (lf 2214731785)) (node (lf 32438747504683) (lf 1117010364392734806) (lf 32438747504683) (lf 32438747504683)) (node (lf 972891882010476680) (lf 8412526040109193527340) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15369789635) (lf 1103473177566429196) (lf 15369789635) (lf 15369789635))) (node (node (lf 84022336846697872777953286) (lf 3375461) (lf 8781587015776552484896) (lf 84022336846697872777953286)) (node (lf 7583703087) (lf 8633886957998994522136) (lf 7583703087) (lf 7583703087)) (node (lf 62128917192721) (lf 8412670159695316156468) (lf 62128917192721) (lf 62128917192721)) (node (lf 130307900334283) (lf 7010483398720960593928) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 1286173) (lf 1008889888475185176) (lf 8781587024572645507120) (lf 1286173)) (node (lf 991287) (lf 6862999529118679597084) (lf 991287) (lf 991287)) (node (lf 118211661586583) (lf 9150639002936354357302) (lf 118211661586583) (lf 118211661586583)) (node (lf 811091) (lf 7674566187574735667212) (lf 811091) (lf 811091))))) (node (node (node (node (lf 1204357) (lf 2007221) (lf 7305703363693911605260) (lf 1204357)) (node (lf 990878240020267148) (lf 1026906486007955484) (lf 7969930296323065118788) (lf 990878240020267148)) (node (lf 94905178115550791936065562) (lf 8633913981795782049820) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526426865689) (lf 126456320278586) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 95118293082253) (lf 3326223) (lf 6494019608349008805910) (lf 95118293082253)) (node (lf 1026915284316102788) (lf 1008906381149601846) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 14295867589) (lf 8486340035802906968104) (lf 14295867589) (lf 14295867589)) (node (lf 123710025162959) (lf 8486529217773582450784) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1812127763) (lf 3506497) (lf 7305793443383040573466) (lf 1812127763)) (node (lf 33538393350181) (lf 15435874315) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132458639373) (lf 8265060173910305767468) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911075) (lf 1103503964429336596) (lf 16040911075) (lf 16040911075))) (node (node (lf 18143619768329) (lf 3441009) (lf 7453340380972290916390) (lf 18143619768329)) (node (lf 3959873587) (lf 8486457120597125791768) (lf 3959873587) (lf 3959873587)) (node (lf 5839151171) (lf 9150611980239078457396) (lf 5839151171) (lf 5839151171)) (node (lf 15906480301) (lf 7969885227341442498568) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 4630683653) (lf 1693419988264583256) (lf 8781587004781436207116) (lf 4630683653)) (node (lf 14966595743) (lf 963862688562855976) (lf 8781623067663315697738) (lf 14966595743)) (node (lf 499741) (lf 9150548916650155622428) (lf 499741) (lf 499741)) (node (lf 16711885013) (lf 125358016593996) (lf 16711885013) (lf 16711885013))) (node (node (lf 253963) (lf 3440925) (lf 7674701301061115166742) (lf 253963)) (node (lf 1035923583082487942) (lf 12483387450) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98531217821735768159698950) (lf 9150539916047970631720) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 12986944728738600517664) (lf 136354743648356) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 46732801122309) (lf 3342667) (lf 7453223284083444187168) (lf 46732801122309)) (node (lf 792728653582860428) (lf 7822122132363240767512) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854107422429315212) (lf 128654404042796) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9076870067985174806694) (lf 1103496270666399806) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 84122774184073) (lf 3375485) (lf 7969786166841337839658) (lf 84122774184073)) (node (lf 1098977826827436180) (lf 9150620972045170425880) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 102762974726248130400632900) (lf 7896125297933001785398) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1080995317645164718) (lf 7305577262904345001996) (lf 1080995317645164718) (lf 1080995317645164718)))) (node (node (node (lf 1122439) (lf 1941725) (lf 7969714097152671875092) (lf 1122439)) (node (lf 123705863954585) (lf 1008900880973791243) (lf 123705863954585) (lf 123705863954585)) (node (lf 516129) (lf 9150666010240467468316) (lf 516129) (lf 516129)) (node (lf 122060556353738) (lf 9150593983432754987092) (lf 122060556353738) (lf 122060556353738))) (node (node (lf 1302663) (lf 3162411) (lf 7969930271034297679894) (lf 1302663)) (node (lf 97318121824421) (lf 1053958870097805396) (lf 97318121824421) (lf 97318121824421)) (node (lf 14564253833) (lf 8855473075661373751336) (lf 14564253833) (lf 14564253833)) (node (lf 9445746397716005191888) (lf 1103490769484300296) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 117110136348821) (lf 3359063) (lf 7453367399271520305184) (lf 117110136348821)) (node (lf 11879702699) (lf 92369177608216) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 8633913994989921583156) (lf 16040730831) (lf 16040730831)) (node (lf 16712081577) (lf 5682263782215928414216) (lf 16712081577) (lf 16712081577))) (node (node (lf 10404098780955983101962) (lf 702645113813434392) (lf 7674701315354766327856) (lf 10404098780955983101962)) (node (lf 855784546461073558) (lf 92369446043676) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 52232775720983) (lf 8855401025763917086774) (lf 52232775720983) (lf 52232775720983)) (node (lf 17248952497) (lf 6272586616372495335436) (lf 17248952497) (lf 17248952497)))) (node (node (node (lf 106507) (lf 3383707) (lf 8191048005539336503318) (lf 106507)) (node (lf 55528357437477) (lf 1008905281906409524) (lf 55528357437477) (lf 55528357437477)) (node (lf 13624729795) (lf 8855247895680004816936) (lf 13624729795) (lf 13624729795)) (node (lf 15101305045) (lf 8634085150467459645526) (lf 15101305045) (lf 15101305045))) (node (node (lf 5436088337) (lf 3424565) (lf 7969741122048971030554) (lf 5436088337)) (node (lf 90068884532267569981440010) (lf 1026943867054456843) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12175328513094859710474) (lf 98967589650476) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1053968771944571074) (lf 1103486371706159116) (lf 1053968771944571074) (lf 1053968771944571074))) (node (node (lf 84023517546408279781031942) (lf 3506533) (lf 7231889378995314442276) (lf 84023517546408279781031942)) (node (lf 7583703081) (lf 7527091320773662916632) (lf 7583703081) (lf 7583703081)) (node (lf 14027448525) (lf 9150539922645040398388) (lf 14027448525) (lf 14027448525)) (node (lf 131407411765419) (lf 7010510420318724866056) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 18143888187405) (lf 1026904287253135384) (lf 7969876249829001691198) (lf 18143888187405)) (node (lf 434217) (lf 8412526031313100505116) (lf 434217) (lf 434217)) (node (lf 135804116066455) (lf 136351656640566) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007251) (lf 7453223273088327909388) (lf 2007251) (lf 2007251)))))) (node (node (node (node (node (lf 286725) (lf 1859795) (lf 7453232280287582666764) (lf 286725)) (node (lf 88521223397525) (lf 10201686040) (lf 8781541996272953114686) (lf 88521223397525)) (node (lf 335897) (lf 6863008536317934354460) (lf 335897) (lf 335897)) (node (lf 9076798002144061472918) (lf 8634031091878768312378) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 1269899) (lf 3293449) (lf 7305631311597431685142) (lf 1269899)) (node (lf 99517413531813) (lf 1053941277911760948) (lf 99517413531813) (lf 99517413531813)) (node (lf 8338874188302428700867) (lf 7822239234749645635624) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832738461) (lf 8634103164865969160278) (lf 14832738461) (lf 14832738461))) (node (node (lf 14026940557) (lf 3277113) (lf 7674611231267590848538) (lf 14026940557)) (node (lf 837765199746654346) (lf 1117015862219309152) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 129206375243971) (lf 8412535047308448284716) (lf 129206375243971) (lf 129206375243971)) (node (lf 1603345245796859940) (lf 972854493581082636) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 100615985488019) (lf 3441003) (lf 7453277329477995986980) (lf 100615985488019)) (node (lf 132503030833321) (lf 9150404799263056248856) (lf 132503030833321) (lf 132503030833321)) (node (lf 14027432081) (lf 8855401024664405458996) (lf 14027432081) (lf 14027432081)) (node (lf 1062978719843958954) (lf 8781397851398063046664) (lf 1062978719843958954) (lf 1062978719843958954)))) (node (node (node (lf 1204363) (lf 7986798679) (lf 7674701295563557027852) (lf 1204363)) (node (lf 4228128799) (lf 1116978478555529244) (lf 7674755370644922777670) (lf 4228128799)) (node (lf 104466155454634) (lf 8486421093999130017820) (lf 104466155454634) (lf 104466155454634)) (node (lf 14564384981) (lf 8265096220299510841420) (lf 14564384981) (lf 14564384981))) (node (node (lf 112711552835717) (lf 3227927) (lf 7010555464011580047382) (lf 112711552835717)) (node (lf 56628540153895) (lf 12214919222) (lf 56628540153895) (lf 56628540153895)) (node (lf 15369543813) (lf 7896125290236420390952) (lf 15369543813) (lf 15369543813)) (node (lf 1843297) (lf 9150639026026098540640) (lf 1843297) (lf 1843297))) (node (node (lf 10403111059) (lf 3260741) (lf 7969885237237047148570) (lf 10403111059)) (node (lf 11068316686594672459788) (lf 15704342539) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912724082885) (lf 8412679162496524402732) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911015) (lf 909811795379175450) (lf 16040911015) (lf 16040911015))) (node (node (lf 5972893719) (lf 3473779) (lf 8191237165519779430438) (lf 5972893719)) (node (lf 12282388627) (lf 8412679151501408124952) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 126455917625396) (lf 14295916691) (lf 14295916691)) (node (lf 61030076833839) (lf 8781623031379431981064) (lf 61030076833839) (lf 61030076833839)))) (node (node (node (lf 10000375941) (lf 1007723) (lf 7674521155976508391444) (lf 10000375941)) (node (lf 14966579351) (lf 1053934681110429736) (lf 14966579351) (lf 14966579351)) (node (lf 4228341815) (lf 9150593952646429409308) (lf 4228341815) (lf 4228341815)) (node (lf 136904298930329) (lf 128656551526476) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 647199) (lf 3244321) (lf 7453367393773962166294) (lf 647199)) (node (lf 26940786663461) (lf 1053954470104891403) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503909063) (lf 9150548923247225389096) (lf 15503909063) (lf 15503909063)) (node (lf 141302345490649) (lf 136354877866086) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 117108257235091) (lf 3178833) (lf 8191120068630932701216) (lf 117108257235091)) (node (lf 1433647) (lf 9150287705672744402968) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 7896026217641687826484) (lf 6376005711) (lf 6376005711)) (node (lf 1974503) (lf 1103503968992739416) (lf 1974503) (lf 1974503))) (node (node (lf 88520954912905) (lf 3506557) (lf 7674737340853250474026) (lf 88520954912905)) (node (lf 3691307031) (lf 131951596797976) (lf 3691307031) (lf 3691307031)) (node (lf 119311307530389) (lf 112162400469046) (lf 119311307530389) (lf 119311307530389)) (node (lf 202317723713584) (lf 8781316788803793485836) (lf 202317723713584) (lf 202317723713584)))) (node (node (node (lf 79790579942186610048679940) (lf 141303889133792) (lf 7674701299961603538964) (lf 79790579942186610048679940)) (node (lf 8264866511433774596240) (lf 1116987274916986924) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1441185969645944864) (lf 7822194198753371848744) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1810525) (lf 125358553464916) (lf 1810525) (lf 1810525))) (node (node (lf 1695919) (lf 3326251) (lf 8781650060673777647638) (lf 1695919)) (node (lf 11342766217) (lf 1117009263874179083) (lf 11342766217) (lf 11342766217)) (node (lf 1777861) (lf 131952670539816) (lf 1777861) (lf 1777861)) (node (lf 9445746396616225063072) (lf 666609718919331852) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 7822230220957683957892) (lf 3318163) (lf 7674737335355692335136) (lf 7822230220957683957892)) (node (lf 12819226795) (lf 94568200896536) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 8265060178308352278580) (lf 16040714439) (lf 16040714439)) (node (lf 61030076604459) (lf 7010438362724686807048) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10537361555) (lf 810731504870522904) (lf 7674737344151785357360) (lf 10537361555)) (node (lf 9076653868811560468630) (lf 7822194192156302082076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151126) (lf 8855446061760190873654) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007735) (lf 8781343810401557757964) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 548875) (lf 991349) (lf 7305676342096147333132) (lf 548875)) (node (lf 88521223348365) (lf 819740903416971292) (lf 8191291221909447508030) (lf 88521223348365)) (node (lf 11511308763640348606488) (lf 8412535038512355262492) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 66526426882133) (lf 117660227125306) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 42334217805837) (lf 3244301) (lf 8781370837496880168982) (lf 42334217805837)) (node (lf 125906229469349) (lf 1116991672695062580) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953940565910645915652) (lf 8486322021404397453352) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 12913153249393488019486) (lf 9150621006130030886998) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 11879587985) (lf 3522875) (lf 7305703371390492999706) (lf 11879587985)) (node (lf 1053944579064422538) (lf 1117018060974129252) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8634004080183119200394) (lf 8264979109117012951084) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9003074083391570215076) (lf 1103473178103300116) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7895918115861830975622) (lf 3162479) (lf 7453340379872779288612) (lf 7895918115861830975622)) (node (lf 1080961229026328744) (lf 7822338305145354944536) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16175079633) (lf 8486511179185817124916) (lf 16175079633) (lf 16175079633)) (node (lf 15906726093) (lf 8781415865796572561416) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 1089541) (lf 16712130743) (lf 7674737324360576057356) (lf 1089541)) (node (lf 6375596059) (lf 774711497837576203) (lf 8191291226307494019142) (lf 6375596059)) (node (lf 855786745484361882) (lf 8412670146501176623132) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136904298930391) (lf 9150539935839179931724) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 7527046280383705464964) (lf 3195163) (lf 7674638250666331865110) (lf 7527046280383705464964)) (node (lf 88859811120682653817520134) (lf 1026922976333217803) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377182341) (lf 9150503887250951602216) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332690018337) (lf 136354475212896) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 14161240211) (lf 3260743) (lf 7969930273233320935450) (lf 14161240211)) (node (lf 95119232770189) (lf 16644104312) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301325) (lf 123156845821996) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407143526599) (lf 792723702625468452) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1677893641) (lf 3424633) (lf 8781559997477323096102) (lf 1677893641)) (node (lf 3557187605) (lf 8412724187497681911832) (lf 3557187605) (lf 3557187605)) (node (lf 1728707) (lf 131953475846196) (lf 1728707) (lf 1728707)) (node (lf 13503516619794991923246) (lf 5903624713299868942348) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 13221666949) (lf 761917) (lf 7010456383720266088468) (lf 13221666949)) (node (lf 53328528777241) (lf 11274616839) (lf 53328528777241) (lf 53328528777241)) (node (lf 860289795624386718) (lf 125354795368476) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14967087259) (lf 8855401042256591503444) (lf 14967087259) (lf 14967087259))) (node (node (lf 1187975) (lf 3162407) (lf 7453376400973216923670) (lf 1187975)) (node (lf 26940786663433) (lf 963886877818667092) (lf 26940786663433) (lf 26940786663433)) (node (lf 14564253893) (lf 8855446054063609479208) (lf 14564253893) (lf 14564253893)) (node (lf 141302345490593) (lf 134701986570288) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 99516339658901) (lf 3293521) (lf 7969786161343779700768) (lf 99516339658901)) (node (lf 7449485359) (lf 6715371531134182948888) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 8633895980591412068404) (lf 7449731147) (lf 7449731147)) (node (lf 16712081637) (lf 6272523563778688778248) (lf 16712081637) (lf 16712081637))) (node (node (lf 7969714099905612644488) (lf 92368036757515) (lf 7969903260431649685546) (lf 7969714099905612644488)) (node (lf 105015642841255) (lf 6715371533333206204444) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002018649834406036) (lf 8486457137089800208438) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175194321) (lf 7305586270103599759372) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 9740061028098951421958) (lf 3227907) (lf 7969930269934786052116) (lf 9740061028098951421958)) (node (lf 1008894837687255184) (lf 918833289358835764) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 5033746499) (lf 6715425583125804515368) (lf 5033746499) (lf 5033746499)) (node (lf 6241820749) (lf 9150639019429028773972) (lf 6241820749) (lf 6241820749))) (node (node (lf 2214731789) (lf 3457325) (lf 7305631313796454940698) (lf 2214731789)) (node (lf 11879653513) (lf 1008923973335646294) (lf 11879653513) (lf 11879653513)) (node (lf 14564335753) (lf 7527082324569524437036) (lf 14564335753) (lf 14564335753)) (node (lf 7181492323) (lf 1103469879031496716) (lf 7181492323) (lf 7181492323))) (node (node (lf 47830836387863) (lf 3440993) (lf 8781559994178788212768) (lf 47830836387863)) (node (lf 16040583343) (lf 8264952076524132401176) (lf 16040583343) (lf 16040583343)) (node (lf 62128917192783) (lf 112162266251316) (lf 62128917192783) (lf 62128917192783)) (node (lf 13355992207350703931434) (lf 5903651732698609958920) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 12550660251) (lf 954846692946640920) (lf 8781560002974881234992) (lf 12550660251)) (node (lf 8120623157) (lf 9150359765465805717532) (lf 8120623157) (lf 8120623157)) (node (lf 122610110881943) (lf 9150611981338590085174) (lf 122610110881943) (lf 122610110881943)) (node (lf 1007715) (lf 7010483400919983849484) (lf 1007715) (lf 1007715))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2040053) (lf 8191120057635816423436) (lf 77978150488493595035746308)) (node (lf 720662262378037388) (lf 954848892238331932) (lf 7674737355146901635140) (lf 720662262378037388)) (node (lf 32439015923739) (lf 7822257242551085383708) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426882073) (lf 9150611983537613340730) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 81000834017453136398098442) (lf 3244303) (lf 7453232285785140805654) (lf 81000834017453136398098442)) (node (lf 125906229436549) (lf 12080021515) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289283) (lf 100066832859176) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321431) (lf 9150666042126304673878) (lf 15101321431) (lf 15101321431))) (node (node (lf 1204243) (lf 3408193) (lf 7674701303260138422298) (lf 1204243)) (node (lf 26941055131661) (lf 15301640203) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 9150422824656682041388) (lf 42336231399437) (lf 42336231399437)) (node (lf 65427854647335) (lf 1103490770289606676) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1253401) (lf 3309935) (lf 7453277330577507614758) (lf 1253401)) (node (lf 1080961228892078224) (lf 7896161310237346398232) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8855446076609906966672) (lf 123157382692916) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175177901) (lf 8781505937789120135176) (lf 16175177901) (lf 16175177901)))) (node (node (node (lf 4630585349) (lf 1117028512710705334) (lf 8781559983183671934988) (lf 4630585349)) (node (lf 10805829787) (lf 819747500486737960) (lf 7969930299621600002122) (lf 10805829787)) (node (lf 4094124061) (lf 9150539909450900865052) (lf 4094124061) (lf 4094124061)) (node (lf 136903762043033) (lf 9150593979034708475980) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 253969) (lf 3326235) (lf 7231979443291280621590) (lf 253969)) (node (lf 127005875314855) (lf 1116994971498381370) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027736546106338197510) (lf 8412670153098246389800) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 53332555735073) (lf 128658162139236) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 46731190542357) (lf 3195211) (lf 8781623041275036631066) (lf 46731190542357)) (node (lf 130304007577765) (lf 6641530511643681980440) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117504253868195217548) (lf 8634112148975479734316) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 135805726941351) (lf 936845487771353136) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5972959257) (lf 3539321) (lf 8781623047872106397734) (lf 5972959257)) (node (lf 99517816152213) (lf 9150611964845915668504) (lf 99517816152213) (lf 99517816152213)) (node (lf 46734814781461) (lf 9150422830154240180278) (lf 46734814781461) (lf 46734814781461)) (node (lf 1080995317913796782) (lf 6493920523659648335884) (lf 1080995317913796782) (lf 1080995317913796782)))) (node (node (node (lf 188423) (lf 2105565) (lf 7010483405318030360596) (lf 188423)) (node (lf 87046200935750735069642768) (lf 837764092583575563) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105015575691422) (lf 126454307012636) (lf 105015575691422) (lf 105015575691422)) (node (lf 14967005339) (lf 8486511196778003169364) (lf 14967005339) (lf 14967005339))) (node (node (lf 1302667) (lf 3309863) (lf 7674755344256643710998) (lf 1302667)) (node (lf 2751766537) (lf 1026937272333533268) (lf 2751766537) (lf 2751766537)) (node (lf 1712327) (lf 9150611973642008690728) (lf 1712327) (lf 1712327)) (node (lf 141302345441489) (lf 1103473177297993736) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 117110136316053) (lf 3473749) (lf 7969849211738563002400) (lf 117110136316053)) (node (lf 4228243495) (lf 8486258962213521129496) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 7822257255745224917044) (lf 14027448523) (lf 14027448523)) (node (lf 16711983273) (lf 7969624018563054534664) (lf 16711983273) (lf 16711983273))) (node (node (lf 972865490711117960) (lf 123154362793995) (lf 8191291210914331230250) (lf 972865490711117960)) (node (lf 135802505322663) (lf 8412471988117571960860) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761367) (lf 8265105215404137693238) (lf 1761367) (lf 1761367)) (node (lf 16175177905) (lf 8781325796003048243212) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 10268844169) (lf 3350935) (lf 6493947550754970746902) (lf 10268844169)) (node (lf 1351717) (lf 963869285364187188) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 8264952085320225423400) (lf 13624713411) (lf 13624713411)) (node (lf 1810645) (lf 136353669906516) (lf 1810645) (lf 1810645))) (node (node (lf 3288473609) (lf 3244337) (lf 6272631660065350516762) (lf 3288473609)) (node (lf 58827831877675) (lf 1117010364661170262) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 8486313016404165951532) (lf 1663051) (lf 1663051)) (node (lf 15772475619) (lf 765688910721662988) (lf 15772475619) (lf 15772475619))) (node (node (lf 84023517438318590189256710) (lf 3391845) (lf 8781623044573571514400) (lf 84023517438318590189256710)) (node (lf 3288703017) (lf 8855247886883911794712) (lf 3288703017) (lf 3288703017)) (node (lf 12396644407632502292496) (lf 8486457135990288580660) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 130307900137643) (lf 7969714090555602108424) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 18143888236565) (lf 1008889885857349643) (lf 8191327243009885143088) (lf 18143888236565)) (node (lf 3691323417) (lf 7527082315773431414812) (lf 3691323417) (lf 3691323417)) (node (lf 135804653068487) (lf 128655075131446) (lf 135804653068487) (lf 135804653068487)) (node (lf 811059) (lf 7969714092754625363980) (lf 811059) (lf 811059))))) (node (node (node (node (lf 1597573) (lf 2023543) (lf 7453277316283856453644) (lf 1597573)) (node (lf 990879889489035404) (lf 1026906483658555403) (lf 8191291225207982391364) (lf 990879889489035404)) (node (lf 105015911276715) (lf 9150422815860589019164) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769369) (lf 8855491099955487916090) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 112710479126669) (lf 3195157) (lf 7231889371298733047830) (lf 112710479126669)) (node (lf 1026919682362613892) (lf 1008906381418037302) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 15369609413) (lf 8633913988392851816488) (lf 15369609413) (lf 15369609413)) (node (lf 123710025162911) (lf 8634103170363527299168) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 10134659219) (lf 3522881) (lf 7674728324857902694426) (lf 10134659219)) (node (lf 26941055082509) (lf 1080992560946429963) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249052440094493458500) (lf 9150503889449974857772) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 15504007367) (lf 999880489391865876) (lf 15504007367) (lf 15504007367))) (node (node (lf 2214797335) (lf 3457393) (lf 7969849215037097885734) (lf 2214797335)) (node (lf 12282405043) (lf 8634031073187070640152) (lf 12282405043) (lf 12282405043)) (node (lf 5839151123) (lf 125356405981236) (lf 5839151123) (lf 5839151123)) (node (lf 8855504637150434525356) (lf 8191246156226359771144) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 4630814725) (lf 17249018103) (lf 8781623033578455236620) (lf 4630814725)) (node (lf 10671579287) (lf 1008898684568207400) (lf 8191327260602071187536) (lf 10671579287)) (node (lf 4094074925) (lf 8412724189696705167388) (lf 4094074925) (lf 4094074925)) (node (lf 14564368537) (lf 8634112166567665778764) (lf 14564368537) (lf 14564368537))) (node (node (lf 385035) (lf 3473693) (lf 7969849206241004863510) (lf 385035)) (node (lf 1035927981128999046) (lf 954875280517398604) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 13893165251) (lf 116559507521576) (lf 13893165251) (lf 13893165251)) (node (lf 12986944728738600452128) (lf 8855491124144743727206) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 83417800140907063963435012) (lf 3375437) (lf 7010510433512864399392) (lf 83417800140907063963435012)) (node (lf 1062946280693907620) (lf 7895909108658213191704) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898083468) (lf 9150666019036560490540) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16711999717) (lf 936853184352747582) (lf 16711999717) (lf 16711999717))) (node (node (lf 119307280507029) (lf 3391869) (lf 7969849217236121141290) (lf 119307280507029)) (node (lf 134152566636692) (lf 126454038577176) (lf 134152566636692) (lf 134152566636692)) (node (lf 102762974726248130400632852) (lf 8265060179407863906358) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1076488969238724782) (lf 7453151215494289850380) (lf 1076488969238724782) (lf 1076488969238724782)))) (node (node (node (lf 1237127) (lf 140753864851676) (lf 8191075026037589147668) (lf 1237127)) (node (lf 88521223381137) (lf 1026915279751708683) (lf 88521223381137) (lf 88521223381137)) (node (lf 4228259873) (lf 131951865233436) (lf 4228259873) (lf 4228259873)) (node (lf 122060556353690) (lf 123159530176596) (lf 122060556353690) (lf 122060556353690))) (node (node (lf 1433735) (lf 3195179) (lf 8191291199919214952470) (lf 1433735)) (node (lf 92919941079177) (lf 1053958868151468043) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630345) (lf 126455112319016) (lf 1630345) (lf 1630345)) (node (lf 8302034753247350751392) (lf 972852294557827080) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 117110136283269) (lf 3277145) (lf 7674728328156437577760) (lf 117110136283269)) (node (lf 11879702695) (lf 6641602569237720039448) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 8855274923874838855732) (lf 13893198023) (lf 13893198023)) (node (lf 1974441) (lf 5903624711100845686792) (lf 1974441) (lf 1974441))) (node (node (lf 10404224882845061103626) (lf 756688309341978648) (lf 7969849220534656024624) (lf 10404224882845061103626)) (node (lf 1107989974220161190) (lf 6641602571436743295004) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 48934106488855) (lf 9150548930943806783542) (lf 48934106488855) (lf 48934106488855)) (node (lf 16174948529) (lf 7010456379322219577356) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 221195) (lf 3178761) (lf 8781343815899115896854) (lf 221195)) (node (lf 55528894308389) (lf 1026919680147488820) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161600707) (lf 9150395800859894513704) (lf 14161600707) (lf 14161600707)) (node (lf 15101305037) (lf 8855446079352376918102) (lf 15101305037) (lf 15101305037))) (node (node (lf 5436219409) (lf 3473717) (lf 6494019610548032061466) (lf 5436219409)) (node (lf 102816082665643) (lf 1053965467167572064) (lf 102816082665643) (lf 102816082665643)) (node (lf 12175328513094792527882) (lf 6863008545114027376684) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1876069) (lf 855760903269236748) (lf 1876069) (lf 1876069))) (node (node (lf 100615582834835) (lf 3539301) (lf 7453250307880231714852) (lf 100615582834835)) (node (lf 91882494582086001678942224) (lf 7822239225953552613400) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709085573325) (lf 116560312827956) (lf 123709085573325) (lf 123709085573325)) (node (lf 129207851638955) (lf 7231871349203642138632) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 85837127663781805736280084) (lf 1053925882802143243) (lf 8781532989073698357310) (lf 85837127663781805736280084)) (node (lf 434201) (lf 8486313007608072929308) (lf 434201) (lf 434201)) (node (lf 9076798002144061571270) (lf 7822338323837052616762) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007219) (lf 7969732107153134878732) (lf 2007219) (lf 2007219)))))) (node (node (node (node (node (lf 548869) (lf 1859763) (lf 8191102043237306908684) (lf 548869)) (node (lf 88521223397517) (lf 774704900767711243) (lf 7969903271426765963326) (lf 88521223397517)) (node (lf 991273) (lf 7527091322972686172188) (lf 991273) (lf 991273)) (node (lf 9076798001593970114710) (lf 9150539925943575281722) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 1400971) (lf 3326217) (lf 7674566193072293806102) (lf 1400971)) (node (lf 95119098552453) (lf 1053941275965161483) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 7896026211044618059816) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 9150611998930776129622) (lf 1826911) (lf 1826911))) (node (node (lf 10805715081) (lf 3359035) (lf 7969759136447480545306) (lf 10805715081)) (node (lf 1053937981860438154) (lf 15033491552) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15772262603) (lf 9150404810258172526636) (lf 15772262603) (lf 15772262603)) (node (lf 15369789605) (lf 1103503963892465676) (lf 15369789605) (lf 15369789605))) (node (node (lf 118209782145171) (lf 3457387) (lf 7674638258362913259556) (lf 118209782145171)) (node (lf 132503030833297) (lf 100065759117336) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353741) (lf 9150548929844295155764) (lf 132506252353741) (lf 132506252353741)) (node (lf 1071985919098699946) (lf 7231889363602151653384) (lf 1071985919098699946) (lf 1071985919098699946)))) (node (node (node (lf 1597579) (lf 7986798647) (lf 7969849200743446724620) (lf 1597579)) (node (lf 6375612447) (lf 1116978478823964700) (lf 8191264204709729747014) (lf 6375612447)) (node (lf 104466155454618) (lf 9150503880653881835548) (lf 104466155454618) (lf 104466155454618)) (node (lf 136903762043093) (lf 8412670172889455689804) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 112711552966797) (lf 3277079) (lf 7231916392896497319958) (lf 112711552966797)) (node (lf 56628540203047) (lf 12214255627) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377247941) (lf 8265060171711282511912) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332690051161) (lf 128657893703776) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 12013723795) (lf 3162439) (lf 8191246166121964421146) (lf 12013723795)) (node (lf 97318390292645) (lf 15704612970) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 117659287601196) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781959) (lf 855771898385514528) (lf 16577781959) (lf 16577781959))) (node (node (lf 18143619751945) (lf 3252619) (lf 8781532975879558823974) (lf 18143619751945)) (node (lf 12550824083) (lf 8486466127796380549144) (lf 12550824083) (lf 12550824083)) (node (lf 1761491) (lf 9150639001836842729524) (lf 1761491) (lf 1761491)) (node (lf 110620845065368920025317422) (lf 8781650052977196253192) (lf 110620845065368920025317422) (lf 110620845065368920025317422)))) (node (node (node (lf 11074117765) (lf 1007675) (lf 7969669061156398088212) (lf 11074117765)) (node (lf 14966841503) (lf 1080956277062172683) (lf 14966841503) (lf 14966841503)) (node (lf 11732412989545260630046) (lf 123155772080156) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16711884953) (lf 9150666036628746534988) (lf 16711884953) (lf 16711884953))) (node (node (lf 647215) (lf 3277089) (lf 7674728322658879438870) (lf 647215)) (node (lf 2751782949) (lf 1053954472319729740) (lf 2751782949) (lf 2751782949)) (node (lf 127007486173379) (lf 117659019165736) (lf 127007486173379) (lf 127007486173379)) (node (lf 123710025179297) (lf 9150666053121420951658) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 99516339626131) (lf 3211601) (lf 7231916398394055458848) (lf 99516339626131)) (node (lf 3288719403) (lf 85772107743256) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 8264961099116549947444) (lf 7449747535) (lf 7449747535)) (node (lf 16175128745) (lf 5460866824533992112136) (lf 16175128745) (lf 16175128745))) (node (node (lf 119307817394325) (lf 3539325) (lf 7969885246033140170794) (lf 119307817394325)) (node (lf 7986405415) (lf 136349643374616) (lf 7986405415) (lf 7986405415)) (node (lf 121510599237781) (lf 7896161326730020814902) (lf 121510599237781) (lf 121510599237781)) (node (lf 202317723467824) (lf 5903633720499123699724) (lf 202317723467824) (lf 202317723467824)))) (node (node (node (lf 9739988966106397196292) (lf 3162371) (lf 7969849205141493235732) (lf 9739988966106397196292)) (node (lf 1008894837821505688) (lf 11543085067) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1597507) (lf 8264916056523206393896) (lf 1597507) (lf 1597507)) (node (lf 6510321749) (lf 8634112170965712289876) (lf 6510321749) (lf 6510321749))) (node (node (lf 7600842271574581133446) (lf 3375405) (lf 6051252716781923729434) (lf 7600842271574581133446)) (node (lf 97318121808009) (lf 1117009265149542484) (lf 97318121808009) (lf 97318121808009)) (node (lf 14564237449) (lf 136350717116456) (lf 14564237449) (lf 14564237449)) (node (lf 1859683) (lf 1103464381473275916) (lf 1859683) (lf 1859683))) (node (node (lf 7822230220957885309060) (lf 3342687) (lf 7969885240535582031904) (lf 7822230220957885309060)) (node (lf 16040452267) (lf 7527082313574408159256) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 8412634130898297126964) (lf 16040845519) (lf 16040845519)) (node (lf 13355992209000575549514) (lf 7231799291609604079624) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 12550643867) (lf 810731505138958360) (lf 7969885249331675054128) (lf 12550643867)) (node (lf 450613) (lf 7895981168451274506268) (lf 450613) (lf 450613)) (node (lf 119311441748119) (lf 9150593966940080570422) (lf 119311441748119) (lf 119311441748119)) (node (lf 974947) (lf 6051252709085342334988) (lf 974947) (lf 974947))))) (node (node (node (node (lf 286739) (lf 958565) (lf 7453250294686092181516) (lf 286739)) (node (lf 121506840682645) (lf 837755296490422283) (lf 8781587032269226901566) (lf 121506840682645)) (node (lf 1531963) (lf 9150404801462079504412) (lf 1531963) (lf 1531963)) (node (lf 48934106603545) (lf 9150593969139103825978) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 80999653353768227677749252) (lf 3326221) (lf 7010510428015306260502) (lf 80999653353768227677749252)) (node (lf 99517413499013) (lf 1116991671687872523) (lf 99517413499013) (lf 99517413499013)) (node (lf 13758931139) (lf 8633895973994342301736) (lf 13758931139) (lf 13758931139)) (node (lf 1576312652513787934) (lf 126458199326806) (lf 1576312652513787934) (lf 1576312652513787934))) (node (node (lf 14027071633) (lf 3277119) (lf 7674638252865355120666) (lf 14027071633)) (node (lf 1417261) (lf 1117018059967332363) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 8412553061706957799468) (lf 1679437) (lf 1679437)) (node (lf 1892455) (lf 1103478675661520916) (lf 1892455) (lf 1892455))) (node (node (lf 7896026202252887867526) (lf 3244399) (lf 7969849213937586257956) (lf 7896026202252887867526)) (node (lf 8855234388183685070992) (lf 8265060162915189489688) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 15101206673) (lf 8634085131775761973300) (lf 15101206673) (lf 15101206673)) (node (lf 15906726061) (lf 7453277314084833198088) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 872488965) (lf 16577781975) (lf 8781541968785162420236) (lf 872488965)) (node (lf 4228112407) (lf 810740300963545128) (lf 8781587036667273412678) (lf 4228112407)) (node (lf 499771) (lf 8486457122796149047324) (lf 499771) (lf 499771)) (node (lf 123709622509721) (lf 116561923440716) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 7527046286980976582794) (lf 3244315) (lf 7969786155846221561878) (lf 7527046286980976582794)) (node (lf 88859811120685952419553286) (lf 1053944574500093963) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8412670172895966150788) (lf 112161460944936) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 53332689952801) (lf 9150621013826612281444) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7748434236364146507923) (lf 3293511) (lf 8191291202118238208026) (lf 7748434236364146507923)) (node (lf 130303739125925) (lf 16644137080) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323533) (lf 8486529189186280128556) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407143526567) (lf 909817292937314340) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5972893717) (lf 3449251) (lf 7969930279830390702118) (lf 5972893717)) (node (lf 4094074917) (lf 8486511163792654336024) (lf 4094074917) (lf 4094074917)) (node (lf 1728659) (lf 136351522422836) (lf 1728659) (lf 1728659)) (node (lf 132507192090831) (lf 6051198665889813790732) (lf 132507192090831) (lf 132507192090831)))) (node (node (node (lf 13221798021) (lf 1711434936395464764) (lf 6051252713483388846100) (lf 13221798021)) (node (lf 53328528777233) (lf 11275395112) (lf 53328528777233) (lf 53328528777233)) (node (lf 105015844192430) (lf 8634112140179386712092) (lf 105015844192430) (lf 105015844192430)) (node (lf 14832787659) (lf 9150548947436481200212) (lf 14832787659) (lf 14832787659))) (node (node (lf 1302673) (lf 3211559) (lf 7674737329858134196246) (lf 1302673)) (node (lf 2751782921) (lf 1008922873824018516) (lf 2751782921) (lf 2751782921)) (node (lf 1630405) (lf 9150593959243499175976) (lf 1630405) (lf 1630405)) (node (lf 123709890961617) (lf 1103458883646619656) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 117108525703317) (lf 3342673) (lf 8191147090228696973344) (lf 117108525703317)) (node (lf 3154468903) (lf 7822176175558769311768) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 8855256909476329340980) (lf 6375989319) (lf 6375989319)) (node (lf 1974501) (lf 7231754255613330292744) (lf 1974501) (lf 1974501))) (node (node (lf 972865490711134356) (lf 98965106622475) (lf 8191264189316566958122) (lf 972865490711134356)) (node (lf 105015642841239) (lf 7527028272577902870556) (lf 105015642841239) (lf 105015642841239)) (node (lf 9002984002601856041108) (lf 8855392018564662329398) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175194289) (lf 7453160222693544607756) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 10268778629) (lf 3252619) (lf 8191291198819703324692) (lf 10268778629)) (node (lf 2617548835) (lf 954862086109429812) (lf 2617548835) (lf 2617548835)) (node (lf 5570617411) (lf 7527082322370501181480) (lf 5570617411) (lf 5570617411)) (node (lf 6241820701) (lf 128657088397396) (lf 6241820701) (lf 6241820701))) (node (node (lf 3288473613) (lf 3506477) (lf 7674566195271317061658) (lf 3288473613)) (node (lf 792726454291169416) (lf 1008923970718318603) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1712265) (lf 7822230229749414133804) (lf 1712265) (lf 1712265)) (node (lf 15504023779) (lf 720652914447876108) (lf 15504023779) (lf 15504023779))) (node (node (lf 47832447000599) (lf 3490145) (lf 7969930276531855818784) (lf 47832447000599)) (node (lf 8781505959783715651750) (lf 8412526029114077249560) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192781) (lf 7896161325630509187124) (lf 62128917192781) (lf 62128917192781)) (node (lf 131407546245347) (lf 6272586614173472079880) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 12550627475) (lf 954846693215076376) (lf 7969930285327948841008) (lf 12550627475)) (node (lf 450601) (lf 94568469331996) (lf 450601) (lf 450601)) (node (lf 119311441649815) (lf 125356540198966) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007699) (lf 7231844329804901122060) (lf 1007699) (lf 1007699))))) (node (node (node (node (lf 1106053) (lf 2007269) (lf 8781415867995595816972) (lf 1106053)) (node (lf 990879889489084564) (lf 1008892087498440732) (lf 8781541999571487998020) (lf 990879889489084564)) (node (lf 94905178124558541550665770) (lf 8264979100320919928860) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526963769429) (lf 125356808634426) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 81000834017453136196747268) (lf 3260687) (lf 7969741119849947774998) (lf 81000834017453136196747268)) (node (lf 810742502202318980) (lf 954863185621057590) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 125907840311491) (lf 7527109343968265453608) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101321423) (lf 131955757547606) (lf 15101321423) (lf 15101321423))) (node (node (lf 1543675923) (lf 3440961) (lf 7969849208440028119066) (lf 1543675923)) (node (lf 33538124898341) (lf 1117019160754192486) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132727140421) (lf 102266124582956) (lf 51132727140421) (lf 51132727140421)) (node (lf 13208400242012121219110) (lf 1103496267847827476) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 13745439023113) (lf 3342703) (lf 7969786164642314584102) (lf 13745439023113)) (node (lf 1466419) (lf 8265096191712208519192) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 8486529193584326639668) (lf 1728595) (lf 1728595)) (node (lf 15906676941) (lf 7453367386077380771848) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 1409392645) (lf 2039929) (lf 7969930265536739541004) (lf 1409392645)) (node (lf 10805829783) (lf 918826692289069096) (lf 8191291228506517274698) (lf 10805829783)) (node (lf 499765) (lf 116558702215196) (lf 499765) (lf 499765)) (node (lf 15101272277) (lf 123158993305676) (lf 15101272277) (lf 15101272277))) (node (node (lf 385041) (lf 3375389) (lf 7305766419586253045782) (lf 385041)) (node (lf 127005875364007) (lf 12483354682) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736550504384708614) (lf 8634031081983163662376) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 53332287299617) (lf 9150666049822886068324) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 46732801155093) (lf 3244363) (lf 6272631663363885400096) (lf 46732801155093)) (node (lf 130304007577741) (lf 6715317487938654404632) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 9150620983040286703660) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407143297191) (lf 972874284790382640) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5972893705) (lf 3187075) (lf 7305703380186586021930) (lf 5972893705)) (node (lf 134152566751396) (lf 125354526933016) (lf 134152566751396) (lf 134152566751396)) (node (lf 51133264076821) (lf 102266795671606) (lf 51133264076821) (lf 51133264076821)) (node (lf 8855513644349823500462) (lf 7010429357724455305228) (lf 8855513644349823500462) (lf 8855513644349823500462)))) (node (node (node (lf 319495) (lf 2007277) (lf 7305631310497920057364) (lf 319495)) (node (lf 88521357631641) (lf 918828887084204043) (lf 88521357631641) (lf 88521357631641)) (node (lf 860289795624386718) (lf 9150638988642703196188) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14966939803) (lf 8634085149367948017748) (lf 14966939803) (lf 14966939803))) (node (node (lf 1433739) (lf 3326247) (lf 7969903249436533407766) (lf 1433739)) (node (lf 3288670217) (lf 1026937272601968724) (lf 3288670217) (lf 3288670217)) (node (lf 14027382921) (lf 125355600674856) (lf 14027382921) (lf 14027382921)) (node (lf 141302345441441) (lf 792708309462679560) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 99516339626117) (lf 3490133) (lf 8191210140623480274976) (lf 99516339626117)) (node (lf 7449468967) (lf 8855193843688383250456) (lf 7449468967) (lf 7449468967)) (node (lf 14027448519) (lf 8264979113515059462196) (lf 14027448519) (lf 14027448519)) (node (lf 1876137) (lf 8781280757807751200776) (lf 1876137) (lf 1876137))) (node (node (lf 1269787) (lf 125353386082315) (lf 8781587021274110623786) (lf 1269787)) (node (lf 135802505322647) (lf 8633832917002489233436) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232775721043) (lf 8412679167994082541622) (lf 52232775721043) (lf 52232775721043)) (node (lf 132507057660081) (lf 6051225687487578062860) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 11342651529) (lf 3449251) (lf 7010456384819777716246) (lf 11342651529)) (node (lf 55528894275619) (lf 963869285632622644) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161584323) (lf 8486313014205142695976) (lf 14161584323) (lf 14161584323)) (node (lf 1810637) (lf 8412724221582542372950) (lf 1810637) (lf 1810637))) (node (node (lf 5435957257) (lf 3309873) (lf 7453223280784909303834) (lf 5435957257)) (node (lf 90067113590792198824411146) (lf 14362402902) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175202411205714526218) (lf 8633886968994110799916) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15504007363) (lf 1103478675124649996) (lf 15504007363) (lf 15504007363))) (node (node (lf 84023517546404981246148614) (lf 3424613) (lf 8781650066171335786528) (lf 84023517546404981246148614)) (node (lf 62125695672361) (lf 9150395792063801491480) (lf 62125695672361) (lf 62125695672361)) (node (lf 12396716465226540220432) (lf 8634031088580233429044) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 131407411962059) (lf 7453223270889304653832) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 18143888236557) (lf 1008889888743620632) (lf 8781623053369664536624) (lf 18143888236557)) (node (lf 8120623145) (lf 7822230220953321111580) (lf 8120623145) (lf 8120623145)) (node (lf 122609976533143) (lf 9150666024534118629430) (lf 122609976533143) (lf 122609976533143)) (node (lf 111830139851395718072385586) (lf 8781370831999322030092) (lf 111830139851395718072385586) (lf 111830139851395718072385586))))) (node (node (node (node (lf 1138823) (lf 8121147495) (lf 7674638245168773726220) (lf 1138823)) (node (lf 1302559) (lf 1053928083772227612) (lf 8781587035567761784900) (lf 1302559)) (node (lf 105015911276699) (lf 102265050841116) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691792317210438565912) (lf 9150639005135377612858) (lf 12691792317210438565912) (lf 12691792317210438565912))) (node (node (lf 112711552868493) (lf 3227925) (lf 7305676347593705472022) (lf 112711552868493)) (node (lf 1026919682631049348) (lf 1026920779927552054) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 13758931077) (lf 8855274917277769089064) (lf 13758931077) (lf 13758931077)) (node (lf 14967038159) (lf 9150612004428334268512) (lf 14967038159) (lf 14967038159))) (node (node (lf 10403094675) (lf 3547567) (lf 8781532969282489057306) (lf 10403094675)) (node (lf 11068316686594672508964) (lf 1117021358502264843) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 12249052440094493458444) (lf 112161729380396) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 15504007335) (lf 1103512760522489876) (lf 15504007335) (lf 15504007335))) (node (node (lf 48930482233367) (lf 3482023) (lf 8191210143922015158310) (lf 48930482233367)) (node (lf 12550840499) (lf 9150539907251877609496) (lf 12550840499) (lf 12550840499)) (node (lf 14430150867) (lf 8634112153373526245428) (lf 14430150867) (lf 14430150867)) (node (lf 1957999) (lf 7674755336560062316552) (lf 1957999) (lf 1957999)))) (node (node (node (lf 9463472261) (lf 141303956299993) (lf 5903633724897170210836) (lf 9463472261)) (node (lf 12819095707) (lf 1026913080728420363) (lf 8781623070961850581072) (lf 12819095707)) (node (lf 4094074909) (lf 8486511165991677591580) (lf 4094074909) (lf 4094074909)) (node (lf 136903762026649) (lf 9150621000632472748108) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 647179) (lf 3490077) (lf 8191210135125922136086) (lf 647179)) (node (lf 8486322024707362447494) (lf 1008918473160097803) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14430036163) (lf 8265105207707556298792) (lf 14430036163) (lf 14430036163)) (node (lf 12986944727638820388896) (lf 9150639029324633423974) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 83418980732527781374738436) (lf 3457357) (lf 7453232291282698944544) (lf 83418980732527781374738436)) (node (lf 1062946280693907596) (lf 8264843990133075312664) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695823) (lf 136350985551916) (lf 1695823) (lf 1695823)) (node (lf 1892581) (lf 1071961172771455038) (lf 1892581) (lf 1892581))) (node (node (lf 88520954929289) (lf 3416479) (lf 8781505956480817807402) (lf 88520954929289)) (node (lf 1499191) (lf 9150638986443679940632) (lf 1499191) (lf 1499191)) (node (lf 102762974708232082422267924) (lf 8412634131997808754742) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1974385) (lf 7674512144379207122956) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1368199) (lf 17249018097) (lf 7453250299084138692628) (lf 1368199)) (node (lf 123705863938201) (lf 1053936877918584843) (lf 123705863938201) (lf 123705863938201)) (node (lf 499761) (lf 136349911810076) (lf 499761) (lf 499761)) (node (lf 122060556288154) (lf 8486529211176512684116) (lf 122060556288154) (lf 122060556288154))) (node (node (lf 1695879) (lf 3244331) (lf 8781587010278994346006) (lf 1695879)) (node (lf 11342766245) (lf 1080980467862077524) (lf 11342766245) (lf 11342766245)) (node (lf 14564335813) (lf 9150638995239772962856) (lf 14564335813) (lf 14564335813)) (node (lf 9445746397716005191840) (lf 1103503963624030216) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 6641530511650192507012) (lf 3342681) (lf 7969876233336327274528) (lf 6641530511650192507012)) (node (lf 12819243183) (lf 7527046284777389129752) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 102266661453876) (lf 14966972619) (lf 14966972619)) (node (lf 2039977) (lf 7010429355525432049672) (lf 2039977) (lf 2039977))) (node (node (lf 102815008792731) (lf 756688302966505483) (lf 8191210149419573297200) (lf 102815008792731)) (node (lf 1107989974220161174) (lf 6715389547731715719196) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 52232641470535) (lf 117659958689846) (lf 52232641470535) (lf 52232641470535)) (node (lf 141303419117745) (lf 7305604284502109274124) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 352267) (lf 3211529) (lf 6272613643467817746454) (lf 352267)) (node (lf 55528894341157) (lf 1026919680415924276) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235342531) (lf 98967321215016) (lf 15235342531) (lf 15235342531)) (node (lf 15101304989) (lf 9150593984532266614870) (lf 15101304989) (lf 15101304989))) (node (node (lf 9731940489) (lf 3506485) (lf 7231889373497756303386) (lf 9731940489)) (node (lf 129204361732267) (lf 1053965465221333003) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893214411) (lf 7822239236948668891180) (lf 13893214411) (lf 13893214411)) (node (lf 1603345245797105732) (lf 1103490769752735756) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 100615985504407) (lf 3424615) (lf 7674611236765148987428) (lf 100615985504407)) (node (lf 97318524526761) (lf 7896026202248525037592) (lf 97318524526761) (lf 97318524526761)) (node (lf 15101206735) (lf 8265105214304626065460) (lf 15101206735) (lf 15101206735)) (node (lf 1071986469458690250) (lf 7305658325498614562824) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 85837127663781805736280076) (lf 1080947480969019403) (lf 7674737351848366751806) (lf 85837127663781805736280076)) (node (lf 991285) (lf 8633886960198017777692) (lf 991285) (lf 991285)) (node (lf 8191327264458147414166) (lf 112162668904506) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023651) (lf 6272640659568023879692) (lf 2023651) (lf 2023651)))))))
set_option maxRecDepth 524288 in
private def p40106 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b929cac1110aae039a9c9c1112723156407348cd919a024a9c6c58d0dc9229627786e480f306ec03c489586c24cca448c0530192014c4488895136e269c43e88a500ca4e340b9538f8f8215da9c6c2c3077e0ae29c5c92710f94e26029808110e24c229c3c46d26ad4bc697880c8a57f0d3c95f53858ce249629c1c11126fd4e064948935937224d29bfc08706b6039a9bec3c105614dee167937980a6032444889b710fa01a4002934aa5e70e1c073492b81924bcc0ba40678192224444a89b7134e21f44958067000e12ca9bbc3d308ad498e9318578a6eb017c1ae80e6a6df08ac03e936ea6e71a942bc5371879623529b7c11b26db0f2c98f536b8b0a039a9b4c3bf08ad4d9e0178092a61315040299308a6cb014c25a5363819222444db89450aed4d863a287bca58f4b1c064535f89a618029aec053000e019a44dc89b01914d6e029819b02e94d663a28392a6af1d9427e52618d5e49829aac881129121be029886ea6a72244064535180a601b29a7c0c9112226dc43e8068a69b1364300534ba5820aaa9a4c1a111a9268e4df89a30fed4d1e3ee8392a68b014c164803300c94af695e806ca687066c07982cd069223529a0c05300cd4cfe029803500cd4cf63578578a5ff033c07087ab25a31efc1c948d580a64bfc4b288d50552003c00292d0a5ff014c44288a925fd4bc697882ae921f264c487533b8fba0e3a99cc30f07154cde97a88ae91c72594471430d810e0c3299ac05d048a17b40c64923934e248a498c91112614cce3e78392919b2334064489391260322930c0c90af24984448489d913a04f2997c05301d64cba998c0cf07154cbe0478067265b220444642f788260bda4d6c05f13594cae03f82f6a653182436f53198106040c1999318973b2e74099813718612e765ce813916854c9e42789ab137e26f297ec0cf01b64bf24d6c35d057125464d789ac913322640644907937e254243dc87b120d4c9611f8456a577040495d489d913a26e443f5323820e06fc03c52d98ab6039a43ac0ff10e9237606492d911b9236e4db88daa64309cc38982b091a3269c4684881934e220298fc05501924bcc0bd531d9392241a445c9b9111523ce479837ca4b31fdc427925913414c6e38092c98fee4b244b95319808e02a2985c07f00ae09cc98582f9119e4c5e4dc88dca5e34bc446852ed80ae4c2a048c22103ee032404888cd912226dc4444875810600fc05448719262032443a889a90d3233446a886910e221f449792eca62b22540645313865a0bba437c0c911222254434886f10fa24ac976d2ed00d14c4606484b5112a4c3e4d3892aa61b23544b2892ea61709cc155530988da12d2983c46d0bc212ea982c1a125cd4c0e08d92eea603015407a82d703420324448889510d221bc43e88a525ff01940018172a5fb010403c52fb81124be62aa80e6a5ef4bcc06452efa5de032297ac9a711494bce45292f1934e2252977c89724fa05ca47bc87111ed4bb600384b4a577020c10692ba914326dc45052eb84fa33ea974c055006603cc0cd92e780ca4af606492bd10f922c64c988b0a5cb08fc22952e386ca114a966d2cd11994b861148172a5bf26dc46652dd80b601e2456c9b9115911460678450924f26dc49352db819222b496cc9b911254b5e1af8452a58f4b1c44c52d586d2114a969c11d0315229e453899311a54b460b98065259f2284966c9b710f94b2e46189b911394b264e489a0a58f0aa4962c87111a94b0e1b483e0930726fc4c152c191aa03244388898a57f09cc15448f3819223cc95ec9b711214aee02280a8a573017c1b482b8a56f017c1b482ba933b1f1443cc879133911460688452889f1144070844ea56b206424d86810b95210e40c862710854ace0c183e0a55f05344b6c81b255d21de4b68877135a20ea958c75b07154abe1ce83b8a53b213c35e929d13794ab64169296a5570fec67949bb9376213a954c81112a7254c43b89c19382213a489c37b0f8921ee43d8912a54f011c14d52a5829a4a82951c0e50d454a8640a839f07714a7e4a8929d937e25aa94dc8190b3e18a4341814f0b994a6640c839f02aa0ee294bc81510854a5645d9293935e254a4adc9c912b54a46183842891f726bc47d528f80521bea946c367060d4a2e1b2830490cf0d8c183448b8916005449089b710cd4a263c686770a0e14ca943c42708564a160438365060d17c62fb85f1025d4a0e02d810905ce01e2940c0d301c6099293fc92d24fb264c45347278e3a1c9c405527b873e0eda93cc0d901be00aa93bc80f0e0a49d64278977135e2702939c56701cd49c633e8538a4df00a423b847902ca0ed44054961936e2582936c11d02c149ae33e853c84db033406d826884cf09b40678266a4d30e4c933c0e104d149960868390a4c7249c930c9b712891b4e0a1802a8c0b0d843dd45ff8c0a20042ff46c98db21b4c42e46c18d921b0442e525f852a00aa92ec79b0ff6496e342885ca4b327244dd43098ee20d9c1845257935625d64df8974a4ab0c7c929c84f11da267c4e152518ff61e6c73ec67d10b9163e39b92488aff15fc2c780e69c9b393472c860d1cf9393630886171c99493e2d185a5005549361bc87c6a497211c1cd8445085e105a924c3630581491e1f98407191218446434c9187e6101c648524586f20c7a41dc80d1075) (ReplayFast.packedGroup 6 0x12d49c5d38b00d1510611d810f272150fe02a85e1137e49fc0bd543d8dea1dfaa1dc0ef0a2a00e4049543981de145401c88cca86f19fc10e5435806a12d48add38b26813fc67f8851922b550ce01f80aaa173425485c5431824a4edaa17c23d024a07c2a16c79b0a754cee174933aa8570f0c0b954298f9e0e42371c6430dbb1b8c42a86dca84f04ac1cf81f0a84b08bc1e58172a8471c2c25784e50cea1732a10c5a70ce61a5432d541f8316064c2f681d4a83b047c11a820503e1506e07880390a32024a44fc78b113d4b1e0f8812d0cb5489e03e805706aa08ac96347338e6615142a792248e6748dc2a192268e5b1cb4399880aa8330d7c1c8541788fe11f44055415926212ca46ec07f06a2104c46e54138cfa14ca966d2cd0555504616792bea81f058c3418218a68b09bc9a292cd055150361ce83b6a68f04449a3540b8ac6132aa04c05d0486039aa03c887129e15e2a02c2450315500e3c68784a8031f3c30253ff80364b729d0c3c1257d1f7e02e93a08faf1f7c3eb885ca7fb1e4c42e53fb8d0221729fcc413045607629fbc45308aa4fd61d1842aa7e70ee414e53f186be091c9c95273848e49ca0b3c16102ce04841db53ef8f761ee49f6c6f50f094fae312859f25694fa635b8574a7cf11a425953e5823a064a9f1c4f123994f8600984b4a7bf159c9e643cf87ae0f3c405527386da49ca44fc6f10f0904f6047813d113e22329eec7890f094f6e9aa8574a7b3156435153d7878a4b823ecc6b704a91f4e3ec87d310b94f5619c885ca7a725c444d887d126201a400384b2a7a3205442e53cf8bc205ea9e6c36d0f754f2e0a3802a827f16e409f53c988e6132a9e3c5d50e1e132a9e2d2c5110a4d429a5d34b11bd4f0e23484b4a783090c9dfc11d03154ef64688948a72b1e3442e5389824e0ee414f5387878a4afc45392e0a6df103c22653678f1e0cfa9b2c10f04c911de23c8477101514c602383390a6202b29adc065259e4b829abc36d08a94d4e08381c500824b729a5c8d1257d4d0e0cd92e0a67b4b144428068a65f06549a843e3831a20cc1ee43db87b6200c1f1530da61a12d2990c88100d101b6029806c9123017c44852ff8aa64bfa466c07b11994c2e02b934aa5e3015c978409181da0242937c04d24dd4c1e2a4938890d3016443452e984464ba2369c1510da50bde03f82f6912f017444b526981ee15d2922c545267927260409356938f02049c346938aa61a4a4e2c35526dd270e02c9320937f152c98349b980f64cba4dbc10d24d126be0309394934f088c9ad49a584464d0a4cfc54326c9265e03d9366932b0d3c985406980a601a2032c05300c901ae029806a8ed721143b5476d908a1db23b4c8450ed11d9e42287668e07203c38141d980fa0762154c0570551024e03d8092812f01ec04b42f980fe0be20edc07d03b5077603e81dc896f016425b44b580b212d2047c07b011d13e604084f88967016425944bb80b212ea25cc05909710ab602b82ac8563015c15842ab80ae0aaa157c057055d05ee02a817a82eb01540ba417780aa05da0bcc05502f105ce02a817289ef020427b44fb810213ea04ac07b01290ece40983b28b7f20442df45c39022170a2e0c8110b8116f640885bc85f701fc17d44fd810213f220bc847082d106e423841a8833211c20c45bb902216ea4c9c43924891c1640787048dff203c37f4701901e1c0203cc05d00f125fe4d7897e92ef26bc4bb498d937e2692474c9bf11d122e64df88b890db269c4364903934e240a44fc9a7113d25c64db9352926726dc4c6491f936e24ca48ec91f1239243648f890c9203247c48048f1923e23c2460c91f118125be4b8896e92af25c44ab494192e2250245fc971117d261e4cf8986927f267c49f4979933e25e2439c9c910e526064e48980922324444cb49679222259a4afc91112bd253e488894e92cb25944ca48cb92ca232a4b1c99312c525764c9895c920b264c48248c79326231a435c9b910d523264dc88c8909f271c42749bd938a213a4d2c9bd109d26864e1884e8fef26943fb487393421fda00ac873002921b6436801490d721ac00a52bf80ae4afa970c11b00aa4b829ddc0ff007e4b72991c05b2645210e4158842a51b021c9464867810e219a945c087251502c604180b0815b020c05643bb90360eea2c7c05f0b1d0ae602f82b88a1b022428642c180be0b0215ec05f05790aee02f82ba857f017c15f4307810e0c1a182c08706090c2e043830a8b9b20642e64309810e0c220c5c05d0315064602e8190832701740c940ab810602aa054c083015102be04180ae831f01740c7418d80ba0632386c8170e19174e40c85d28b9f20642e745cb9032172a2e8c8190ba10ee640d83b8877b206c1de43b790360eda0f8c08503e149ee40d927aa493017c92452d3846e01740dc92d2a7731be401548ed933e23b29dbc05d046e06fc0c553b58f360cf289fc45d227d4ece3cd853280db03d403653b18d8e099a265c06109954d261669348a75f1a8c9d6c5a70cc14d2607a9348a75708a49d4c3c511a942561e083c3212924ee488893aa507010c9414079808201e29d3c029095d4e96042824127254e8e08f802aa74308dc073539f898a180a9cec10905c24e6e1ae839291bb237417d5399a6e609aa9bec05726f9225e3a593228193225c06453978c86)) (q (ReplayFast.packedGroup 6 0x1e1aaf7c72b2a9557b65a283ff166957ae1b1832b10ce1e241c7537786d24ddaaf4c0d301a21ef2af3c229023605eaaf2c101040e02a2af1c5a92bc3120c40555df819a032c23a804d005557760dc818cabb70d3c15855d9880a0ff463e55d78c561b6ca8a857eabab15843bb84830a19574e4d089870ecd2dbe5b795d3168204dc61655d3826604e45cc4b6f96de2fec09a8d7293db276c4f6813913c95746ae88a09026e284aae8c135026629baae7c05d031a009407355cd935625d437f55cb811a1104ad355c9903e20eaae3c59f2b8b20cc40555c38c764ad2ae0c6eb0dfd56fe33f86e0ab7b08e4a8445b58fe616d438155bb93321f1aadcc85b0432085c02280acab6f141c29d55b5928225eaad9c8330bf9533ea678766ab630e840a483baab5f1bac4b989810ecd56b63d086ed0ecd56ae3cd80a7067d56a624984a50055569e10192950b814e9e00d93a6ab4b18e4a5f53ed8112021c9f655a384ea1c02ad0c9771335567e01788ccab3b020c043879905220d02966d2cd00d1560e33e9582ab371ba44079258ab33022404286790cbd467e8cf8fd10a223f2a8cfc5130a2a431a803d0bf078a467a7e9cfd3078a401aacbd50b0d7556564a994e2ab2718c4a6055918c824a5a316c62d298155f633e957cab070224041878d2b05563e4ab85baab1b01dc0e8558b8d0a14e2ac4c7850f0e1e243dd55878c7a1732ac2c07703a555f63c9957cab07160429c48fd92f223f2ac0d04f03ee3ebaabfc84f11820802abec0890106161c29c557b8dd61c02abcc089010a19d4abc540f8106009400c8085281e0852abcc5a10cc155d60178064aacf559c01280d5031655d40c955778e36202aabacb2f0c6a530442a93acaae7268443c87c2aae31e5419f499d933a2682ab7c635298155b64d089790dfd2aee55d8445155151162a49444aad751dc3b44417908e10cc20b5569850a0d02aabc083010a4136826955720aa07e47f6504da09a43aa44ec0eb113a0192ab3c3f31551559688b915503ee409a9d6c089010a4eb2ab1c02f26824cb44cb55618106021433f825f0431557ea3d89c0aabb254c2dd555b901a20ec4d5955992ea26343f68700a09b41340fd8fdcaaaf07d40fb8fb6aaab0d8c15d5553a59e05caaa8c35d05b60aeaaa7c0490159105e17a89bb263a105aaa6c07f068e2262aa5c2df057555262a4846d0976551e9c084fcaa8b1b1c35155438a9a11b438984baaa831c4c25c553f823624aaa9ec50d0cee536aa9dc0810a9625c2a9cc35504664c52a9bc2c904de0a02910c1510779068e0d18178a2c31aac348515fa2be1aac35b9160a2bf4884357915eaa6b08fc21081f0aa67043411c80e6aa630434a97c23b01cd54b61ad8327060954ae01494fb249e0582a94c1072a4f010c96e55258b5217d423f880aaa4712fc015551580ba5452a90c5a728fd547e3758702aa3b542407380850855546e28985111f71546643c89b0a2b7456c25955179f82068c7d4551580c217faa89c10f02023efaa88c543271612e2472c91111c9543e39b82c0aa1b1d9427c408fa65a023aa85c96f137904fe01d813eaa13021c1b280e6aa0f1e343c05505822e046c7d5550390d621fa495c0551255540618a8273265553fe027802aa9fb09c418c932aa9f71bdca7cc831101553de06980d10f7153d604f833ea9e70d1c138831105f153c611e812503254bde11192f702f153be210928a872b0cdc08180ac871b0e54068838ca9db1a14053821ca9d710bc21b8d5ea9d310ec60a54e78786425aa72c6e90e01538e2cc860b0b794c6e374931aa9c305341dc54df90060ee2a6ec67b0b95536e2d3865ca9b3047c0f8496b917225aaa6bc5a1256953561b28454a9a716842e554d18f122172a67c6ff299b25dc4c254cb90be2172a64c9a110f21f1aa63c8e91331531608280aca987201c38654c190564a5aa5fc6750b421732a5ec49b0ba152ee1cf842aa973241c4ba86ff0fe616eaa5bc5a10ba152d614883baa9670e7c1dc54b18cee029c0f3821a8ed726ec4c0876aa95f0a341dd54ad9066181aa55c39d292552a641983dea94f167c2e754a58942174a9c6c8632719528e94985baa94326844c3876ca93f167c2e6549d873a0eeaa4dc98111cd52664d5883aa92f18dc2e55495894e1c32a49c83303060f7aa48c29124f5523e180842aa91b16f44ab89b31075522e431885ca9131bc43bf54878cee141c32d54858cf251faa41c833030652063198600a8ff079c32e547d9182213aa3dd2930b7951e6379802aa8a319aca285477930226eaa3ac6170b7a16ec0988487043a14f4124856b0d7d51ce476947180f601fca3352f387024bcaa37c7f910b94ca61249328a8db1fec42e546b82b60eeaa34c14f0b99519e1bc8320a8cb04e4100546391e20c8aa30c6370db5517e98e88b6a8bb0c043c0545b902e2172a2cc9bb07324c7420d5327a64e20eaa2bc3990835514e040807b28a55156040807f289d514e2b7851ea8a301f403d843b217309440ff5095a17242541e2919aa89f1bac3b6532586ca1084992544d927e22f2a25c057125e4c3c962931500160aaaa24c0830202039a88cc6770cc1111e2098446a0f741ec1149448a0f741ec83b8231223141ee117822b046641eaa24c22d045642faa23c88b1251407e07b80eb01ea407aa22c46d2887) (q (ReplayFast.packedGroup 6 0x1e3c03e807b00fe211c55781e71e460cc47744ab9958a2c945628437075e204c040807b157251c458f8f25134224fca29852113ea121c244969f14b13c963c5884715ca079c5564ab9886e204c47888ed109e5acc57281e715712b9603e808100fe3c943ba8f2293f32a5421b8ae52d6a2b141d7885b10a6020403d944d28a6147c4fa856b0db62c3c3c7878b13f151364a1893f11e25ab24fccac5075e216c429808100f6514c290851f13ea15ac36d863713f22aac52c94732d652b961d7885b10a6020403d944d0f165adcb5885210a3e15ac36d863715c95ac6a26878b0f1e2b14b589450ad6f51343c5878f158a5ac41d789f528a651464a188f114cd513656296b1075e2884b5b89f528a65134a2856b7875e216c429807d010201ec58786db0dbe15ac124851f289a07fa587cac5161d5ad6562885b03ce197432f880908561dd45924ae58c822b944fcc48913f12b961ff8ae4ad5b5accb56878f155d5ace409884708622682b56d6ad14ab10c421e8a54ad5b204c4d08847155e1e2c5564a6780f601fc53396ad16292ab603d807f155a5ab452a56b1887e10f4510878f140d5abe21f843d140d5ab613f8322961f190432189fc93f319043218b0f080627e258fcac914ba1e2c52f4b0393c6191c53149fd963e100c4fe4ac98f321e3c58449f5875e216c040807b00fe2bfc3c7878b14b62bec21e827f064623bc4a08521090e122456885a10b962b2431e8b03080627d2562c43715895aae0f39662958b0ebc56296ab28aa299c3cc8b14ad572114a33c81328ed2b263208afb091218ec5684ac5908a204c040807f087a1dac040807b00fe494c19087c114af268449f851e875f204c03d807f075e1e2c3cc87910f2e2b14564946714ad0ebe1d7881300f601fc560879b0f261e3452e8b0b1612519e21e9467108a494ab52d45504fe10f4b51d463131523ae475807b00fe2b2452b878904fe10f4562949b8646526ca2a48eb8f2a1e6c56443af902623acb55878f0f360ebc56248eb902601ec03f827f087a0c8c47896a500fe01ec13f843d06465a8c47556ab9026295c3c68a5f075f2114a2a86eb130a261c4bb83aead530e8c1ee56a784fa1c021d7c9a1075e1c02b52c7ed109d5a8e4bb8700ad4318942e5569f8c6e5a762d094dcad3718cc2ff569984f6539215fc35d057d23664ba88d8ad2f006c14e406780ce0004006915aad2b510c156569381ea5802b48c469006a0b3c1e2968110fa249c96f84b5018e0abab47d2cf26815a3640483e0ad170e7c213568985b626b2b43c469096d5a160c893e503a95a0e2b083670ef61edab00d4432c015a060d0806aacff09bc16382a8abb709ccaed567d80960592a74c42f29d159ee244951eacf310fc2208cf8acef0ffc6014f6194663dac0cc8f60aceb19ec2e65673904a20847624f59835e3d6271ed4e50e021bac71e42e785ce04241c9567188560c9c9434e3f9cd2122471f408f805e023ab37c7052cdb56843e2566b8d6e15e2b34c26f06aa0aa2a19c0ff2865599e5f18be909122f92b32c2e9064e1c2c14d56638b421972b30c24129b1597e33386172ab559765c38b7907da2f1ab2dc46b0a2213dab2cc35507824bc2047c0eb011e0192b2bc80b0efa0c32b2ac1b101e601925eac78d0df214143bf4bcb97962f545ee827d17d12f5613c827b17f52f2e5e48bd504fe2f2ab29c10d04c609ac1c583930cfe218cb015651811201741ec83d11016120c01547b5803a11d4af1839d2be91ece3d980e50f69593e180833cac9b0b8c1ae82baa66f4cdc0ee4049809202a2823cf610342411ab25c60f0c26185472d487180fa01642ec822d10e24f9aafbc7132bed5926342821caa171a042e84f9f84de3e7a36ad50b0d7d1b3e36786d4ac8f088c07c892a8dab1b5442e554da656238caa65645877e4c92802c07b01024012b21c63904c55906118963f8bc205d2b1ec6770a7121ae03f827310d55456a8a8af2ac7720142e8563987962692b1bc06100ba20143ff8606ac6b1b240e9563384e64c2a976c34f25d94d161649344ac63004425d56038f2a21727cfc2c52c053d4e7cf85151ea557f60f395fcac5f24b4987927d262a00240ba562d900a1ffc301562b9036496a048c34d00fa0242b14c935119d589e37486feac4b0d549b85623914205caa9fc5070efd3db63cd80a70a793d6e23684f69e9708a4a9f4f499e923d747a381f71eb53d267a48f4b03f23db27a4c1fb03ea3d22b10c27f0e09587e06d80cd032a09acb07561d8cce1aeaa21c013000a510ab07c05d00b6583ab0dc87d124e12cab0cc5990b75585e416960aa86b11a4a1a561581be036c030805d2c261a8a8d9d1b30bba4262b09c5a70c053d8e0d28f62ac1f28ccb0781a92c2306747ac560f80ba28cc02d960d9ec606647ae4a33836206b40d0903e945f0ac4453817a93db0f841d1845293d30c9c1c549ddaba227b2200c79905220fd6a6183b687d310041fa89dd07d227921fac3eb07ea28ba200c9e914661004534560b80be01741ce83e0ac13582420283fd145d58264f283fb13b925a64ad8968ac0f1d3414e5605826e538a9aec883125a4d74259560386924c2a9d4c1a12751580643482aaabff0c34afec3a3084d57ee33c821cabf309bcafbc357055557d60b1815f0d06172aaf9c57526434c844a455f18dea) (ReplayFast.packedGroup 6 0x213a1cac0bf007e1e244fc878b16162a5403d808100fe1e3c530843d04fe0c8c478881301fe3cbc42740bf807e1e244fc878b16162a5403d807f0f1e298421e827f064623c44098775017e3bd442740bf807e1dd43c489f90f162c2c54a83af00f6020403f878f14c210f413f832311de2504290848915c21d8c03e80bf0cae43d407fc047053d02fe040807b075e01fc530843d064623bc4a0851f0ad6239c98e89ff156622fc28789e313ea2bac03e807b00fe288c05881ff008e1abc8c1403f93f22a541d7850f1026020403d80ff072a211401f8943206628ac485807b00fe020480783af0166000405f80bd061e1e64197832b16163fec80e945504fa0df44c488f511f22504440894f0a3e01a42bc8f510d5613c48184a2b807e250c03d80810f221e5454a8a2b15923fea515c7910f2a28b24a1ca9513f20e5442283af0a1e204c51589431215297e28685a114bb11d42e849438f222a544fc80ff145600fc1d7850f10b6214c059800d0016000405f807b00fe250c5848a5d14be03942aa85610aba405c8068a5b1ff2298c7a6806910fa249c96f84b52bee1c3caa58ffe94b701ec03f901100fa3f6c80a83b11f6608147f486e10d5e296c13f8afa94bf00fc03f807b10b62a541d7850f01fe27e4515894316121e44286801d14bd2c2658180e5060d2c0e286848128fe0c2a4a1ca9513f228acb57894294c70bac14c4a5f853e28b47fc4a5d80f601fc1618a5d05323fe252cc1c12501295e00e8a55860e03942864943952a27e41ca8845010201fc3a28b1b28ce1bb43b643318e26580201fca9513f203fc1ca8845075e143c4098943066200fc485ca610f3a10f4531403f807e041442d885302021b841ca8331010201ec03f8791147e473c8e591430d5e296cb528afa834f515413f96a2807f0e5419883af0a1e216c057803f14c21e7421e8a5f121627fc19b8ab2807f0ebc28780af10b61e4401f833714a900fe28780ad008a011c01f80af03e6211440980b3000202ec03e808100f601fc52c91cf220645f47c4905f040e29748a181a700ca220c46382550d5e295a52cc30706ca0d6c28780af015a011c516807d010243dc8c2918d040e117489d433783ce197a198c3af10b6215c42980b3000202fc05e808100f601fc18787990f2a4f5419b83311616473c8be91b928aa09f44c4837d128223d447c851f1102253c03485791f121aac9f14943952a27e407f8395075e143c42d807d00fe2c2406981050a1a007423a84810cba296451f80b115d6082452a85d116062a541d7850f01622bac52a8791053e250a52cc8130f2a026c511843f14b12c261ca83af0a1e216c03e807f1456553c05780ad003a011c4fe850d01ca15541838aeb14aa250c581ca610f3a2acc52f83991216106a575c85b15cb079c556c65d101210aa4a1c3af10b6214c03e807f0f22250c51690f5230645fc10386e1226e1abc57d848915a128b65168a5d84fa09e452e494380fa020403d807f0a4243fc49e894303ce4c7447889ff155928ae1ca8813086e29621cac3af10b6020403d807f163a28ac3c8843d07292ae64fe96ab016127fe03e807f28ad27f602294b693c7216c429946081ff27e454a83af10b6020403d807f13fe03fc58e8a2b0f220e56584827f064623bc4a08521090e122456e85a10b9618f431d89fc81ff2a544fc89ff075e143c409808100f601fc4228a5901fe0e548078ab904ea011c058884f28c6278a55cc07f010245f403d900f10260ebc52c850f15ca02c40228ab895cb020403f807d220601ec807820915730ec482f4395952a27e440989ff14b20e5451fc0d1060d0e5654a881313f227fc52c886701fe2ae43c883950faa28fc564c75d053128fe03d80811ff640143c8901d058a28b63ae8aea872b219c3c883af0a1e01f404080af015a00fc023830706ca0d6c1ca90f921ee2b945648aea872b020403d807f040e0e545728ac9147e28b4575949a95932114409808100fe1d1c5648b1a95d728fc13f8a2c95cb2b947bb82cd23092b9616282c91f1d0e568cd913f232903fe54a89f915721e4440983af13fe2964422850f0166003400080bf00fa020403d807f0abe143400e848308f6195c14f8ac51fb643d488080ad072a03fc87e8f6f05a601a443e8927096a2b2637694a0958b01f403d886706160c1c068836506ce02b42138fe51fbe3f6440187130e762c6a55cc813075e27fc52c88450a1e29843ce8a639342297e040807b00fe23b44c383230eda09e43768a470e822c6a52cc8450f321e54585947728a927fe21f843d1456278c5118795140d278e1d7885b010201ec4ff8a610f222974a2a898912821484243848914b216842e8814f0b96278c31d840314c527fe1d7885b010201ec3cc8795161651544c489410a42121c2448ae10b4217440a785cb13fe18ec2018b2894572c743ca8a5e93f32a5451589f894cf213c46081fe94572b141d7881300fa020403d843715722b243c78a2b109e268446088f1127e51c42908b1f140e12240ff820107fe29641258131160652fa515c3af086e2ae4564878f0f16216c03e808100f62b9432a94510a42121c53388ef117e28ac58a8201091204c42e88aea95932b145924ab9958a10dc1d78813010201ec55c878f15923ba44d0893f28a614844fa848709122c3cb4e8adc9dd3)))) (q (q (ReplayFast.packedGroup 6 0x374070834506c600aca6c8115119a04ec09b8139141626e404b888d25ea29d454b82691e512a5e26684e71db63b7cb208ed294eb3cc479d94251e41282e77d8f031e0e3bdc7738fd91de5233678d8f171e223b8c78f8f0f1e12151407882330f8201549b1442381123c6442e87fd285e0c341b18f6e832f07ac32c867709fe140c1788089061e07bc211842110ba065c57e802b116f1614292c49f0a790fb67818f070d5e3bb20cbc7f9102a13d4287801700ba017c030816507ca181c0cb852515262a5c030805f00b6014440a88b7119a04e451283ed1415233678d8f111e263c3478a8ed1046600e41aa854f01d6233245bc05f00ba3bec7718ee71de604e41e58a0a832f018402f805d00b6014440a850f0a7a121c45b819714ea57447678139152f2b8c1f68a969d9f017c02e805b1372282c76c8ed507963b4a53acf1b1e2e3c447868ed10a8a03c411983552b3d065e77d8ecf1dc63bfc7818f071dce3bcc119819701ee153c08b85e106aa24aa45bc817102a29bc53e8f89150a29d4375876d0b32528c4c241eb83ae19dc27f850305e2022404585290a4e029404f81eb117a2bf46ca881320be10fc45b9016a0bf204c82f48b7887e519445b931d28ae384282fd01d182d405e78e8e0095fb0bf40f680e6917b2bf453c8a17159e211480241eb865a022c0eb82f103d622f4805cd7d1e5730547954f7787fe30d260ac431087e3052795c8131e3a3822794cf290d561adc7954f1986ca54d411f802101cd3556409901d1c09276e6b98bf71aaa35dc7c7880f0dd610d4a5048bd83ae0bc404484f503de07b40b2802b15b6284c537843f1026405456a870d0dde2b641348f7721722b7c45e89872b5907ae196808b0cb2075c178881103d6205c386885d100e1ffc78c89db2cae0384a6c8269086e3c043a7886510823fe409c90309ff3416c83686af20e13d863a9886493b71c3478c81d7011207bc0f681650056016c02e82691e02402c4228f7710ca210480281cf1ec2276a7bbc05d00b61d440e596089e331bbc37381d705e2022427a8f19005607bc7c788111ff21db44c38bf313413c665048a852c6e2a0453a860b087642e445d88bd12a2261cae495ad151a217c54441eb9022022c0eb82f109ea3ddc80b81ef023e07ac1348f18a06730741f68c04a0633c7460f501d88623c7280bc81103ae0bc427a8165202207c411a8f19886e3c6478e8c1b1832405642286eb29413c7642394589e3304e48028f1d1e321abc78550119022075c178808909ea0bf40f680e704d2402c422900514361bac21b94a0a017287c09c82511e164016408843f027255fa7ffc3670f713fee3f0836726c13dde0eb82f109ea3ddc0f78fe89ff32ffc1288ff89e03182478086ab0d6e457c2dc905c9e033c0490e86ad22b93fe67c78bff1e4a299a7f4cf8f10222fcc6acc9bb263a26046d4876d0fea1bac20d8d589edf217440a87f91edd3f6602b80fd04660f2c2a292ee9f1f211c4228d5a9f13185c3058d8694d32a341f98a689eef0224549802a9edf0f947b6cf451b5d2fce21d842f17e53d161f98d529e533ca43578f449e9b08d41344f2f880e31e23b5c8450ed53c966ad843517fd3c8e4228da89e0316e483786ad20b13bd633795ca9dd319bcad34b2981ee57ca592c04f28452c7e122941e963b0a2c9e548dd8456237258dc2cf27552c5608e938890e3153c4384b0f81ee4d72585c2cf27512bee2d3948295c3015ca9c4ad18a8a4582564c0f72a212b16118943e888f0d442234ac186924d2255fc0f7260d2ace3c7964e94c7199cb02486b80ae21aa530c22d03b9296e20495d8945b19dcadb4a2b9032571a511c0332a6d28762a89540940f0d7ca9949ff847655124fec111267527e6117942a85ef0d4417b49f581f649124e4c54d1391271e2a489c68d2708cc34949c386a6270a4dfc059137d26e601789b893c719eca4b43378cf20cda4cbc6752d552626027966492871504b2d490b8d0a3db247cc2372bb923d6121937691df0daca8748eb848e4d5a42bc66729c51dd633c95208d6b03ac4cb46a9886227fa316c39f0849145e3c59488875f1c7cb2641a790c218b207fc779251902be1b18304807f00fc4268a9510b6214c03e807b00fe1e543c487930f2203fc33881a7075e02bc7ed86a90a1a1554808851720161ad432b8a5b1ff11ad6027829e8d5302bc3ca87890f262a5401f884d0f2203fc33881a7075e216c42b807b00fe11d480585170fa64042057c7950f121e4c54a803f109a1e4407f8671034e0ebc03e807f015e157c2868657003a11d487f94c50a2e44121d7c85b14ae2c242af850d0cae120c23d8ac4834f01ec03f8a21140e069c50e40ff8f221e4c3df88eb158102be3ca87890f2602fc3c8803f152a216c429807d00fe28b407f80d30aaa553c05780ad008e27f487a918322fe081c35486e10d6903fe429885b152a00fc3ca87890f261e4451680bf00fe14342d6801d08ea0ebc32e80ff298a57948bd917f0dc2145c3548abe8d6b2afc3368ad0875f01fc03e9109003a11d4a6295e52386475437091450a2e1ad455f43958f2a1e243c980bf072a034c57580ae872b1e543c48793017e1434575801d016102fe51f8a57015900fe54a8813010201ec03f89f9007e1e243c7878b14c22c2c21e827f064623c405f83951e02) (q (ReplayFast.packedGroup 6 0xc3406e802a96df160432086da963319dc42e49dd8cee19742d78809100a20043fd94db05e2109c42e89dd16322184281808909ea3b3c5b7802b07ca10dc591c8131ab12c6617e84ff05e2356c7ff84371026140c04484f5163239bc77983e515d200aa58cc8130cee13fc281808909ea2c8c59583e50056017c030873b150a1bb458c4b2b902640545958eff1e0604e46264f03908a565277fd0151d112c8e591802b014a3bfc22588b72a393bfe1f38df49ab7217c21b84ff0112140c33b8b072812204c27a8d5b00560f947678d59a02a3562767c3ff1d91356e02f80db14df0f8422a49dd8cee19742d7880505e2140c04484f513ba3b7c76a8a6f07ca00aa4eec81115be022427a8a9300560f944f28da889570594015805b2c1e277220dc3f31a910f9625582930e19025e17881d7012e0f9443084350836204c21b8f1d07fe388a20dcbf3121a3c8c27a82f1083636a2292c811083510d629281ef09fe0f9443086770a0602245b784349ab30ffc75d4d4d87f633825b7c3ff16592b7e21d8c028a4b07bc33b84ff0a060224549843595fa00ac2c4809f0a490f9621a8adf0cee13d417881d7285e3b9c27f80891d9e3c6442e87fd0ff20f9440a8b6f086210fc8194b6f902e204c5b78b9da02a204c78e8e1696df204c78e8e2095bf10d433b84ff0a060bc404484f510ba2b7c0f5c1ef0cee07aa56fca0915bd2c1e066809f182e00aa56fc81710262e74591443583ae19dc17884f50846516c21a490d901a20446bd441b909e2a1448687f50836357a21acbf31f1e3b544088d58884719dc27f8503011207bc54981eb95fa00ac2c4809f0dc214f40868b6e812f075c0f5809712d6108c21a4ad987fe396a211c42315b110d627a82f11aae2fe47c78d711b1e10d4408884f150a24343fa841a92d713fc281808915be2c1c4b54c1b87fe2c024b5c1ef0cee25ac01584ab0a792b7e17884f515be204c75384371655305e2c583870a7a2dbe0278342965740547504adf85e213d456d4a89886e2a2256dcd8b17f2363c40786eb08762a1256cc81305e23c747084a8995120ffc74f4a8990264052211c431087e305a1f4c05525ed025e0f5809707d2108c2c18f60950b2114a504a8184a21b521f4c051011213fc7678f1909ea0fa24edc3ff1cc525661ff8e6c87d33b446a781d705e2276c7738ecf285e075c17883e912b210dc40881d705e240545b78139108a075c53ed47d027525664ac8a1f886210fc60d49599022075c4ac813903ae25647a6825102762304785884e87d320441f48bf313cb40546ce43e99f1e20446ad8f25109e243420d839b07b63532028c42309fe140c04484f500a225ac3a985830e7e0fa45718ad914de2b6c5098adf101a56b4422843f28ed27760e589e492d707bc57e802b02220a4c1a143e9902201440f68421084615ac0eb84ff011213d42c185850e7e2bf400b8d4f13ba25ac504805f00ba016c50f828907b60fa413481ca943f2114408834306e25324595496b943e10fc3a98a1b12d527765408a85151256b4422898714122682028c42309fe0bc404484f500a2277453e4ef3a02a3992701c7e513193556a668700974b10dc80a419786f65322028c423032e10842b584ff05e2022427a858515fa005c6a7805120212e7680a8b129437182430b860b2a290146030805f00ba016c028881103ae3d345048a1b027209444b5903f20ba414482a90571eba1864305823106aa153c0758066832f108c27f82f1011213d40cb8a7d8b0a2bf20cbc8111412065a211c67709ea14f453e8423093a075c17889db93b6204c60a8d55202a3c74701442394fa19dc29e8503093a108a41fc7db0e160d0a211ced11a9e3b3ca17865903ae0bc427a8f4d1e123bcc211883f10c92dbe78e8c18907f10dc408883f105620b40e78b6f173a3fe41f383fd0c162dfa211c4371022121c178885f1e0e0e145d290151dfe3c0c2118a5b16812e9621b84871dfe3c0c2118a5b16852dbe80a8b6f1ff218643058ba49e1313d40eb82f11fd13c1e1a1875d05393bce768885101123bcc186835b06861d2c14e4f03839e139c0e54eff9022182430b8619039e2ed480a8bbe94fb19dc29e850305e207bc53e86770a7a127440881ef0cee14f424381d70a060bc404484f5093e353c01580cd1e9a28240cb8a1b0272108c128905d0d56416250dca1b202a287a76fc43708762fda76acd731aee2b56407901494fb022427a849d093e00ac4eeca6f15b6284c56a8813087e40520e6c05d00b607344ee8ff8941710ec5ff44238272108a504c437087628220cbca7d202a2a1204bc197012e075c178900a812f065c7678ed1012e353c505496b827225aa769c3f317e1282e76786590cee3d34a378a0a92d7094435f896b03f9282e9e8945b285e3b7c0eb82f109ea3fa421b8ed309d63b545054ef3861a1bec06e880b025600aa773c36306193b7e9af86069db7255c42b4ed9a0a6116482a4ed58272094482d4ed39022185c305901d1c153b4600d830d01c207c2767c0d10619353e08f8164972b0fcc6a64a979a9e0fcc6d5409789fe07ac33b853d032e140c287809694eb18445ca4a0b902640c24accf1d183523360e586488847170c4ac88c1027709440fe40978112075c178885d08463cac04b813786b60c3204bcf19285e0c3c7fd8fff061a) (ReplayFast.packedGroup 6 0x185c3068e7b202a39da4b5c40718fd07366cd8f6115aa369a050c67903ce19743fd85af09022174286886301a6038c93c80a1043608640a5826a80a319dc0288ae5039923361f38dd0917b0fec66747d787ce303a294cc7d07de35421f6cff91af907363a780510cee2ab40f681d71c3a13fc044809707da204c0e68edf0a522b3c72b8e5325e61aa619e82750a4914a676f881312b221142948a130ff209440458a668a53204c04492f3067a09d429289da839b022402884ff0cee2ab40f680970cb2075c70e86a9002e017403080dd04da353c3fc808b0a52149c45e8f010fae109422a94ad03991fe600b833f06820e1414e41cd943607323ebc677155a005c6a7806100ba196470e87fd1006181c0e685270fae0cfa0e6c26d00ba016c46681cc8d53022402884ff0cee2ab40f681ef0a060f92292c84509571bac21ad2750e01025e2c3886310ba1ff43fc8425012e017402f80dd14dd025e979809706da1f821f6cadf0112014427f8677155a36a470e890d1e4607b41f68d8b14f21bac97989a1067a25e4ad143ed8cee014455681ef0a0602241f6801700ba09b425543ed80a2022427f86771c3a2ab40f6890d03ae4bcc19f808b07da42e460143ed9e4651f21f2d2f30056029419f4137908a1bacae94097a5e653d4073405180a2029c342809700fa02242818c1507ca27944dc8d7303ca04da028c09700a20fb403e82f109ea10d4422807d14e22fcc292443590261aa421a901d15551aa6409807d203a283a21ac84500fa01ec80243ed80fa01ec50f8a8714422b74557946528be1aa2028c051086a2772028c09700fa01ec04485030cee27740f783ed102e2174028832d0a520294386802b2c6e273c4ea89d11396274c09c843f04024a5442b43ed93ba108433b84ff012e01ec178808909ea0fb4293805110ba3bec4eb8afd021e0444776845d1ded014602889dc87db27740f7867709fe140c04b82f1011213d44eb802b15fa029429e804f068604341f6885d00a301444b543ed80f620541f68aff15122b6a4ebc9d713b2282456a50ff89d6242a87ec8231bbd2976044802b02be297287cc0e308a943de04485cb0b9a11d49d14a0b886e282a87ac80d101e366a6adc68121e905662d086810cba43dc28180891da20794340849b0ba205646ad4ed18d02168432e90f71da243d687a811f297943de27f85030b4202240f381ef182e005c87ac68109364ad42e8863d02bd305e0f785a10d022bf4015809f095214f42e88111182d41c62038c70a0df0fec673506dab9236926a6c3ff1a99417e00e829c9a9b3b243ad8d4ca0bb0ff45e3505b87f6335a82cc81510c2217282bc5a9005541460c1969a974b204c5d28ebaa07f3874764503387e6350a818c685135626cc483896f28e93c9621b8bf2943f287c7925017905e17f238bc2c70e2d40462e0900b92ae25ea7ffc43715bd2ff621d8bfc9ff710dc7b04ff987fe39d27f4c5ab00553f6631785fc9f1f20143ff85fc9edf0fcc6a34f61887630027aececf1b513cee54289c10fe651ea798d47d04053cbe4ab85c09e571ba4ab64f29930626643e14f218dda2a1278fc11107253c7622583de9e370fec1f38c949e2f0fec5eb4b9d85e213d46d48b9d1b3a204478b4f1986aa2c2a78bcadf20293c5601583a71e2716ac4054f1187fe3ab2787c11d07c13c3663a84071b253c2e2d5818729593c263e9853c9ab3204c76784371ab1065e431829310ba56f40cb4ed781fa4d8a766c3fb07fe337a70ec81529952e7676f8ed48527218c37041978ffa109a04bc0890a0619dc04b80a7182a0f946b981d703ca27944dc8137814e04dc78482f1011213d40cb8b9c826f022409b41978526356a09bc137014e0bc41a18d5b00960a1c02794ed1e1a242c70e8c9d0ad61b241bd8ecd032d26e64f280890a0619dc05383e51ae607840f281d7182a07cc17884f5061e3c2c1a1830d1ab60344025804305260a1c02794ed121609ac2b58195173a3c3470e8c9d032e0dec77c89b91dad3c36409901c832f204c70e8c9d086e065a785c3e5026d2e7621b88131739279604485030cee029c1f289e51ae53c2609b83429ae7086c32e85af026e0d0c0258d5a93cb0f9428181e513c92cae7978da693cb029c0448da9026e0d0c4f28d5b101e20441498d7293cb0bc404484f51ab60a4c59589e49de75a140e943e5814e19dc27f850301120bf40f394b10eea086432e812311f22004404842704720f947794a6994d20ffc783c3e715413bce0158a07182f012c1a14c1589fe140c0448c151632029c33b821b04321974091925d10c6356c60b814b061a03841354c158112140c27f8b19014e07941868d5b06b60d0c027858312152cae2178d5e9633029c33b82fd03ce52c43ba82190cba048c47c880110122c1c21395bd04720f9602f8a6e812f19dc04b865d100a16bc4ee8b191afa305473788130a060bc404484f507ca3bca591c7a11cd52c6604b89dd0cee19742d788050ff6536c281808909ea2c6478383e505e2217421b8b2310c22caa783c8110a060bc404484f517e60f944f24f03907620846c44eff9022279276dd46d0cb92c6604b86770cba36a458c8edb10c23b3a76dc677012e536c4ee8da9143e3b6c74943e587ca356a76dc81118b23a9c09c8edb1dfd2c663fd8b189dff388442389bc9ab7))) (q (ReplayFast.packedGroup 6 0x1d441c5498b87e633a24c2c6eb108a55b24acc4890dfd1fe66ce8d6d0876193e24486eb108a2044ab6451b83ae42e2050c05109ea0bc43a780a10cca193c3fc89e5161230c44268be5184230b413f944f130a262c4bb88f12a3e146c19147f983e619c45438d191ac2389c375944f04fe3552327c0a10cca1d6433686670cde193c6138e3503ce218c76d464f80a2028405f8a570ff2199433686670cde0ffc5fa89dd1ac90286028874f014227544f2864f186219e470e89588c9f0ffc409886705e2273c27a87591a4210e432749e580a21fe43a78a57017e273c5fb86791606079c10c85090aaa086c2578163038a071c27949d581421d3c4ea8e6f10260bc427a89e493ab13d402882f10e9e02844ea49e5887e2b5479087451cbd275667784411da926e64bb967a8ed733dc2208422814301443a780bf10ce0bc44e784f50eb202844dc881113aa10dc764864fa02a2a143b58c4b0dce1bb43cf867903ce193c75749d593aa369a4eec1e7043608644ecc25f02c526e605080510e9e02fc43382f107fe20444e784f51e46275467b8bff087219e40f3821b137a19744dc813112ae165c2de49d59022275421c8cf319da2f74244944f0cf2079c10d89850cba04c494985970b8127563b58a85202a1e7c3738bfb13ca19e40f3864f8e76200432e40a180a202843ac96790ff2295c0f981650e9e0bc427a89d50c9e3b224ebc85f01ca4ac450f464f8876204417884f5202a193c4eb867315123c843a18e9a93af04e421d82f109ea387440890151d3e2764431932913b9193e27a82f10876204480a8845027209444eb88590c9e27645048f21109e23043a18203011a34ba504c43b202a0f9c6df8a85074620b4373880a93b321146988e39109e0234460820293af094435284f505e210ec4089015027207cc05f8a3f10ce275c7a68e1d1f5a34c40468e3893af13d421d8811202a273c32e94db1002201424089d713b214342b0873a93ab07cc4088f23039a108c80a874313c9272e9298322814301443a780a09373182440884f50cba536c24089b90a1a218c50440a189ea0bc405044239022108a3fcc02914a902861ff8f2308762044050842399ee36646b48489011a26f44a0852083d7120c23a81978e1a1d4414b40a187fe10ec77f409799ee35a40468a6680a3028427f80510cca38740448197155a07b40f3809703d6108c33587f888472b646b841eb8cca199c3378e1d0112025c4ea4197814213fc28180510cca286c70e808905fa2c6458381eb032e19ac61a8a1301ce2bf44e5844b07e630220cbc1eb0142022402886651436140c58384ff084638745718e5b15fa161c0cb442383d602840288665084639720f5c0a101120144332850309fe199c3378c2314362c1c58c8e1d188a28942c3886303d6065a611c0510cde199c05080890cca140c27f8b19195a108e43192510cba0ffc21149d393a6308c61086691855308e33586711c49274e33686670cde308a1f6c0470155028605080510cca38741f689d3182b30d43388e2c950f38ac3388c3093a7274c1ff8bf693a719c41ff8d6087db199470e866d0cde2a1c5fa405180a202844e983ed1c3a1944214842b074631bc60a845498df033c071850d003a02ac19f8341070a581a466cc6f119a35ea637c3ff20651fe67bb8bf687db1fe41f64add87ce379a3fcc7f91eb928262aa86da8ff3353c02880a113a613d43fc8845102227545378817180610dc4de89a1128225e41ff8c4b184e122456e49d5995a31123fcc84500a2274c408808908762754431867314de2ab43fe881703ae07b42128443141204e442790051182022c0fe833f0ff209246ac4a0990c62114408808909ea35b45498d9d18de12241248a091ab31b842aa92f2917b3c341ff88bc9a9f1a944ea4c1581a203941c0850d067e007405549d58e9e2752144c38505120cf256dc8c1123a094421d842b084a075c22190b908ca022c1b8833e93ab274c02880a109ea275456d8ea507fe363a56dc811108a305474f8c451c6a10ec56d4c15982a32b61ff8bf8982b10ec1ff88451022362c56d8d6493ab27547ae4bf387fe36a24eac81113a6014405084f5108a27545f98c011896309c2448437137a26844a0897915b92fce4228811087609445f9884f02722474460813b0406075c0458429067e110c60a4bf3908a20446cd8d6b15b726f44d08489128225e42908adb2a3d27564e98051014227545f9967698fb04140554bf387fe094421d84f517e6194442e87fd084a110c637c845102235b46ce8489109e282448e8c1586e211925f9c42b173b0e8c7a249d593a60144050885110aa2ab432c83ff13a92bfe4ab85c295bb59ec2908adb84ea022c1a049d58e8a2abc6018f450746202c4198617108a10ec4088d6d1b3a27546c44aaf89061bea4e9c74f13a52aae1fd8cac950f0ffc6134a71880e31ba537c863144319cc42e4a1f8aaa15843f04a1b8b5e07bc32e4a0f8aaa1432504c9bd12821484045834304ea49da47fc8ff1202255c42787ef0b8127966cc8f211b2d27764228f3a93b71d6473649d38eb2274a4ecc9d91e423a143058e9c93b33a6c3058e8293af211440981391e75254e4a985c293a7274c27a82f11ab127562cc84892ab9274e02880a1173927461d194fa939f11ec2ae850c9397197440484269373) (q (ReplayFast.packedGroup 6 0xfc33a881914de168432e81d7132e2a1456c87d715cb2b7c613866918892b7e338866b1c691f5e33a85a115be2b743eb8ae3908a204c21b89bd117e04ec09881330b9a18f45e34adf908a10dc409884f09ea0e8c5d282f11d5a2b6c62f4ad987fe2a1601f899710321e545378a84955b2ab46b2867117f12ab6334866b17e92a2633a85a1009e012c2e84a85a1ea1e5442284f51ada2b7c6d78c031b3a36543388ad5109e0bc45ce8ada83d71e440f54a67902a0e8c416880a94af0e141a14a1fab1e25ea504c43b08722f7221ec43d04fe49da4f2cecd1655276e244898a922f2fb428f8c4a8ed710245bc474d92ee245a32cc4892971147e21e89e48a3b0eb492c43958c2e3782191c10101510146415880a807f00fc73780510f2a1e4c4ed803f186e1474191843f1026014401f87911cca147c13f83950f2638b43c983fb0eb6328a28fc7951a4514761ff8322872b19c429243239afa00fe02887930f2a13d44ed803f18b21e4c3c887951d6a0c8c69d83951c89108e4d089c112f223ec1d987f50e010e5621f81390cde108a191c66f1e461daa01fc4f5108a1d3428e843d0cb219b450480510f221e543c989db189a19643a6851d00a21e543c989db072a00fc42d808d027219b421e88451022286c27a89a1137a4014476893f117e075c28f82030cba2ab411080fb09020bc44338a570a1a3c84190832302ca14fc7cf8fb08cb301443ca879313b619643c98c288cb31d3428e865900a1284e2cc88728cb31e4c3c8866f087a287a28ec0510f2a1e4c4ed851d17dd193e57f897a8a3b147432c874d087e193a4eec27d18d5196628e80510f2a1e4c4ed874d10b6214c5f1843f027219bc422881109ea40544de82f1117e2ab40eb81fd049227741ff824b0dbe34743228b5e8a3b01443ca879313b61d3428e879107fe1d0c698451d8f2a284c5338bef0f26273c3ca8d3909121e5442d8853087e04e43368845102213d479089a1137a0bc449f88bf12ae0f9c556851d0b86170468481d70cb215ac3048599027656cc36d8e8094cf1e4c3ca8d1e94271e443ca8d328e9b014427a874d150a284c5334a858f2635b2533c7911b39284e336884514251d363a6805093b7216c5848aea8e9b1e5467d46e18cce302a255c3ff181d01460288d7d07fe1d6473a40518e9e014220dc83107c102862d395b280a31b84050867700a2106c255886313b6218c2c386db09ea1d345338bff18ae19141fe8b4294cf218c2c386db05261bac5338c5f0c8a2a1413f957b12e626043b3879f0fc21d6c086838b150f03841314a8587fa2cca533c86316de30024c5c8112ab91d362c388630db62fec625864507fa2d02255c41b014219dc81f841b0dc2028433b8051131612ac0f385978b2e1974404874c8957300c5f784ab13ab199c62344ab84fe10dc42288110955262e70e8eba88370ffc6d486e1014219dc02884f513aa106c4c588631da6276e0f38eda93171bac4c5843913b6199c7b749db90222a1417885971da527564ea8cfb13b655ec13d875d18fd276e4b98981289e0bc42cb8c0293ab0e8c5fd81e70b2e1d3694284268dc30284028874d0dc235323fcc83303061802370c05101421d343fc86e1087e204433789e50eb234fa370c3fb0dc11fe602880a107fe1d36791874d19ee1fe45ca87591b4d1fe66cc866f102211044e0897712a21fe46d3875b18f25a643a18d9e8ff31d146cf95c90c1a186c6c18afb16e51d36791874d13aa19dc3fc87591b5d275642f8f6c8e9b3c8c3a689d493af219cb5449d59b3a275421d866f102227044bb874519f636946d796990eb631fa4eac6770ff31d14408866f087627044a887f91b2a161c36d860920d91fe6408866f087627044a8861720d91d36791843b0cde204427a8d9d202a213c178891d11821fe40eb83a305e21094221843b10c619bc67d8d9504a242e418a84648c9f19b4327451b8a4256d43814423811a275a050c0a10b2e108c28d874d17ee19941ff8e1d18691d3621180a10a3619c46b0866507fe3874716451b8b2e19b43378bf50b2e19bc336866507fe387461344238142165c2118c370846146c6bb83ff13b5146e21180a100a21d340f5850d108a35f47178d23011a10fc409884f1182275443187f90a3639723a6c42300a21d3252ac04701611d366be88130e9928fe1ff8d7c8e9b10fc69189e51cc9108e05085970846316405085970846300c51f874d07fe317a51fc0510142165c2118c03147e10f442284f5185228246264a3f90222fa4b3384371309284e21c8a09891220444de89c1202a25044bb8521063259ea2cbc67915c9108e3a780510b2e108c1ff8139087e13d469d8e45011a275c3ac8eb293af204413f848911fe14841d9893f0fe22682480c4812bc1108e27a8f2319ee11043a784228b2f1d3c2cb47f990aa2ab22cbc7f90142014409c843f108a2044427890107fe28242cb8651143e10ac3278397076609e4370cebb0eb6335a2cbca091022211421f89bd12ae250442788c1027213d45098a1f011a193c802851f0406075c2b582490cba1b842cb84810b7a143435b80d313ae3a7a50fc81113ca38ea509c811087e213c460813910c6217c55681d7200a023409d8e34941310fc68f864f1a65279613f852493bb094468d47f98e9e1fe20f5c01d03d5275607280d3143e) (ReplayFast.packedGroup 6 0xfc46444c7381c61652637c28d24f531b622182f10c5925a64b4961c98af0ddc3e24c2b8b52202a611c379133930861cf92869837079c2cb490d88565354213459790124a1a05fc753017d12861fd8cd0832f127429940bf8942308405f8cf91b26243421c8c1a817f308c25081e7032e1d3c6108679102e165c343890d10ca217405f824916063c8c6be86670c2e565a05fc7d7043256e404180d101a64a449fb80bf275d308e6ca8c2187fe10dc78888131837065c3a78597182e128473a8667102e19e4432885d03ce1f5c3438bff1d9639242b7929d049256e406580d10c71305e4228ec897ff079c1d1928697f7157c286459783ce19e42cb4bddaa3257225d2c56b0d0e1ae25cec217043604040564b958fd2262a5b9c8170dde53e25b7c437087233e24cbc3f3080e31b23adc823103e37320cbc75b10ca12740cb47d39016585456d41eb87f62d620cbc6850f2e205c0f38f090fa6020c051853303d6265c2158807032d1f5e06a87d696bf157c3514b438b32262a599c05d00b60742595c823103e37c24cbc30701ba2baa250c4a1132d2c6621c8cec961b1bb43d0876896132ddc1f88d50932f1a0c2d09579132e079c2e586610fae157c31286a2960f0e7c0ad83b8960710e467d4aff8872318257ec40916d92bee06580d504d6503a575cadb0056078c9434ae395c6483435b915695c71ab4355915295bf455490586af24212b6e1d3802a95ab0214041821a957309ac10c4a8587fe0f9c1fe8b8494fb085c10d810104d529be1f383fb19251e461ad8306832f1e440cb4a5d8b3e5a82524c05526052896341814f0c7a174a505c59f0c4e172a4ebc3ff15b91f5e070824725211d6e40b879724b50f961d187d6826f0de43e24133811a3bc204bc045015100fe0c58606804700fc40c8675012e218c2d0865d03da286c4cb93fd0045025e01f88190cea275c42f96030b420f9432e81d7132e04dc5058a2502662ffc6c78aad1b323c8c128880f012d04ce50586750b4219740eb8ea702661d6c78b48c18c1252fa099c66b102634ec75a827f026622ec09d4133826204cca5f863f178122ee45d88c111f6213c3f8c7f10765275e09b89d71b5128963c8885c93af04dc767413b8cd604ea09bc759026d25062d095c2922f09fc13e8c66907f1fd41d947d793ae1092354c27f1a7d18e622a92908a37011408180a88527101c6394289887233d2100c0e521f1073692b883a82bf20349934159900e109209bc03f0b4219d432e81ed03ae286c4cb8137039a0804011815f1b5e0a2462f8813087e3ab43c8881910ba2114a3e81588513204c42284371c9226f445f8ead1a7e317c04690b8840307346d7803f0b4219d44cb865d09fe140c0e681370f22286c04482010a363b4414483fb149108061498997086e317c33a8791094e16842e88201102604c432e81d7108a29f475642938b4219d44cb865d09fe140c3c88a1b103202241498a6f0a36306c3358a248527265c149866b07f61d445ec42938cea1e4425385a10ba208041fd8751199d073601f81cd052600fc2d086750cba07b450d899707fe297228dc79103da2baa1f2c293007d073601f81cd0527168433a89970d521972100c58705264aec93541cd839a0ffc3eb41cd87fe07320ffc81f1c81073601f85a10cea265c50d865d03da008c406813703ae211427a843b137a22fc4a081cd040242e46b6808d19f507363c8881910ba36540acc43b0f2242e409d808b026220fc2e84137807e168433a865d03da286c4cb813702b21aa40afc02315c9056601f89970b4219d432e86a9007e265c0ac85a10cea286c32e81ed026e07344098917007e168433a8997143619740f6802303fe1bac0ac8137039a13d41f28d2b1c6a09fc046851b090e2ae42e585d10c7a099c5d8815f04962a247f343e58b4219d432e81d715c507fe09b8eba839b075c42284f521ea33e45048d9b150a07fc1f281cc83ff1e4c37588630b0e0a4c31c86da839b30046cd90f5108a364c4e089bd039a09444bb88bf03fa07fc09883190ba2121ca8f4a859802075c0118adf1ad6364c04689bd117e42e209bc13707fe00fc2d086750cba07b450d89970d52297231cc63904c6043408087e124d61e7c24394ce94bb008c556413787fe04dc3ebc03f132e300a09bc159007e265c2d086750cba07b450d840f026e1aa63c9849b1ab6160c2e880450a7904de504880d03ae21143df84f5004627044de895112ee22fc4a08201217204ec3548131026e2b542e685d114be0d4c30484870a7e5724a8f87ab11ca53f2011c7d70a1a008c00e8a5d0c7243da3ebc86301a6155414996430db508066788d65011a1484100848702621742354cd67011a33ca0acc03f0b4219d432e81ed1436265c04487950fae140c27f8a8502b21aa43358a2515d51aa627f850310321e5453781ed01122c0457543e59b2619ac6004159950a1f5c27f85030f2a00fc33a881914de168432e81ed1436265c044815915f6204c044843715b60f946258a250d512b6e0448b011d3e1aa697986a887cb10dc4098795108a02241f2884f15b61aa41d183e715424bca1f2c795161a0f9257dc795151a0f92575cc1707c92a163eb8795007e19d42d0865d03da286c0ac83ff15091aa63ca86a895b30e8c2248424950b13fc28180890f2a2a4c1f247d78f2a))))) (q (q (q (ReplayFast.packedGroup 6 0x109a10dc1e3028e086a18ec66719790c6618e91bb20420c648c4431d9ffa0c4418e90129ffb3ff418a9180a41b199c35f499783ca265a8efc5a72b89473e9d7865ea31b03948c651cb86b60d843c051b986b60c128cdc23d031946560709330a31b034c1c55047a08e06b40cc8f6aa30b08f4092818aa30711d401547338a961cca8bfc76505f145f640483b8a27f0f841ee8243031932b640b913f102e40fc656517b83062b7495b94a8a2c30db43de5059a0b234fa8afc5e11e95451671184451bf5450e957839d07c544fe1ce95c4a277140c2995137880e10245ad4b1b83422c6a1f1c3e307b5440e20383f3192943de33c85af03ca43dc5fd8660a1ef19e476f865d0a1a079493c41e183c2197287ac831200a202a3b4c9810ed142e664a8445194141c658f81caa0df0ffc838506da3ba463c18891bca0bb40141ee50599d920bd4711503f90663c4a819c3a100553dde24c8f76a03b091c96a4a6f80be03745375015848a074a802c3a500553fe610493ae9f3f0dac15d429387fe0a4a7bbd5b100553db633386691c5d25ae4b583ff20dd3d8641985ab074a202a7aec67f29153d16053958a9e77060c1ed4f33829a0ef2790c80907b9365e6cb876b87fe1daa78dc25f0db93c5e595883a9e23116422d914c9e1b11145c54b7787fa31fa52dca5b08b2118c8ab4a5ba3be116c8a7406780b2019a0f5cb7714b607aa784ca5b080e2d2a783cf0707de0fc45ac4f07970a10146494d559aaa3742780c40907e6101c5a64eff83c2198277dc67f20b13bde090812310153bc611d86a292d725ac6d74eed8d0a50b276fc6790cb53b6e78d8c7e9dab09ac10a4ed384e62372767cf33299129be02e80db08a60f6a4cbc5af0cb91ff640f8e8e8a531ff453785288ffb0ffc4cb452f87e62e1a1d3c3a7017e19fc2978d1b10120e8c76785cd029e1ff2768c603280a17f2766c4f30eba4d4a74dd4f1042d1ff63fe8d8f906e1024b2e49d985e23b32297c7fd074e02fc33f8ecf0a5e218c68d880910060e8c4ec85cc97ff079c33046a98d5236ba297cbff0a5d096612c8205121914be1d387fd1d9e14bc74d929b1b1d3a6e05f867f1da23a6ca788d8f029e073a74dce9b042d3b4605f825f1b1d14be76780bf10c222dc05f88611d9e4ab405f83a710c219fc82c879d1032079c2974b7794b62dda767c3a70c6e02fa766c4f50ed93a7606880cf08a91f5e69b827f1b4514be05f867f121a1f5c12c852e9d37053c6c74d5984be1b924ecc14f252e363a45bc803252d1ff658383a68c730de4b3743a79a3618e405f867f0ffa218c42e8d59074d18e668d87fd13b202fc33f863907460e7c41b88b71e8918e63ce863910b93a16225951c9d0735dc1db4b9d87e6374a297c52f04312a16321938c93b3346c74189d88d9b12247244639817e0e8c404867f03ce521433086990d2e1b34044850d043218e400e80d1015914be33f885d0a5e56fa4ecc3a3073e308245bc3a3101202fc33f81e7290a198434c80890c72037445b8a84874f0e8c1cf83a7101202fc33f81e7290a198434c8697011218e428680d1003a56e44ec8b9c9d0702fc4018e408eeb1a543ba4e819a7a09fc6d54e7b9e0e2a3273bc935128d397e4308645252d390643095909c574b24a724e278b024e5a18bc7a1062d15f62c4857d01cd389634185cc96130ffc6ce469f87e637ba2cbc14f2b0d02fe05f8d1b07460e7c28f40bf817e165c94d8d1b07461a7c5428d1b017e165c94d83a3073e1a7c5844da7905e202c6cfc6f70055366e3068e809b3312542e84d8383ce360c3ba4d97a0ba36ba6c7ca851611360e350890c9aef0a2c015451f87fe3d1205fc0bf0d3e3aec34f851f1d59284e5098972984336bc1f38dfa8a3f1a7c69f869f0a3e3b2256ec8332565147e34f8add0cce3084407851f1b5d35ce244864f2cf535a62d494fa95bb1a7c73a488987e60ffc6a447d38fa6264a292cadd1b250c6e48f8888862f203c18b898d137614944cc89810f8a0c445754317863626644ba89832af60c5c5754d67868e55324dcc80f108a26e26b2c2f1063d356e41d92572af52e8e30d860d174535663c9925a9aab0fcc1f88b9e9aa310245be49dd84fe27726a7c0c912c61a326a6c37b2cda55ea051c0a32c9122de33c81e70a0622dc56d4d3b8c4e527a4eec9dd19f52c0e21b8b029a7309d41dd4d2f8ade1b5267bc275076d0c6e37587c506260c6c6aa8aea99db1d7c6354c6d86f211946368cf71325306e0a7863f0b992bee1fd8c6a95d71bac3b447d395f655ea34fc67903ce20543e9859710561dd42d386310d3e19844e7850d0c0600a400e95e308ea2e741cf95f5037606e427994c50431165e0f385970cf2079ca4286610fae2d7a3e9c67903ce1f4c32388b71a7220ac9d687750b4e585488c850315d52bee478897c94fb199c6be48b78296028c10d47d38cf2079c40a8d3b10a6308457d8c1b2b864464a428d2f250e140c3eb882b0c62201c1d38a7d0fa633b402288b704d534eeac98d39983634be0f39119290a13fc3eb86a29a3f56843e34d1d9e5a49d268dc1e7250d346624d8a2499f315ec9b549b99372270267bc27524f52d0e2448b4299eb505c2654cf3901e1492676c217043201140b14ce981a61a8a05fc0bf1843079c610491990f22462667c3f3153532b62d4925e98f3) (q (ReplayFast.packedGroup 6 0x214642c88512ada039aabfc2c105dd29de1ff8a76aadb1a6caeb4b9b9caa18745cd4baf8c2e186c5d7555d8f1e1bd43c0555986020a6aaa7c38306854ea61b893a8aa9b1cec95c83cd10151f4e17a87d2aa8b3bdc0154433a232598432d431f88660c7aaa0d4b9293154e602280b0aa6f1a0425385caa55b4ab401552f78ace4bda68fcd1f0e090cde28383369ffb09047fe55338cee196aa90c229044208b4845551d80a6015402c8f68aa33216c10c55158b3e544641981830c05543e40c867510b9540e42d833e86570cac1c644298f1e0c042148425100e195c3c254fd8ace526aa7dc7cf2d05504e34185d08b0f161ca0954f9810e0d9c98e54f586aa0abaa71c50309093c864008f20a9ab0b741e992b88663154419854d386ce0c32a67c2f103ae104c2148e06a99b1a042e954cb902219bc4c654bd9f723ec47dd855104de11a499d54b188d209cc2a8933aa9472c44532827f152152260199488a94300cc9a0549b86da1ee2a4bc19d036206d47b5549588420c32a45c23f08424b1a83bc22520ed52261698064a8ff0d7ca04547b88da152425a54778c6e59d2a3ac24103e151ce1228190a8e306a41248a332c213f6e03f807d1fb551b62a38551205928f61e28a3c89c7138c27386e495c7218437247d981f61f6256fcae315bd51a69db801b2645519e1b182b8a8cb047497e818aa8c72adc02180d125b95186084939aa33704948cd545f8aba11ec265545da89612d45a3c00d00264c2a59ec25304a22cf23c5c78b188e092c5d9478b84a609445a346138f16184aa2dc5530f5951662839118a8af04740c75455848606426a0c3f307fe3502a29c18303a551460aa83bca89f15042bb544d8cd6565aa1fd0330056050c1dc542b873a45eaa14c80f2ab61f9c3f28434a847055431e85cea83f056c4b6541184ea50328ddc81b2375503e146940ca7fb142c32d53e38c863c6a9d4c6eb12f2261c9d487009e533ca43b353cf809e404a9d5c3492d253b6e76d83fb07de354a9c8c30305fa02fa97cc235010a043c97c538f846a07c29a7c21110b9466607e938e9cf7014c9a74af3852e52cc9454ab785ba0ae2550c3c528212a4e2a793e6951b150c534c5dd27cd298e085805b048e4e424f8c08706c6039a484c54908da12ca378c231279d184e3788780883319d4b3143eb81ea01a2132c8832681005e84c861304ca2bcc1f58021002e18ec323816287d7099457986132c3e191c4f84265952629a41f58aa114d2184c8cc8a8d01be036c3518aa504da065406d80cd2c1e099433c841912124a4c531863b15d12a8653481950c26008400b81630c762cb2546ca8d156e0fac5504ab781ba036c02f805d13da0f6a20cc05f00ba0f6c1f0844310120e8c32e8ab703ae1062534ca0323324eac02f805d1cf629a41d183e0a757191c309c26d00ba016c9d581d127c6280c3099046a7c7017402d81d12c3e27c29e8c92d24fa05d29d5d3e315264eac06d80cd00ba016c9e853e39526037c06d86a32332017c02e805b0042005c0b2816303a60814107865d07ce20241f08aa4a7a3053c13481d2a7570ff45015199a1322cb44168a9307ce2a9284cc3ff1525333e2a8826f26752c0634194688b2f1a0c2cb4419873210c420c4aed8c7a52fa567c7630f6d2a6e07b86be94f316642f14a3d878646624f9c3c307824262136c26d15da27cc54d88332c164eaa50bc05f00ba201c3ff83e093e728f41f98b0090e70e5c439426d947a2c044f98a3d160229e49e88a3d1602285c0e3826d199d285e9e88609147a2c04410805d00b6072c098814d02aa285c56785990cde16f44ab89b3147a20ec580426d80ba016c0e592af04d94f4651e8b0127a227ce20489f2a7a3017402d81d303a24eac0a6826ca75728f45808a7987fe29e29cbd50300d128f69cb875f14794ea6575827505e20cf29d1c78f28b94e5e20383fb07de2c0453c961715354e261b395fea6ef1cdc7cf536b92da0a7209dc43b02752c3e2a18b0e888f08ac2234ac1878a2b02399c6870e653bb60538eec97ff19e45ff4c1b8d06306a504c43714114d863cb9494945b1e3451651838ce6460a4cbc679132d4d7e33a94d291f3047447c535d905a397a3dac4810f694bfe1ac92fea5df0154977535786c250a229bc0552c5d14d629b885b0a694d262dc848ca6771c4c98695f6a2b7066c587927d134e0044001915a9e9701f47a55331901e5562994c285076d4c9e1d083b8a63b043c96c530788720de42325303850a49ea97bc3612a614b5603b81830c66074255cc08501062ae295ac083011214ea959c08501121982958c18707c14ab6802903ea53b05f41f047f983061fe440494a8a52b2004401812e9edf28041fe8a9093cf10241ff89e694d329bc5344f119e224774231915493af275c7b752919066180a946c8070ffe0f7a942c3dd02fe114a940c735101549d612384529eef12b47bb525d8b521212784c3a315b930ae4198c2a8ffb59cc3fe438186820d0c1c0830c83d707ac1ff8f08a48b5a2c11c890c95572aac6b55021843a08640a39020a3770e74a7d431f85ea0c7a675c42f19d5460e34a94da9c43211c4228e20a30312642d185d09e2720bc7895021810a00aa7b6cf6d1cb619a47164f6d8cce19b471a4ab98196035455c4e379eda39743368e36a02702248c14ffd848e) (ReplayFast.packedGroup 6 0x69416583c509de3efc546892d125e49f49628177001e0aa2531c2c51f8a0dac238c72505ca0aea162c79f2cca4c8c7d484711f6a0b140ca94bd1f620b94b32879f26463ea42388fb5058a0654a5e8fb10aa2041c2748fb927ce24b4987927d12925924531532b86224dbc9954a6380b605dc0bc9505043e08bc11880851f6e3f0c1b48a6301ce3efc2af9607233152f61a6855126c61c4c1e282af11a6235c93e89312c6205da238d6650aa213a47dc93e7125a24bc987927d258a25242388195297a3ec41ab8713078a0ac40078176a97b13a47dc82ed297a59261df83c325723edaa5ec1072bce05e47d5821f016a08c404293751f86157c2ac94611f7a3efc3df944e88e313a4176810725063ebc238935986ba4d6415d447189623ec416394bc858b041c2748fb908d20b1427792dd08e23efa162c10709d23ee4b32855100b600740218faf058a3ec42788fc109de4f9c7df8929261e1f0407e9317129215dc2bc850f20d61aac7e1823b0abe2fec4f893998ec653cc7d942c5858a5924389892f258a57e2991cd671f8a041c0df84e9046e12c477193991f6a0bb494193231f5e0064b3380e52ca5599e02d937526fe3ec4a5e930d1f654e667e285512cca041c0df84e91f7211a4259930f129208dc3e080fd273159962ea96671f52599427484691f7159960838237037e063400d84ef25ba3efc23882ed1f69573e2ea96652cce3ea411b95ceaccf177447255cf820e06fc0c6919b0322573c00d8fab077e0d841b6836706d613bc96e8fb51f6e3ecc7d88fbf058603f41399226accb159c7e1965b8bb223962788fc090cf03dc0344471acb6219c7a343138aa2267c98484b906263ef434584711f850be61a982f911ca1e9ab19c19d25c11346236846b1f7613447dc537180fe58ca9b1c2cd1e8e4b364c78d6789de3efa4c7c2cb0f820d5c38985511ace263c3d54d678e26154498788d1096a004cafb493f81fa0d5c1668330927b15242a18fbd1f7e022453148f38692015c985889911e609cc4b2830f1f661e9ca77928b0ec6107494349118002002c96647a995823ea23b6d3511e8d14867d4951726e111c610f86571f5608ac1148fb71f520da41e98454862700341a687c101fa150c02c889b26c6253c48885790f5219a4236846908e2004c07e854300b23b847728521127a24fc4c089a10eda0c4c2178d66acc711747db565d9f6a219e1a680fd05860cc47d887c10a860b7c7d7803300d221f4442893311ee0df418783111f66219c3b187a8acb70b0c17282eb1f62333c7d7565788c63eb2b27c94501f64a0c0e18fc12be61efc173530d89d23ee426e84ef1f7651b43898469261a0fbc4e156498e2611a42a884baaaef151c07b82d70f82501c9a847218e4255da04dc09b0439590e59d8b3f0c2e2d12b1dc3b712da58de0258160ac5f10e421d8bee96cf2d9c1fe84091ad5587e30d861d1ca556463ca83852b21561631995849c37386c2228df0ac3b37bc2228e16ac2f34242228d169e1b3c345c35615a10e1aac8454f639ec63dd40d090889ec706dc7b156119c1a451430b83f31bd134b669f8d2d0c2e348ab07c5fb1015583680294a8ac1720cc30041e18cf20782b04c6850a652d9e5c883ff16cd41aeb03906b0a2a3efab03c5190a223ef2b02c34b1cf54c8607b9321289d580e0cd8178abb31d14aec4817902e206c14e55ff9c7e3abaafac2230bba05e2af9c5432cd5558e0759562abe301140b255e58a22513c3b295e3928e24d427c55e1877e270aa27c511289d577693e888300d54d5607b857926aa4d02aecd5552aa20d02aebc1ed2d152a0621d8a80a00f24ac29b8011096527ce4f99006aba710ac11f84249663096c36e425384a62cc2ae8c6670cd62f42129c25304962f4a598cb5104a22cc2a38c12b03e138366e984451c11377e70684451bbd28ce51994712c1938a633786711c5129b61ff8a6cab970ffc5394a858cfe097c54255c782b61a0c56a4a158cca2854697c14d15a9294e1ff8a5295e319a46974ad387fe29ea558c847108a2ac2566cacd0c1a185c5784acd959a184456955c587fe28c2ae1c0d5019609a2adfc56f0d7d55a62cc860d0b792af63cb95be9433020c0439568942b285433786710cd62af4abe8ad2942b28543368667142255f450c4ad793f6186c56b55bf8d02129c95a467b8cf618dca5255b9906e07aaad6d3ad204306341ef401f803e020c01380190cf240829b3c083010e4d9a8e7c0d901aa022404291ceab03215455c55718106021c4298340a5534aa442b50e78cda56b2473c089010e57c23b4c31f05ea1da447350538106021cab8504fa0a63fae7f581f921d1412eac0904a9fcf3f9c87381f9209d4fd6043808527e92a063358a80954728041f88aa2ab6f1a8cadac6730cc156b6abc8ae6ab13036406b8089010e56220fbc1f704a9569e98784b4a977021c04294baab470a14799559f8d02129cb1d9360ab2f00a42d6911928eb51d432d41cd839a5702acacc350cce3112616c66b0cce30b227fc4ff0d2e196a44fc0870112227aac8c2850679563e406899cab0f49eca59804b2ab155b624495c0a65b0ca443a46b5a65a1ad2964d2cf02ed362e2618602855b09bc16482ac9a53205440d8528922f31d46c5827b19e109e648b8d2904f23322291c5232b6a1c1242cd2c90dfd))) (q (ReplayFast.packedGroup 6 0x56999940104720bb41758fb11f5e09bc00a8fb5069259fc46b8931058a3f141b6893d2b9e4f9c2748fb8a6670b147e2836d127a573ca008fb1020e13a47dc93e7125e4b149998fb506924c8c7d481bfa8d206fc1df95292cfe3eba999c36d2665500626e8a631f7501b62f78fa92d823f0c11885d500c206840bc88a9258a01b47d88aa115820b3c7d98fb5010e281c7db962501ee134e2698fbe80db17bc7d496c11f8608c42ea81a102f249f444196c51f8a50049bb8fb5058601b2b62c231034205e493e88830aa65b147da872b2d855b160d080f505ae0d34980800100c95b0e1ae955105763ebc16180332d015b062f489fea8031cdca0054318bba06940bc53b788b23ed200acfaf077e3ec402b83c51f5250c49db81bf1f5604540c884e909ba13bc03e85d51f723eec7df803d0a8611a4a0a8014ad7f11747d656bd88260772007c22f00aa0f2c5179315263e234400782b0945f00240058a2e9daf1f0476b56bb9f520f4c7db56b984e20d3c16482aaac0704247a38033021a3eb40888fbf01d20344111819b2d723ec4b5d85410a863ef47dd82bb0582517c16183bf0baa01949679602ad7703a40848f47021a3eb4b5c8fb10336088c019807f01a6034477196bb1f760aec16082c3077e0194974887d06a222847db8179079a0f542ea8cf4ad7704347d681091e8e066c111807f00a604447df80e901a6033c8ad85e1294217547e1887d110e22044b8894f2cd60d4c7db8fc527be1efc9b9d3730d455ae6111834f16155ade0ca819b03163ea2995c34726555ad617182e52cba3d1ab24c5d50bc25922b58c3691dc604acb58880b207e20bc16056b1822a05a404285d506d2017c39782bb05820b0c1df96b102ee22ac93e893111065acc7dd8f0b24e657a43bb89091f795ace11f80850aca039c26e80e90ed95ac67d481a503423f04b57c4f11e8d5ab649388a12d5a0efc1e98fa9034205e2b56c58f24923eecb55c70f09715a961df83d32bce3ea2b51c5f71f8549862a29260ad43091c3bd95b6acf32c2c7d8566f8ec60c32b19c0891f7a13bc7df8ee989ba1e947dd4c39ad2a2c3e38787cf0f7527d602d810901cd137e1df83d32c663ea2237c45b1f6d11867e1846f0bb23f040e08fad044e4b7c9e283bf032a014c074845b1f6e0f4c7d882cf26a2220c44388c7129e11844b8800b0551118611380e901a6033c0668ee11dca0d249c183571f7e1abc4fa82550aea1184338899c88df3f0c0c193c5124e11bc7d6806303aa258425984691f722c3c26f8fbe961f089c357869088df0654124951304ba043413081c11f6a3f0435585d918722c3c9f384b312ba117c2378ee90c3d59ae03f835126294f160bf805d032a0efc29f905d1e8e59acb3c966f1f7615242a893c51f7a3f147d8808906d6039ab37c1832cde5a7626a8fbeacd741747a380b9018e060c0ca83bf2cd63efc2a185410a8e3eec7de8fc5099a517c7dc870f0e6e4cfc7d8887d059e4b7c157566b8a7e060c0bf84d31f76153cb358fc2ad2713547dd538386920d3c7da93831f6559ee2ad966b8d861a8a82ec1bf20ba3efcb368fb709ae3eec2a8893d06da3f1282ec18300ba150c2a085471f763ef47e2808908f6517cb3588310e6e01bc82e5679830659e403a81d4acf3544cb37c5430a82151c7dd8fbd1f8a1c8ca2f53c58172031c29f85490aa23ef47e2808901ce0d9c1b08fb31f6a09cc16693c5055159b622d8facacd702242a285471f863f1403a9272accb070499a54ff88ee53fab02c05f1dc601940168035005611dc7dc544f832a06dc99a8fc08f4b03ec23680590a82020402d87a51f6a11c4b02893712924c541128227044608847db8fc31f523eac092944f2be6596e7e081c32669513e04285410f7e1f047e2927329ee4fa63b184fc8f4b03ec236854100b60424274951b2cb63f0cb3287a5044a088c1108fb71f523eac0e180851f8249cc9f48fc512924c3c48484b50baa1c4ca78894787a63ec23d2c4e91f72042417680fb08da01642a080810f4a12d49878949262a513c1a292d08f4b13a4a8d810905da239407d846d00b2150404093e9128e251449a897109f20d143d293331f895996b2d8fc309d2546c7dc810905da03ec2a084f125ba3f0400d93e912924c3c4848a8d0baa3ea4122818cacb713a4a8d80fb0a821abc2ba8949261e596c48456058a8203ec02c808108e25814b328fc2ac0b1504236930f096a24242ea88d100b65814112822304423edc7d48fab010a53c41df83d31f621c4c16592bf1f8a3ecc939842108a1581623880590102150407d8971128a13c407d85411f8258149f44471868a0d241a68fb108e23f12b32c2270d5e25c44a285430aea5816274951aaa7701647da80fd05a600cc034887d124e4b7cb028fb1069209bc49f82a91f8a0efc2b385611f863ef4a9d8909046208b42ea8fa929e23eaab02cfb501fa0b4c0198069110e253c44288f710fa249c29f96650e1e599c7e285670ac23f0c7de8081121217542f085d91f523f040e082c123360f4c7d58fb704565812b33cfb505a603f41a6965d0f8255541be83111f65599629f80fd26123ef42b08fc50f820c4e1898578a88b00cca22564983263ea2b18cfad2c0f118c7da54bd85ba0aea49ec54f127a3f0a9b7c4591f6d4c8e5318fb109e213a47e08fb90692) (q (ReplayFast.packedGroup 6 0x3efc4e28f47030a3ec402b861f1f5208dc7d680fb0a8608f47d5807d043e090c7db8355262a220498796e10e264d0400384b4a5ff0b3cb00495f830a3ec430f8fa904863edc1aa821f047a3eac03e96251f7e08dc7d680fb048a3f0c02b92610f7e150c98a930f01c603844af49c5ac4a3efc2a1861f1f5208f47d5807d043e06147d88057046e3eb407d82431f6e0d5498a930f048a3f0c07180e124c21efc2788fc10bb2257e25c8a1d0e1e1eec7e2461fac4a3efc2a181851f62087c30f8fc112be3eb407d89c50bc23f0c12382411f6e3eaca828355079601f4977819b2d5d2716b128fbf12be3eb42a180fb22b63d1c30f88e492bf58947df8543030a3ec400a8235047608e47a38fab1f863edc07b85e11389187eb128fbf0a8606147d885dd0c3e3eb400a823504723d1c7d58fb701ee271230fc5dd2c4a3efc2a181851f62015c10f8ee501f61adc0cf92ff11564bd4498894f12be23142598a1d0aea57cc30f86210fb20034336843b262a0d24ac752ff833e06147d895f52c7e4bfab12d62509de3d1ab12d6251f6e091c7e196dd04863ea411f950504723eb407984e109aa3ee47dd80352d1e5902b12d6251f5208dcb365625adc206147d883cb06aa087cb1296d51f5a03cc5855625830a3ec445492c5059e06147d883cb043e0384b129669257e03d47d78fb31f6a27f619389fcadbb08e41218fad03363ea2aeed6e3030a3ec402b821f25ce01f47d5823d047e14847db52ff87963eda0d1c30d081e07720c2c18503463eb400a82372dbe3d1a0d1c1a32bba06c40c2d2ff114206147db966d046e0b14b6a56d781f203d40dfcfad002a3d1a0c2d2ff114206140d182432c7e3ea47dd81bf11de3f12b1fc21f048608fc1238fa92a0a58fc7e152ff834621f497f915fa2be3d1a97fc1a305c60b7c7da8faf01ea52220c2c1a305be4bfc7a383bf030a3ebc019806b10fa22849a18fb7077e2284b3696d5846e08d47d492e11f554d0e11c8243047e3eb49a18fa8a5ff068c8afc01522be3eb20d1d6e925fe5b5c0d152ff9f5200547d696f52daa0efcb738fa888df1cac15d41a39f52061410f8f472dc24bfc079846f1f825b740d196dba4fa220c9a856cf83423d1ab66c19d1f594bfe7d682391f6e08ec7e182351f56038415d82b92dd61c3c1df8fc525c2154c1ac88a92d9e259407a92fe88df3d1c0cd846f2dd63f12237cf47033603cc10f96db2dae5bcc000800300664bbc7d7834d06a611bc7da96cd1f655bce0cd81852dae03cc10f96f300ca0024aa956f3adc2014c0c2821f01e65b5c9ad92e71f560d6411f8fb6adbb3f042ed96ec87d300cc7d7418581c20b0c15c82c32dba06141f496c91f515b761f48fa9046e3eb4b6e8f47036a2392b6ed6dd07d30b0cb7983e91e8e06840c256f7915624c425c56f385865b521f4d6f30e1e00547d682c30e4a1cac7e28fbb07d25bd60cf88e487d313a47dc83bf002a3eb46b3855108d203ec1f484b51f6e24b411f824724fa54143788fc2ade70b0cb78c0e105755b9e00a8fad09e213a426e84ef1f823ee47dd8fbf2bea49fc546418581c23d1c0c2954b2cfd06167a380e10e1e1c9439587291f8a3eec2a896e71f5208dc7d680f3286a3ee415c80db01aa3b8c16a83d1030a53fc7d756e78e4a3f143958fbb0aa25b54b768fbb0bc21c3c10f83bf2dcd5bae07082bb26ee3eec15c83bf0e1e087cb758fc30a9e5ba47d485e12dcd5bbe93f8178add3090c11b96e8addb3f0cb75c24704765ba62378facadcf05e445589311e951a462ec8a930d225b964b1892cadc73f04a8b81b3046e3eb2b70c1b11f5a08dcb6fc1a11f515b767d4823703623eb2b6dc5510a8e134c7dd52ffa5fe3ed27a5c5e1097106fe0df82391f5a3d2c0cd95dda2be3d1a0dfcfb7037e5772b68d6d11f595b6643e88a113f157767a381a11e8e3edc1ac846f1f5a08d411d8fab1f86154caee80331f5e0b6cb6780f51f69577611a9505058657744fc4f4b9e96457e17096069e97091c7e18553047e3eac03e9505043e03847a380f32db2457c7a58fbaadb30d349db56d7877e5b5607082b887d3087c1ac855107d217847e182411f56541403e92ee87d314dc1f4807f001a3ecc25d870f2aa94d0e9a18faaada70c9c1c756d188ba3ed2b67c11b00fa087c1e192eead9b5a24225952c9e9701f47a588910bb600d47e084cd1f715b2e2b284caac070d4c7e283471f6a1c94b0156c9802a5b1e7d696c587a611bab60d5512cff0b547d755cf821a1f7aa34c2c306d60b9417182df0e4a3d1c7da8faf00664ccc7dd854310ce21f446d891f28d254ecb2b54699f6a0dac3db876329e63eccb4194619f7a11b427e540187a64dba999c0330e4a15ac26793331f721d8c433887d11b6247ca798fb32d063ef4835854108d613e29dbc2e31f694cce1b585650f6d4c8e00a9656871713a47dc8469077e0da449e8109002a3eb4b19819d0446016c3d28fbd096a24b493e817902e61784a82946107163f0c120855f25e5298e23684b4858b0f0c7d441bf85c24eda083c4db1f75005608384dd1f760b1400a8fc51f6e06fc7da82ed112906fe2388a631f624ccc0df85431acd06fe2748fb914c63ec41628fc508e2573c9f39323125e3ea496281bea6670b147e282eb1f5e13bc27483c12cfe3efc7dc88d70a8611a449895cf0965) (ReplayFast.packedGroup 6 0x4a0205ec345004200940838fb106ae0d241a78fc51f6a3ecc05e80c1060e4bcc3dc40c19f620d3c7d983551f6e03042108029004a008400d8adb017a0d5c7e28ee30ef203cc7e184fb0b563c542fc812e89f716bcb5040f39f620d3c7d983571f8a1dec7de876306aa3edc06084211f56103c1a48fb5020e00941a280bd13ea3d1c0108a071f5a4e0c7df80c7022a298445788b5110224ec27e84fb000e11b4a8d8fbb099a03cc7e040c19f62041c1aa8fb7069e4b8c7d940bd9f620d547db8345020e114c1ab8fc50ac23ef42b28fbb08da159c7e1802127063efc1a78fb306923ed41aa8fb7018e030405e81150052006c012840f15b610847d58a61115e22d449d84fd12861d8c7dc96711f5e09bc436803309d23d1a9c1c3571f8a041c2ad938292cf15843bb953c8d1b1aac2a28967099e3ee49aa868c92c33d1c3558545037e133c7dc933f26aa21f44b0868ca6ab018435581bf046208b411382331f523eac7d68fb7010a04940db933f110e253c5b9847b0aba281c7da9625098a157401a86ab0a8a4d543df87c1279a3f12b12c1070996063439181952aee3f12af0c05300c21aac3048545037e041c771931512e222044a2933f16e60654a8b808908f615746a785d5099657840c8871d003616bc87a55e39f7218240df856b1f7613cc02c85d9002a4f9c7d6930f044e4c52af0c0530d5606fc08393151a9e22042ed933f1f5206540c655dd8a8e15ac7de906b16e61d9423595e2ab4f1d947d9494780aa015c4a38fa8a8e7151c2a8854d1f7e3eec7de8089135d513eb6d8172a7b70d447d953d7845e220402a81bf2cd63ecc43e8927001200444b8835506963ec47da93d71e8e4f6c1719554a84b116c0868faca7b71c3c39b899f1f754f5e17087252aa94dee1178055037e066c96c933510fa220449388a102e6002400892271f8a4ddc7dd8543133e59ac38795551f654cd60df9340a5b308bc02a81bf0002001c001803302e63ebc45592f52aa224c4387899f1f761cdc7e292278a8e0d6498a4ae180ae09cc03f81bf059e0f0491392bf1f562344570966b1f8608bc7d48125289e4d42931cfb31f6e21f496f82cf274127f61ad89fc87d70b341f5486b8d5e089c7dd854309e21a447e0471b9f723eec234854300b202240df81070abe1c6c7e2886b1f5a498c02d810913ea4dd49bf835f1f623ecc7db8713044a569cb3552638112157c38d8fc510d63eb47dd8fb91e8e498c387871326f5498e2a181bf036250d2435cfbb0a8606fc0838015021a3d1c9ba8fb10e260d5c97f471b8abe3eec7dc856b020e0d844fa8f4709e61f3c38d8fad021a573c9ba88dd1f525a447d8471b8f9e041c2af836113ea3d1c2a181bf1dc621ac3879435032a066c7d4805d0bda4cd4a39801b005204a438d90f490d700d4234854300b206fcb4193df1f663edc03f822506a239ec98a889311024cfc0ca819b1f525b0499a8fb1022a21aa5b9c1bf0ad63ef483585410ae906ce1b092d881e703cc0d99340857f06fc2a8835316e608cc11882271f6e3ea47d6835f057e1c3c93142bf86be06fc2a882bf24c7498c161833105c63ec2931c10d037e041c7719653072607043df8fc10bb21aac93184b8857f1c4c7d882e307a60afa5b9c1bf0aa201641a9807f12e221f45b993d70e263ec4aa88faf00665b0403453d780fe0d4c2a88b7300b206fc44c92c5113624c44b8887d020e21bc4cf8f4b0972001c7d485d526825b040ca8fb12bc206425b9c059037e226c498897110fa041c387886f133e3d2c25c82c3000e3ea42ea9341032a06340c883a502520b545b98faf12da5a5a4e2c35d05c60e3c2a1855f11ba3ef4984892f12ca27147d983530eca1eb24e2c55f1f7a4c244988887037e0c9c7d78033138945fe1a9917e91bb1c3c46e937bac9a3ec2568c2e30575271616a806891bb27147a3870f0a8606fc02c81070e263f142b383610f6e4f7c3b18fb715a24dfc0738fb3010a09cc46e8faa95a30d5402e8fa9045e2c2a4e2c107002a3eb4b1987a51f7a157c9ba89f51f620d843898fc48c3f1decaf445378a6e12ca151c5dd200d061699f8fb8820f58947df81070a8a5bb2083d6251f7e087c4e28fad05463edc121823f048e3ea4a828fc3033a041c7e085db02ea22ac4b38ad0820f06147a3861f020d0a8e4e2966c847b067c7e04185938a3eb4b128fbf037e06147d882a300fa00040048fab047a08fc7d48fb703365a3ca125343a6a221f445093d6854727147d696251f7e06fc30f8fbb030a3ec49a18fc50e46133c7dc82a306aa0d3c1a48fb71f663ed412396dd29f63f0c99f906b0d5e4f6a151d6251f7e06fc15181851f62087c9bd5343ac4a3efc0df861f1f7606147d88057043e5b841ab931511023c6699f958e938b58947df81bf030a3ec410f8015046e08e47a38fa91e323eda0dfc0f701f606fa151c61f1f760a8c4afc4dd1e8d0a8e4af81851f620d5415382a31f6e5b74b6d934292bf187c7dd895f138a563e2678fb8938b5b8c0c28fb100ae087c01a933f2bba21f415288a112e201f40048fab02e608f47d4495f8c3e13647dd461fac4a3efc0c28fb100ae087c07180e10a86187c7d48243047a091411b8fb71f563f0c7d6835500fa03ec98a930f24c21efc4af85d91f8227147e2958f0e1e1eeaac7c4b508d213947dc49c5ac4a)))) (q (q (ReplayFast.packedGroup 6 0x49c09480250042041c0738593113624ec37788b1088604547718fc311ea3ef453084131f66111c3bc8763101613f42368fbb0bf65b2a47acfab11c223be28686770cb9238602b87630ef63b4c7d945939dc6164c7e1854f0a963eec7de96cb12ce583a2c9c1071dc6234c7dd85431f7e164c2a48fbc8b271eec2c585932baa202c2fc86a291a717dcb6546ef849e0bec0928fab045602f47d8805700fa04a4093806d1dc603243498fc30dde150c2a08fbb1f7a17dc396945e8ddf093c0928fab045601f403680bd1f62015c17d80c9004a0084083853f01ce1a4c7e18fbf2a264e4cb6846938a8a153c1c5d69d1f750bee0108025020e03a40df80e70ab63efa127c1251f5608ac22180bd1f62049c0368115004200940838fc505f603a40df80e71f7e155c2ac85551f763f0c7de8713071617647e0824f132224e4a2d89c70d1f1d8c2238fb2849f06fc7df85591f8602e4458896303b61a3c0f986a5049e29647d6438baa865b9434942fb9f8a04947d5822b017a3ec402b807d00da0bec216889901924c549628963261e0e2c2ea86ef1f761c4c25d801326f91bbe2ea85f70d263f0a1c5c1251f5601f4036822b017a3ec402b842d113624ec44c89650dde3f0c1c587131f76517c26a8fbd099e3efc4a18fb8871701b4a2d876307151bbe05e8fb100ae04947d5807d00da08ac2169315261e2264962802928163eec38983c105634f84158442d824e04942a985510a9a3f0c7dd8fbd0be2517a17dcfc5017a3ec402b812500420094083870f05f620bc1c5842d0a7e154c2a38fc31f7e15fc351442d8ec61c3c7e28fab045601f4036889912ca1eb21c5c1251f56110c05e8fb1024e111c7d983c107150bee3878fc5024a3eac1158443017a3ec4094812700da006c771880b0dea1bbc2238fb3085a09cc20988d305ee0bec18787651f7a23849b882c305363ebc13d8e1691c300a40108025020e14fc2a3850d19f23efa469c11511c222c40ee4447884e0c321c5d5db11a6243c22340bd820e3b8c05e817d07a63edc1c582b508b2116c7da96531f590e2e092812900420094083838b01d206fc07387399f7e15542ac866287170aec161838b1f7604947d580bd07a63edc115807d00da1ce47df854308b23ed4aa882e11f5e3d1c0198e7a8e7304947d580bd07a63edc1c58fbb05761ce47e28021004a041c98e966c8e730164115807d00da008401281070aa2032445889632d6a3efc39c80e72a260444b1847399f7e154411581151dc23b942ac8fc303b61a4c34785d915011cc6171965c8717049405e812702523b8c1ec880b030e00a4398945f0996158c33140bd8252049c77182c1017a3eec1a8c7310e72202a05ecee30252049c16080c11f8a0ae40928fab00da12c405e80f31e8e23bc1a8822d1f86157c2ac8fbd1f7e0e2cb2e48ef81ea4eda45ac4fd081e59ba1a8cee3018203cc7a38fc50aa20b0c387807d10dd03ce00a82ed2c6102f615c915f004a008408380e701d23b8c0948127058203047e2855105720b0c38781251f5601f4036886f004a008408380e7045a08847e18fad2a2654c4b2e406d868a01b47e280bd01e61c94160432b820e1bc40b9817b1f8617542ee86a31f821b1cb6640f380da3f1405e8ee3074a03cc2d780c081e70efc05e80c3016e0d1408a82bb05860b8c7da834b1f6e0f4c7d480f326463d1a079c1a1289d01b603680f3017a02dc1a2879f06a60d347d98fb506a23ef41c58ad1287a0ad43c4832a87173eec16082b92d121c3c16182ed1f5e51147a34351869a3ed405e8345116a03cc1a98fb30efa0d347da83591f6e01b47dd80bd018e030c05b8345022a3b8c1df83a507a60f544058fa9025a3eac1a8870f056a23bc7a384ef07163efa477c1a1286a05cc7dc927d1312220ca508fae86a30aecaa882c305c23ebc7a3803303424d6a036c0f3017a3b8c0368fbd075e3f141ac83511f6d0ebe01488ef0e6e1ddc1d28ada86a30d1405e886d00da3ef407983531f661df405e8ee3074a0f542d7880a80db03cc05e84f511ea0e941a88fb707a601b478a8fc506a60d347d98fb525161e3c1d7877e9e2b3ea401487372d9616acb58812e86a30e9407980bd00523b8c1ac83511f8a3ecc39b877915b740fcb65406d80da257a1f4c4211f5501b6b4e80c311ea02f41e98fa9077e04540d0817324fa220c03194b307aa0e9427a83450052008401281070ad60fa47e2856526ee1cdc07382c32d965b0cb5985f10b561804036811287d303cc00d879f06a6145c7d98301266a0a7c1f448f5817a0d14436c72b058103ce05e834501e63f141a68fb510da22d617182b890db02f40798fc506a63ecc77383591f6e108401480250042006c56d83d30e5f16bc09744fb90da05ea079c0bd068a045407985650ace15847dd8fc31f7a13ec16083bf0e5e3ea42f086f110db49fc484472f817a0d1427d82c1024a0f4c7db938927b513ee07985651f7615847de846d0ace3f0c05e80c7022a00a400d8021004a3b8c38784b5125222b427d840f15b62984060812d1f5513ee079870f0ac23ef42b38fc30aca3eec05e8345022a041c1868fb306a23edc22b88f5077e2b147d440f3817a0d140108025020e039c079830d1f660d1c7da872507131edc1c482ba81e700941a28021017a00a400d8ee315b616bc3de80c18e5e) (q (ReplayFast.packedGroup 6 0x15047e28fbd0e6e0ebc1c442c580460b12127d2f511a205ec9e395da83471c8c7e241258582132c1df85d52bcd015e45988e3115e234413983cb05ee0dd415440238046015c7e283611f6a0dac7d882cb06da3edc1b38fb32742008c02b8fc5024a3eac1b68fb706ce3ecc20981a3022a02f612788ce80af008c05e8fb506be0d6c1ae8fb71f663ec41c588cf00ae1c3c1e095da80af0e2c4678023017a3ed41ae8fb106be3edc1ad8fb300ae3eec1e089c280af008c05e8fb506ba3ec402b81a3024a3eac03e806d071610b44498411837e5a721c5c1251f56008c05e8fb506be3edc1ad8fb30826068c08a824f915a077205ec023017a3ec4094c36926dd02f605e82cd26c6076c7a340bdadae02f47e1855302523d1c96681db89ba3eea094c1a300ae04947d5807d00da4c549878899258a041c0948fbb0e2657dc9788013000a0efc25d92e70baa06540c84129834604947d5807d00da39ec01a958e817b02f42a38551071502f602b96d70346008c0928fab00fa04a4093806d0052226496280bd1f6e076c7a380152d7d076e0d181251f5601f4036802301ca00a40ed8fbb0e2659620edc5f709961c3c9bc40bd81ca0d947d982732bee02f47dd41a38046039406881251f5604a4093806d0052008401280b5045a08841158fc31f5a3edc9398015140e0da47e28f471f6a3ec416680bd06623eea05ecee30345008e0928fab0252049c0148ee3004613447dd80bd045a3f0c0d1c5f70e4e132a05ec0250042041c01180e703463eb4a8981db1f8a573c7da87c10a8e1044074824f1f6e02f47d881251f5601f420a88f2834713447dd81db1f8a068c2a3969c834704947d58221082a076c7e28411004a0084083802301ce03a405e8fb100ae01f4036811501922264458896526e21eb47d98763034510562688fbb082a3ef40928fab00fa049c036870f28be17bc2f884cf09aa13747e08fc31f723efcaf08f4689a3076c7e28411004a0084083802301ce03a405e8fb1024a3eac03687130aa213447d6822128b913460748447802a0cc47a3441583b63f142a680250042041c01180e701d2093c7db80bd1f62015c0928fab00fa049c0368115082a3eec22381870be2115c7e1840f045a4b6c5304447882a3eec0ed8fc50a9a13d420880250042041c01180e701d2093c7db80bd1f6204947d5812900da045401484cb0e1e111cadb8fc2882b076c7e280bd1f621c4c26841db8822009401081070046039c1278fb7017a3ec40928129024e00a477185fb0dde3ef439081db0b26202c3bc84551f660efc0c392bf119e24d420a41db820e093c0ed8fb68e433b8c08381270252093c7db85fb0dde3ef4387872d09a23eea377c77703b6202a2fdc411004a0084083802301ce03a41278fb7017a3ec40948127024a01b40148ee322c21ee4387872d0f7e3eec2688fbd11de1434287858b11d63efc1df85430aee4ef415744d18822009401081070046039c07480bd1f6204947d5806d0a9251741108fad002a58047a3444780ae01f411692f101920efc4588457081e298220ac7630dea13f4b65846d1f75104605e8fb108223eec26e8738882300940838023017a3ec42088fc526c63ed44fa87388823049c09480231dc602f47d887210f761f3c1658fb483b70f5c22a4023817a3ec402b81251f5601f403681151dc23b9429f844700463ecc2fd84d11f7622d47e285670ac23f0c7de822d08da032498a889b11624c3c49d8a6103b61bbc48484f70822105438887150f7922d67d9930d0e7113462fd80bd1f62111c0118fb30a7e015c0928fab00fa01b42b1855d0aca3f0c7de8fc5045a226c49d89c909a21ce61678f468bf702f47d8844700463ecc29f8057024a3eac03e806d0e723eec2b1855d0aca3f0c7de8fc5045a1d9444d893b0bf51ce605e8fb1088e008c7d982730a7e015c0928fab00fa01b408a8ee11dca1ce47e285670ac23f0c7de822d08da032498a889b261622c4987893b0e221c5453081db121213dc20884150f7b177c9c2473984e614fc0928fab00da57dc38988d726e224c411686ef1f8611b4347c55f1f79111e0928129037e1ce2011c53f017a3ec40928fab00da008c11682211f863eb42b38563002a3f147dd8f470e264bfa011c53f01a602f47d88057024a3eac03e812700da032444c9315113622c49628965261e24ec2238fc50d1e15742af8fbb0e261bbc00995f705864d8c7da80230ec64b443d34023861a0c1c19383bb00460e4a377c53f09691a3e0928fab00fa01b429f80bd1f62015c06488b1113624ec2238fc5262a4c3c08a8fbd0dde0c342078a610d1d1bbe7de853f00fa01b402b889b12761d8c2fd468f9f86158c7dd871314c517ee29f84fd08da11acac78fba888f14fc08a85650ace15847dd8fc31f7a298423688b4849f02f47d88057024a3eac03e812700da0454221822b049e0bec37788b1088e14fc2b285670ac2226c7dd8fc31f7a24ec530846d08261a3c27e4447849e04a40938ee30e420094010810701ce1bbc458824f05f604947d5822b088602f47d88129024e045401485930bf63ef447084472d7a3eca2fdc029049e17ec4698fbb05f604947d5807d00da08ac05e8fb100ae049c09480250042041c0738593113624ec23693e90f7917ee12782fb024a3eac03e806d045602f47d880570052) (ReplayFast.packedGroup 6 0x2b420f1cfb7030a3eec08a80231f520b1437888ab12624bd40ec8fb10462178402b8fab02560154036931f2cd600347d984bb06c61c3c16094a915f107662f881d91f6a06147dd81e31f8a1c4c17d80231f5208c42f0806d022a137c517931e85f706147dd80231f5204541ad835f1f663edc1e583af0de1078e0ec8fb500463ea411881851f76178402b8fab00da0454083836105f6093c495931f0b2606541df83cb1f5a3edc086844d03c6098a127c0571f5601fc0408fb3049e3ef22c9c1d91f6a0d8417d80231f5208c40c28fbb0bc201b408a86ee83b3008c7d48231030a3eec2f0806d022a5b5c0ec8f47002a3eb42fd8fc50b261bbe0ce892a8b2701fc0408fb31f7a164c3bd94d28bf75b5c0118fa9046206147dd85e100da1c4c9b180bc8b27015c7d584212cc50766b6b81d8849f1dec0f7830c83b3008c7d4806d01e708c458540bda8962d1c25d405780ae02f47e280f31f62008c7d4822900da0094083836105f607644fa8b0b1e8d076605e8fc500463ea4114807d030a3eec02a806d0a7e15842b3889b1f7a3f0c498846d0bc212ca02bc0231f5203cc7d883c51f6a015c0798fb1030a3eec0118fa90042009408381d91f6e093c29f8543127a039ca898f47134a3eb2127cfb503b23edcb6b80bd1f8a008c7d4822900fa06147dd806d022a00840128107263e17542f085dd1f863f042b392732cf627fc278811283b3015cb6b80bd1f8a03cc7d880231f5208a403e81851f76015403685931126093c0ec89351f66103c18687630ef651822c9c1851f76008c7d48021004a041c29f854301ce3efc08595131e8e58e47d64057817a3f140798fb100463ea4114806d022a0db41b38fb71f66104c02b81dc817b03cc7d880231f5208a40c28fbb00da1c4c2a886ef017a3ed4b6b92cd0bf63d1c1e585931f6d02f637781851f7603cc7d880231f5208a408a835b06be3ecc7db8413079602f44e146ef830a3eec0798fb10e26008c7d486ef078a137a377c0231f5203cc7d883c50bf706147dd855100463ea4114806d00fa015444d893111324b140798fb10e260ac226fc1851f76008c7d481150042009408380e9037e039c7df85590aaa3f0c5628fbc81e703cc26f96d72c9a3ed226fc5fb00463ea426f836306d20d747d98fb71f6a0f0c12744df8046075c07984df058117ee0c28fbb0042009408385510a9e150c7e28fc31f7e0dac98e93932c6103ce0eb80230bf60da407982b909bf0e9439740f389be3ed42fd83690dde008c7d4822900fa06147dd805500da1c947e280f30aa20b7c7a389711f5e21f40d0948889bf137c17189ac89bf01f40118fa9045201b42fd83690dde01540c28fbb0e4e3efc2a180c924fa045408383bf2d4a137c97786f10bba3eb40ca8fc31f820434396c6c704d51c9e2fd83690e430b8c9a346ef8e1e06147dd80231f5204540108025020e03a40df96d701ce3efc7da85590aaa0b8c4d68fc31f7a0efc56245fb8046075c94a85fb2dae1bba2fdc02303ae4a542fd86ef9f6a0b8c4d683a507bd17ee0118fa90e1e3edc3928fc5058a01540c28fbb0aa208a4036807d113225941278fb303b2103c77387630f5907660c28fbb00463ea403e8229022a01b498f85dd1f8217847e192ef032a015444988ad08ba07647d681f32761093e0c28fbb00463ea403e8229022a01b498f85dd1f8217847e192ef032a015444988ad27f207cc22e93b11f59061612781850e563ec22f8c023078a3ea22c9c35f06ca3ed47d996d7059a4dc20c2c0231f520f140c24415859e3ec2132c0231f520084012810704c9093e127969c84cb4fc40888fb726ea0f2c7d8424f8052093c26580231f520084012856b037e09947e185e909ba3d1ca8b8415018a088c11782291f5a3edc7d58a071f6a133c7dc933f110e253c2ab85770cae41aa2abc7bf0f824f7c7e244d1806a4c84216c6571f791056014824f099609947e185e9004613747a39517037e17547d4811502ea49f44418f1884cb06fc0118fa9046215144af8029049e132c2ea80231f5201b408a841502ea0994495441580465b7a1c5c4211f65093e0c283bf00463ea407282c1078a3ec20c2c0231f5201b408a81850a7e158c2ae85571f863ef47df8231010206fc98f85db047b13647e04185804608f493e888309ba3d1c0c28fb1049e3ed41c582f7adae3c62127c025020e3b8c127835d26ea26bca3982f71f7d061626e8f47047a49f444188a9258a01b420881851f6a02e4127418580461364267951703090e261c4806888230b341f58389800a0aa211ec0231f5210447db823d016a031411882230452093c7e18fad1f563ed400a812b025a3d1c1c48fb1059a10b420a969c885b008c7d481150baa17a4a8b8176882b093c7da806d0052041c77184cb0e1e1cb41578fc511ae1f044a79372871302d41b48388847b008c7d4811502e608f4b67441180463ea408a822f02e608f47a3838b89b2545a11ec01509b608f47d6424f80463ea402a806d022a00a41c5835d06be0d6c7d88fb71f6608bc03f824f08224c521d7c8a72bb50e2e0118fa900da04540108025020e039c4fa80e9021a3d1c7d6819b044605cc9778265a4fa0004132438980463ea408a80291dc608c411182291f863eb47d580150caa04ac7a383510576132c16185d50bd2545c964935085ef))) (q (ReplayFast.packedGroup 6 0x1c8c7dd87251f6213bc7a3870f09d613847e08fb9006a11a408381b7059e5a440358fa910fa0174493805700da12d20b6c55b0f9a18120b5c00f020e17542ec818d03823f02060c35d05720f4c7d481a101823eec15d870f020e1c947e29473286a06fc9a38fbe81830d7423740b991b60da40608fb30eca02e47dd872b2bde3ebca798ad11f6903062a6816b1f6a0b8c060955482d70da404083712dae0304aa5924907a6251c7d4897104523eac21094ef025b0c34095c78f06850306493870f0e56298c7dd40b986d224cc46d854d0eca02e4a798faf2a961c3c3d640b98a9a11b44938fb501721c3c25a40b985c64ada02bc1110365008e7a380b9018a031c02b806d020e008c1b0939280db02247de85492d25015e02f967880473eb47da96631f5a3d1c0368fb10a7e041c01180e70182015c32b8fbd0a923eec39b85912799015e083853f0d461754011819b0172003ca828fab00ae103c4d3845724fa0f341ea888305ae5812060c1070afd01b605c80c5018e2c2a02bc0c50a7e1a8c2ea9337134d008e1b5836d1f6258e47db400f830a3eec02b8fab001e153c2a4842d1f85003e02b8fab00463ea403681150042009408381d91f8604b4007812b1f8a093c2b380e701823efca8993a502163eb47da8f470336591a060c00f03b23f0c0958fc5049e078c09680231f5201b408a80c11f5a088c37740c182da003c0958fc5049e07647e181e3025a03047d881851f76008c7d4805500da0084012801525ee3d1c7da93d302f624bc49892c5110e10440b5935082f706147dd81d91f8604b402b8fab121210b20b6c12b1f8a03047d881d91f860084012816d1f5a005497b8f47059a3ed20b6c00f02563f1412781d91f86078c09681851f76008c7d4806d022a088c8ad892b2dea3d1a095c1d91f86003c0f1812d00ae3eac0c28fbb00463ea4036811500360084012810702563ed49d28fbf02da0b0c0bd8fad0446456c7a389f50212157c96e8fbd032a0204495417b82da0b0c00781d91f8600840958fb5025a03047d8806d030a3eec3898025002a54c40868f470abe46341c98a1d05923ef43df892f1f5e259419395a70f4d05b600781d91f8606147dd80c11f621c4c0f1812d00463ea403680bd0446111c7d6412b830a3eec0608fb10e2607647e1800f03c604b40118fa900da00840129363017a088c7d6801528823d1c49f8fbe801f04b40608fb103b23f0c02b8fab00463ea403681150cae3ef4040812b001e3f141b68fb7045e4db2007c12b00ae3eac0ec8fc30cae3ef409680c11f6206147dd80231f5201b4389800f2a923edc3b283651f6504ae072812d03b23f0c0118fa9022a02d40df96d71f7e3ed4132836106b605ec7e28fb3114624d4095412d81823ec40ec8fc3030a3eec09681bf2dae078c7df8fb501ca09941b0835b1f8a3ecc38995db2c5204aa096c1851f76008c7d485dd1f8217540608fb103b23f0c036812d04463eb400a84df1e8e3f141678330825b008c7d480c11f620f140c28fbb00463ea42ee8fc10baa07647e1806d022a04b40b68fc5049e137cb6692ee82ef0e24b57416d81823ec40c28fbb00463ea402a806d0e26113498a930f11a20ac2096c1d91f86015c7d583af025a3ed406880c11f62008c7d4805500da045400d931525de23440ca816d1f8a0d9c7d992bf05860b3496e8f4682db06147dd806d0e264d8c157412d81823ec40c28fbb00463ea402a806d06c20d6c7e28fb30e2601fc96095da818303041b18fb300fe01b41ae8fb52dae008c7d4805506d23edc117889b12760dac7e281d91f8604ae02b8fab030a3eec32b89c71f7903260ca872d2a2d03060ec8fc300ae3eac096812b00463ea40368115020e3b8c0f180c902da3f14060824f05820efc2f8931e82db032416281d91f86078c0c28fbb00463ea408a82e51e8e05b438784b9125a24c493e888706560ae41df81a102ed0cae0118fa905860bee0d0935082db0b947a381850b263eea064c2c503b23f0c02b8fab030a3eec0118fa900da0bec0b680c91f8a0b947a386571f7a2afcb5a870f057503260118fa905f605b40b781d91f86078c0c28fbb00aa01b408a824f0ace032493e832a85f70bec7a382e580ae3eac0968029003600840128ee305ca0ae415d871f21e90bee0c28fbb00463ea416281d91f86078c02b8fab00da0454083844d05f617c61178fb703de114a2c9c7310575137e2b389fe889b07647e180571f560ebe040842c85f70154977889b11220efc498800705821c3c4cf42c583b23f0c0f180571f5604b40c28fbb00463ea402a806d022a00a40108025020e3efca2085591f5a039c111810b1e8e066c32b8fbd010211b44498891126a00d401984f71f723ebc2878b2483c70084012810701d206fc07385591f7d07660ec8fb103c60da416283bf05720becb6b93b685f7015c7d581e3058a0efc0ec8fb106d20b04771812d025603049928fb300fe3f1438782b900463ea411881851f76178402a806d022a0084495889b2d6a24c47df89bf1f7a067497c8fac858b07647d881e306d2008c7d48231030a3eec2f080571f5604b4095806d022a3b8c37888ab12620b1498f807f010200347d98fbd097610843878ee705821df41ea880a858b5b5c26f82fb1f69078e0ec8fb11f6e0b140f196d71f6a0d7426f82fb8e1e) (q (ReplayFast.packedGroup 6 0x37c3ee81bf1f620b8c9cd41bf9f76037c2708fb908d2015c7e2838f0aa24cec66782731f5e27f47d940df81be3eec14180151e8e041c7df81bf0a860afc7de9309261e25242168fb3010e4dd47d882ad0f7e1f3c2bb8fc52a360d5c226898905923eba216c2bf1f7a3eec7df842d1f620b8c9ac442d850600547a39309125e4b1416792ec857f3eec7df8543002a3d1c0df80df0506041c04493751f620afc156842d1f650ab614180151e8e041c1ad937f07220e4c02e832705863ea47d783c5055910b61a792fe85f30d6cb6942bf81be041c04493751f623efc7dd80151e8e1f3c2378fc482d70d6c4f440df9f760a0c07280df02d6216c2168895268e0e4c7e28fbf0f7e0afcaec8fb0857f0c3c29f80151e8e0d5c22682c91f5e0c9c7d982bf04e60be2237c357059e113600a8f47037e0cc2216c28301be46321c7c0150e7105ae1418fbb01be05ac8c680151e8e0e3c19a967e871f0a0c06f80e51dc610b217cc2f91f861d94347416b85063eec06f88950a7e3eec00a8f47050605ac7df81bf10d2510c06f80e51dc63f14afb8fb1071e3ef42af8fc3057e3eccaf5842d90ba1f6c1c9438f8a7e3eec14180151e8e05ac7df81bf288621a47e295f71f623b8c27a8569138a1f6c3ea885c82d70a0c06f80e500ae1f742aa8fc5071e3ef418787211f6205ac7d789fd1f661d944ca416b88da333a06fc0e501be036400a8f47020e0b0c17482e31f5e3ec4019842d1f8a57e446b92df126221f4b2a8fad10ce3efc9c985551f863ef44df954302d63ea2216c0151e8e00cc007810700ae159c7df8fc3037e2b24b2483bf05590a0e00a8f47001e041c7708ee5085a3ec423782c305d23ebc019844d1f761c4c38a87111f8a015c3e793571f7e0c3c2a188dd0506219c7e1887d10fe249c96f891f1192288c1d585910ac23ef423689090bbe59243fb83bf130e4afc29045918e263f141b08b0e88af1e3c42e444dad3a10b47d8844d0aca3f141ab845689f315ac835932108d6219c3d0887d123e13e2226c061002a3d1c23782e91f5e00cc2168fb104de0b0c007810726fe3ecc03f834f10ce21f496f82a915420efc7d481930bee11347e1452195d613f2237c42d1f6222547e2871308de3eea265d6b71f5911c6355940710cd11be2168fb1112a3f141ab810700c2135426c84cf1f7e3ee422b937f08de3ecc7e1807f089911be083806126fe3ecc00a8f47006a3efc0df8fc1085a3ec4387846f0112517c07385f706be545c931934088df3efc2a381bf002a3d1c0838fbd20d6577423587650d4a1adc27c8fad126e09ac4408195267d115e2b1855d1f863ef4040844d899e3ee426c8fc1002a3d1c9aa95e085070b24137803310ce0a0c223c8cb110910b6387964c855b0ab4019933c86235a8c7d441db86220df20e1c34d262900560ed842d1f6a11c40e18fa909de3efc00a8fad037e23941c4c5430446067c2ee8389001a401a1c4c19f071110b62748fb909de3efc00a8fad09ba3eec43587a51f861c6c7de41c39ace070c9918fb509d2111c2168fc30bee1c6a223c0151f5a3ba47de442d89ba13a47dc801510d63eb20e1c0151f5a003c0838193031a41740e18fc109ba13bc7dd8fbf085a4c8c7da82ed09d25b247dc8fb108d2111c7e186dd0bb22bbc65f84b3058e249caf18faf068a593a223c4ef1f7e005426e8fbb1f5a1e947de93231f6a13a438d442d802a3eb400786af0d6e596c7e1438984460d8e2ee8536849f150c9e141779f763ec41a48059037e14fc0078107131e3f142b085671f7a3f0c040846d049e22644b89315258a21f498784b32c9217641df81771f81093e0078107044e08c47d68fa9002a05ac7a38909125e24c4962888726a20e240ca824e85ef08c411996ba82db0b8c2374125ac9a13642b180531f6a05b426585d50bee3ea4a8b82f710fa2204450842d05860d8c1608125077e3eac0bc822f1f6e155c268958e86c706fc1b4836306d63edc7d98fc5045e01fc913442d857a0aec1df836902f208bc7db416d837e119c239847b1f723ef42a0816d058655547cf8fb31f8a1f04af2416d88e63ee401a847b1f7a158c0df806926421f047e2836b02d90ebe16a8faf0e4a5542195cb1f1f850b960688ad0858b3ebc06980d11f6a0b143db968327310b167da8faf01d2034c3df85770a1e143430f93988563003c08385d50bba3ea41e9819284cb0b341a496d7001e041c44088d126a210440ca9517049f0efc0c541e3859a0d24b6b80530e1e24444b88547034507667dc8035059a155c9908fbd0367221c30482cd06925b5ca2f84cf0baa3ee43468fc30bee3ea40c28fb70aae2b0411484d11f5506167d4822f0a4105b6443894f10fa247c2a084cf1f72546c01a932108d6466427c87bf159e3f12036c033069a5b5c19880691f6221f402f88db020e0d34a7983311f6627c47d8405780ae3ed4b6b87cd0ab6041c27784d509d613847a38fbb1f823ee416b81b726a211a40c2887d11b6249c96f81b3021e07647d8806d1f66021ca7c87df02da3ea40628a6880db043c2ad800f020e4afc55083bf1f52064c3ef85d500da12ca0ecc10700be1c944f8954b0f6e3ecc7d7876329e506ce02b9630830b5b5c1b6836706d63edc7d98fb107820b2c95f92df10fa13bc7a3817b836e4d420b6c05b00ba1ea47a3405782da) (ReplayFast.packedGroup 6 0x37c094811304c24d4443e86a308c1037e0648fb5069200547a382cd01723eec0078107032606349e2806d01d25802064c0b91f76003c0838193031a4f140ca83bf00da03a400a8f4701923edc1e98fb1059e4d4443e92df2d2a01b406980d10e262c3c7e240c9a84a01b205cc4d9001e041c0c6806d002a02e4a8981d48173003c083818d00da005405c80df1f6902e60648fc5002a3d1c7e0856b001e041c0c6819500da03a406983710226098416b9351110e253c05c84cf1f721c8ca2f8b7281933f040b680c91f6905b600a800f020e063403680df821a0752064c0151e8e15ac0078107031a065403680d306e2044c130957701731aac3518fc280db00547a3800f020e037c05c8fbb02ee3efc0e0806d0ac615947e18fc5044e08c47d68fa9019207640b68fc10d5655da064c1c101723eec03685631f8608c47d480151e8e003c0838195036e06342f78fc080db070400a8f47020e05bc7d4823104463f0c7d680c901723eec00a8f4700da3ec40e0816f1f5208bc7db810700c254247d981e310fa4b7c550416f83b205dc7df816f01723eec03080df00da3ec41a480151e8e0b340078107032606341df819503c621f496f92bf05520abc7d980050e1e021ca2f93c901ce3ef47dc836709f23f120f1c0151e8e037c0368fb1059a5b5c9a8417b82f63f020ecc0b91f7613140f18fb7038205dc7df80b91f7600547a380df00da3ec416696d7045a3ea41188fc30bd23f04a8b9351099e0762116c5d502ee3efc05c8fbb002a3d1c2f785f71f823f0c0db896083c7070405c8fbb045e08cc18841c182ee3efc0b780b91f76018406f806d1f620d2400a8f47059a5b5c08381c11f66078c7dc8035037e39ec43e808100164b7c7de82a90aba54241e08fb683c702e42678fba838305bc06f806d1f620d2400a8f472dae014c03f9315002a3d1c06f806d1f620b340bb8fbf110206fc7dc80b91f76133413241bf806a219a0c2c2231f5905de05c969282df02e47dd969d037e3f0c06f806d1f620d24b6b80151e8e0b340b78177030a3edc05c8fbb00c2151c2a08fc51f7a022493941bf81be01b47d883492dae00547a382cd02de05dc0c28fb701723eec03081070a8a154c2a58fbf1f8a3ef41b692fa82ef02e47dd81771f861514269417781723eec26685e91f72134c00a8f47006a031405c8fbb01be01b47d882cd0a82219c7de887d03c6517a0b7c0b91f76003c083817702de06320bbc0b91f76003c08393c5032605be2fb86931f8505b60e0818c82531c4c02b40b981723efc06f806d1f620d2400a8f47059a5b5c198805780ae3f1205cc4b101be01b47d88349002a3d1c16696d7020e24fc0bb85431f8a580438780b91f66021c1b380e700ba3ea4094816d010227347de875d2d0505b60298971262a39ec9e9887d11a200149a8816f055104a6117816d1f6d02e60368fb1002a3d1c06f82cd0692150cb6b96010e1e24fc7e284b102ee003c05c8fb706da04a40b68fa9281202140448fab1f7a08b4110846d1f863eb4b32916104ca1d8c49b84fc82db3b8c11482311f563f0c9ef87cb0f92193442e412980da3ec4139807f0a8600547a380df06920b34b6b8053001e041c4b8931527a621f446885d526a20aa40ca816f025102e60368fb104e601fc2a180151e8e037c1a482cd2dae014c0078107017225c498a93d310fa23442ea9351055206541e58129831a3ea205cc543002a3d1c06f806d1f620d2416696d7001e041c1178fa901720aa446b92df10fa0fac9a88007032a06342ea9414817301b41e08fb080db01b409480de80db017c06f80151e8e041c0b68fbf25f63ef405c8fbb05ae01b205cc16d2d3901b60b68fbf00be037c00a8f47020e02e47e1855913e2039c7d980571f8a1d940368faf05be552c4738a4481731524040816d1f7e037cb6b80151e8e015c7e2834d017221bc73d870f0066552c7d740b9802a3d1c007810705ee08cc1188fb71f5202e40c5887d265d05b606f8371002a3d1c0b68fbb037e1c3c3928fc52cba0d343e0823d05ae5b5c00a8f4710ce00b400380350066267c7dc8faf125e1c2c47b829b061e0df211ec7c10a8600547a396d710fa221c493894f062506fe15d816d1f76037c1b8954b1f5e00547a382d30066219c44288f72cce3f14b6b94690f7e076c0df8fb283b70d1c0ed41bf80be037c1b880151e8e041c4f896072a763eb20b6c0df2dae00547a3872b2bde04947d78fc300660b4c2a2816d1f8a1f04238823c82db037c00a8f472bde3ebc169872b26661d7415d40df9f6a037c0df8fb106ba05b20dfc0151e8e0b3c0df8fbf1f6a037c0308283002a3d1c08382ad1f5e0b247d992ed119e4b7c98b887d085a0afc7de808901ce0d841af8fc51f6e151c57042bf855a3ebc1648fb31f6a0a0c97688cf262e4b7c43e842d057e06fc7df80df00c200547a3810709ea15045708fb706be039c521871d0e461e1c7e28765148910b613982bf1f6a037c072855d0aca3ef47e2933922fd0b2615f81bf1f7e3ed406f8061002a3d1c083937f05f226242ae87bf1f723ef401a9320855b06fc7df8fb501be018414180151e8e041c15642bf837e3efc7da80df00c20a0c00a8f47020e0b0c17482e31f5e3ec4156c2ad10fa4b7cb5c95f91f663f142b2937e855b00547a3803310cd06fe7da84d501bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c7da80d1020e4c947d980091f5e0b7c95c400984e24caa001c00b00263ec400080071f5201b407480151e8e014c973800300664bbc7d783bf019100060038fa900da03a406880151e8e041c03f807d017600040048fb31f560194210887d11424da40b94013800e3ea41c780131f5e09bc034887d25be0f14154406980263ebc00a8f4700660e3c0344013802a3d1c0038fa9034202e47da838f0016001c7d4806d01a200547a38107017a004c114823104463eac7e18fad2a26037c43e92df01fe3eec49f8fc511d60efc22992bf071503fe03680071f52088c7d6951304623f0c1148fab071e002c06680cb002a3d1c00780ff1f7213443e081a30aad03fe02784730055037e03680e9002a1db2009c38f002601b205ec0071f5201b407480151e8e01fc03e80bb1f663eacb2288d48173001c7d4806d01d200547a3810d1f5a088c5854067800e3ea4036810d1f5a088c009c0e9002a3d1c02992bc8017001c7d4806d01d200547a380531f6e08bc0338fb5021a3eb40cd800b1f620f2c9a280131f5d002e0038fa9002a3d1c03680671f6a04347d6819b00163edc07496891f5e00cc05c92e900ca0024b6c40b9802a3d1cb448faf006601b40038fa9021a3eb40cd81111f7e08bc07480530586519c7d9966b11024cd2033c00b017a01b407480151e8e014c0038fa91f6e08bc033931511a225c443e80b91f620f2c20840b9801600547a380b900663ebc064c06d01a20b7c15c40b9800e3ea47db822f002a3d1c029806d01d24c14033c00b1f6e001c7d4806d019a00547a3800f010200040048fbd00ce3ebc9e78fb9017a02e443e88a1034227e205ec06d01a200547a382c3059a0ae47d840b980da03a400a8f47001e041c0df80652a26132a033cfb7002a3d1c0038fa9034200547a38009000e3ea4117806d01d20f0c064400b9f6e002c7d8806701723ee400780811f7a01b406693cf1f5e01f47d5800900020efc0038fa9045e03a400a8f47017a3ed4064951701be21f445084cd1f761bc432b8fc281bf00547a382d300d301b40748068819305cc9679488817b001c7d4806d002a3d1c08682e51f5a0ad40cd81cb05aa277a05cc067001200041df80071f5208bc03680e9002a3d1c05c8fb5021a3eb40cd9553268102e60338009000e3ea4117806d0172544cb5f40b9877e001c7d480151e8e02e445081a102e502e600a8f4710fa0b5c0df406780ce01b47df951302225b42033c0071f5208bc00a8f47077e019c9808fb480cf01b400a8f47000e3ea41df810d05ca3eb415a937a8027004c4b892ef10fa000c9a0401380da001c7d480e9002a3d1c03f80091f6605cc4c4927d1f72220c99f400b800e0a841ed400780da00547a38007021a3eb40d88129017a4b7c0368007017203a406980d1002a3d1c7718067077e20cc0648fb100260b0c1c192bf01be3ecc1d1800b06ae3f1407f880b187217cc7dd400b81923ec405e92df00ce0efc00982c3257e3ecc036800701be02e44198129021a3eb407480151e8e014c154800b12e25aa411083e8802703247d880151e8e0b3c009412980da001c0888fbf0172150c2a296a31f75004e0648fb10172019c0c183bf017a4b7c0368007021a3eb40888fbf01d200547a380530026277c95f88811f66037c0948fb7044a53d41aa92270e1e25c47e295e90a821dec7de41298172060c0368007021a3eb421094b3042a07ac0d3825281bf03247d880bd25be019c1df92bf1f6601b4003952d1f5e59a42288fb68193019c0368007021a5b1a033c06701be3ec2033c107001e062c0368007021a02e400a80c9017a249c0368007021a3eb40888fbf0172175407480151e8e003c2a18a1d121212e47e28fbd0e1e53ec7d9834f00ce089c19540df820e003c0c5806d000e034400a8f472d123ebc01982b900da00547a3800705ca1c3c0888fbf021a02e42ea82c3159203260ea85ef1f7502f60368007021a3eb407480151e8e003c083887d017a3ec406489ad2d6e037a064c06d000e04347d680bd2d8a3ec205ec87d002a3d1c167801380da001c0868fad01d200547a381b126a1001e05c80071f7617dc7e185ef1f8200547a38fb501923ec4166806d01d209944a480131f7e151435585750af2133ca8d87c11f723ef47e281bf0e4606ca009cfb500da043cb2b40079f6a03247d88349002a3d1c16680b90baa001c43e892725be02f409482ab002612da05ec0b90baa001c43e892712123ef47da80c91f620d2400a8f4700da03a416683311f8a221c4a788db019a003c7df854327ce4eac2598fb90e1e119c9e782c4800f00547a38fb501923ec4166806d01d2003c0838007265e062a003c0151e8e3ed40648fb1059a02e42ea806d01d20efc0038fc30bda05ea003c349002a3d1c166806d0a9e02f41138fad2a26219c2088007282a235a05ec06d01d200547a38053017a04a47df93d30002219a064cfb5020e003c06494010315032605c806d01a2060c064886d1f75032605c8183032a01b407480d1002a3d1c064887d0572037e16193508193249c05c81830baa03247e1806d01a2037c38782c081bf153c49384b8819302e42ea806d01a200540078b1f2a260b042a196aa8173003c083819301923ed405c94011f6102e60648fb501723eec0078107032606340ca806d01d2034c00a8f47059a) (ReplayFast.packedGroup 6 0x3b2c3d08ec880cb03ac017806510fa2284493807b00a608c42a796410bc24b9c0088179054e12ea2acc2dd28c5155ea1f815112d9078635081e08aab1104046867124a60c92219c507086616bc0b0804d008a28b22a5ce510c362eaa29dc7850efe0d9c3dd45258d02172a290c10d04d510c6301811d1da10ece1cc8431076513e61ef84dfa56e0f82269c3690581134611f8454899b22dc1db44718dd22562230c39d1959113622684611a461d7c305861908e21344266875316c113463a98d24899b31ac23884cd0ea64aaa266c4cd085a1cf4a1544cd8ea60fbc682447198d6133423887490c3213441f78d0889a350ac5b244cd8c16349a238c6670f7e0e34635847119f5132e3c6925a88e310dc23844b7829a0752238c3a90dfa09f423882991e5911c613e88111342270493b897911f616e441f96a688df16cc92c444d889a11863528d2c889b0dec676442d92da50340a8829a882b18446ad40c98c160322208d3b927b90fae283843287d3582cad981872a450f2e21c842f17c10ebe408895280131534004438f9f32144c7cb438ba33e4312170c0d1150d06ae17082ba827f06ac3ec92cb027d0e0e43385432c350df69c58908859b014c166834925cd0d6617a8b0c86a31bf43b0434b93821fb437f43318246415a195d1bb00550c4ea3c829101990c460228c7c85f745ac28a8ff28203040417bc04501550b6e14882da85cb0de41ba8ce485b7216c7bb94c307750b4e2d785ad24bd0b2643194d0858b206c819880a857f18cc9cf42b593ae1492158c445249621ec23242af8d320782156c78d2a7d0aae182830b06ce2f52143c61702bd0a0e00d829a84e715bc3e1426f8f26218c73e400382ae000a132c795050e295a129c17f07463c7211ec4a92a1508ce1ce8151077508b61ce83b729520a3c0c3802a844f1fa43f2866f2abd089646c957a83c7060c31781db056a50340f185a90992180a0f1c1e303d7012c02181d083c700ac0a1936a83b70e7456e4003851e000a0e1c66f038507661bc930712321f120e5c39d2651070e09a955e8337592c0cd861b0c3a392a0e0cbaf173506fe044855f2a5d06ce16e95288337592c0cd8e7e83471604935419bac9618647274185830a2ec45cf860b175106160c28ba3172d061630b8a7482f72e345c78617172105de400880907bd05be7758eef1e6105b637487c32b421bfa095d4971ec504a62cf9536824b18a4a4f41118cee03fa083c441011a19c44e540ff90362172060c3a30181037e24d94cc819b1e6438640c98b32122433685ba818b3a6c0e540c1a90a2ffc7fe8b5e817b091c35140bb8f1e0c043c240b98a0e500a036c28f02ba0eea034d5950cde19ac72d406790aa214c299853b00af0414054402d8f363d12011c8070ffe0f7200ac7a10dda1da2009d047034a06dc7ac400f81f2070a005c527298a0074507400988d65432003c7b30f7615843c2400180120efc0058fb1000e3ea4000806d001e5a247d796031f660b8ca33400f802a004c000800f00d9002600a8013000201b4004800f9f6a044c1a680568013002c7d88001000e3ea403680cd019600547a3800f1dc60b940348fb700123eccb0183531f5e3f14b4482db0e6a0f34033400980d23edc0058fb10012001c7d480151e8e004c7d6819b00da03a400780231f564d6c01680331f5e0b6c1938af280d301b40888fbf00163ec400480071f5200547a380131f5a066c00080c7018603a41ac92d91f8a019443e93d72c45008ea9a94ef0cf2026a005c00100da03440838355069e3edc7d9800b1f561084229400b800e3ea40368009002a3d1c0098fad033603a49a14009802a3d1c20a8001002a3d1c0048fb706960d647da83af1f89002600a8f470012002cb3f4013800201b400a8f47021a3ed41a4834b1f623edc009800905a6002c7d74013800201b40868fb506963edc1a38fb3069a3f141a48fb1018e030c0038fa9002a3d1c0098fbb004621f4b5685d5056217847e084df1f85008e03680151e8e001c7d480e905f5004e000834b1f6e0d1c7d9834d1f8a0d247d880c70186001c7d4806d01d2034c06580151e8e003c77187370b1e0f341ea8cf503421754b0296ad10f900060038fa900da03a400a8f470002031400980232a25004e000801500d201b408980132d2501a600080c5000e3ea403680e9002a3d1c0888fbf004759e40098fbb002a3d1c2a285471f863f1439b81248027001c7d4806d002a150c2a8854f1f7e544c7e280231f85002e03680d105860aec41880cd019600547a3800f1dc60f34a7f82d71f7203047da400180da033406580151e8e003c771800b00263ec400082c300120f341ea82d705aa3ed47d78067a9fe03047dc4009858601b406882b88003001c7d480151e8e06840004003873e0eea000c0071f52000c0c2800301be221447b887d124e236c0038fa904623f0c1148fab0016004c7d8800100ce3ed4036951300120f341ea80691f7602e47d780bb1f661084a77812b1dcd02ee03680e929e6076c3b187bf0f8253dc7e240b980da544c0038fa901a2033406580151e8e003c77194ff1f72093c2348a8d0e1e12cc7e082bb0baa597426f8fc480d301b4a8980071f5208c47e182291f5600547a38ee3024a19541a8400980da000c06f887d11b6001c7d482291f56002c0098fb10002)) (q (ReplayFast.packedGroup 6 0x38403a84f1024e09a40e74339901603a62d780e884430afc2d48fe8827f438486e90b112c24392093c2dd0572035c95c80430e7e0a74a339689006e1c9438f8749012a1d1427884dd09de13a402d81cf1322097ca1f8809090a0afc0938657027e06ce85d90a5217a2584860413f88b242bc83a90412136429c92385b9299d049e85f8459216100de16e80430e7e0a741d4829b0e3e1d2404a872909e21374277819509d2016c44b94d503764daca5993f328ce5a2415c95671012049c81980e1032649742fe8037027e192c32b8216827f0ce438e9432827b04f46f68407191504f61f983ef19a9046608c83ef080e303a08ccbcd07e62f6201bc0e1061e57ec19f94710f36046401b838b179d04668268459036500de3fb8119027a00dc8ec90190a32476a09ed1131fba146488a41198002419428c9060806f046401b9023204e40947f68221027d00de077803702790e2e1c583f7209a117447543f7980e0fdc613438b985206ce826845b209d025616e8043102e156496e80cb01a252f4418809507a21cfc38f93f3127e35a446e409580860b7496e80d1297a1d2404a417b890246ea085d19f071605ec7e740958ab2010c16e92dd01a252f441880cb102e016c04a84dd0e7e1c7c392829d073a26fc1ef811f2a9a03a62d6802a812b010c16e92dd01a252f439284dd0ab2010c16e92dd01a252f4387810b01d24eec94181b309d2205c02d873f05360a74187839d12da270c2338d6923761cd42d1848103e6242c10c84f10cfe223c04a919f071605ee28c90d4812b02540bd90db131222320bdc19b02f5223e7e384631f912236446888f261e253c25a857521a21adc84249c38ab2010c16e92dd01a252f441880cb102e1c7c46e49bf8e7e4fca4d7c79b0345269e0b482232a4208c487849a588c645a24a3c94702e507de8f39149221a406c35b81f6933f183430b8cbe932b08e4134499185ba010c9a993f2931f01fc04091cc9313150c2a38541245126161c491ea92cf42b422c90ba92c7338c1bc8c6892c31f0448c495f8a8e1f042bc49538aa25bda4a3c5dd2ded24fe0dd811d25fa063249ec2d52ca924e642f94c092671ec429d492ba71a163476647b987fe1ee248fc8471c4524667268ea91d2a182c7384911a4920bba2f5c6c501a6033c2f586a2921f0e2488848ff91fe08a4111822f21d523fe47f82210456420a47fd07720e523f647e908d044241f247ec229044643ca0fcc1f90fed23ee0d081991ebd23de82181ad1ec923d614283bc91e7116c475c44308b23fac76c48b7845222dc98793e68efb1df4473d4472835107e11f841f28e11fde3fb8c1e91cb1be40a247678a221d9a471d289174a521a470c81927f5237602d80412a891c8e3918c7f04f64baa300c5a70c01236660a866f0cda309a46bcd890c1a35f246ac6f90a161e1a3b9c8050ee61982469c8d311aa2e143068b7e91ab183c30d8ddc91a72df46e386151ba123462a38ed6919f39d430c8eac919700dc0778315027b04640fc813c9177123c38e48b780fe0d1c98a48b59912324c30b8c849167216c4298d588f471e8c9c089089027204c45d8202827704ec335947c8c9f19b4244864f12b122c62ec85db216d012629c80490a65037e31e80de915f18f4a6b48a98c12073a453c80f130922162b787c6824318cc0c181cf28a6221403b85ab02420afc8bd48a18306561244cc13918bd224e26287689123555c5134887805200740b2487b906621ea442c183039e514c02081648f631ec4a1e487b8c0621be0bb83690d2521b6267876890d3035c802886890d744443e09134895712ac5f8486990664b0cb06486781d655d241fc40916d11ff661b866b1cb91fde2228c108fbf199c5fc47db84a251323ecd5ed0fb2102460047d987fa57b23e6c7cd16ae0ff463d47cd87f610145ba47c987fe29c23dec7570a51181e9a686068f7310245ba45ed8bda50bca6d47b78a26558a3dad661271e1b720a9d4750cc105160a28153005507de11081f6857f20bc15f47ad869254022a7c54f1e950e2607d8388833f067cafa47a981f657ca3d3c5032b2d1e962a39198874f1bf41d347a38a923d6a2f9c63d0be51df62a193e682231e6c08841ab86ba06aa3bdc32d254d1dde3408d9889ff19cc27f45878f26161a3b6c1bb28c91da631495148e7b1764549473980be27c2106c8370ff9040610681008e6f01ec7ed4735804e54aa398c8330f691cbe21c8c6c87031e541c0472d902223fa00dc01b21ed0c5e42283168e4f19b46b9472387522772390c01b16291c7633b913a8e37279c7b747159e023c1a388c67d1c4d1c36025802a83ef03b40fb46f186ba54c2377c2bd05760efc1a292ee8d4319f437288530a651a4e400968c832f19f43cb8581032d1a3e27784e91215163e374860d0b1d1a3633484890c2e5502092c15502491a0e3338b95050d1966341814f0c7a52921b9c3730f461f12326c6692b7d187e1b886058ad61f1a064c6e90192402c4ac458f8b1e58622fdc15f10761fb4ae645f78b42165a2f9c1530946173a2f8c8112abd17be0c6935d032517a63368658838720440e145df826a52322c9c79b10b9164631785fe8b1f402c37f45638912166409a8ef48ac3332c2038ea489a7134c9248424876723f41d9455d952e0f9c1ff8df68977147c61042a79d8a) (q (ReplayFast.packedGroup 6 0x177407c88b68827015446886b6844301fc03e9108801f010c16e803702d20af495b800f03bb20b4110400f89e208942ac82dd057a00dc0b484dd057621ec43780e501c2035c1df92b72aaa06ac3cf84ef032a4d4c27480430ec2184c15384fb112e1b7432b88ff0dde231c007912d2246447487785dd0aa211a407c8536801f015403e811b25c2228c45592f5115a24c40ee84130aa223ac007916e8827471420991fe91d701542a885dd27ce003c8ae48c7a296116c8ed46efa56e05a447f80550a8e231c465807d02364b8437788ab01f624c48a69149151a451a465d10d121e43a2463c8d10f82101c52348978d46296a35bd1e923ea0e248a744fb82d24a349a983bf0f3e065402d8485028a00ac08a811f11fe56d40b986a311560f0c4988e970d6e48b427d92368d6f1f0435b91f4911f24c439e488d81aa52ec22948718c1a39ca3d5c3f318c515662ac804305ba4b7406894bd1062032c112881700b60b1639f871f058a0a723b2c05523ca40b49129165069a15341119438844b0b7411282bd00864dac3a9896d12d51d3641986032c5a20240cd4735a4561f048f34707a4fe50c235bd1e3151a47a2357c37506f634f2356c80f1022398a355c82121f91a4603f807b0102403a2bac0f101f63fd22b0ce9706f6331a246c4690121066e61592ac830b066c0c243d9930a45421e4c5dd0bb647a2112c2dd00861cfc14e93f3044a0e742ac422580860b7439f93f310120a7414d8725006e05a4274827505421d24278874526d6519caae82bf284608921e1c3c30bba24642ed91e9245a1f0491943c380aa0f242f0923d2266490c1e191f4879348ac892923123ce0f0e03e88d085b30b642f085db24010b6690185dd242108960b481cf04920e5ca598063027a089416c81b383660fcc1f78cc485b30b641ec8db5192637cc6fb842f06f655ec3a6846485b3203c1e483f307de337c65d88450dd6284cabd4225878606cc22c83d9192637cc11282d887b3208409f84070c1a356c64741b3990e101c6ee413f880e3212093c5dd0ef902563d08ce0812301642a89310807720c415b403785ba13bc2788037057a0aec07080e500761a940938095100620cc351813f0e9e2644048908b21ba1adc870413f85ba00dc15d80e500761a9407082bd012a20cc351882d024e3e7c95b81ab09e213bc274935f027e0f6422c81b287b342b435590ae87a305142e74095824e00ec16e803705760af427884dd012a1a9407280e110f61a8a04ac2dd0086025401b82bd256e049c15b829d0e9e0a5c3cc822100761a9415d80e12aaa06ac03a84f109de205c43283d104d24d3c19f43d181221a4456f845d21150ade1ce83de84431d4c1ef839d0539049e16e80370576035c15e80950086205c02d81bb07b20f440be936b28f20ce201dc2dd006e0aec06b82bd0086205c02d812726d61c1c01d83d907a20ce201dc09505ba00dc15e8043024e4dac3a78f9f2aaa184c37e92b7057606ac27884dd09de0654274886f0b9e259c11090a9215e410485390b3007611a42dc848d12422494493895d049e188c2038cb90f4232da110c0fd0442248c4a4895f08b24302110c459208642dc85e90b5007611a49a4412785ba00dc95b81ab012a4d4c0dd812703f3116c23190a4824f420422c908281231a1c04886ad2c2902460fc90da806f049c01b82dd00861cfc14e80950e524dac0aa9353056e0a6c392871f0e921d1427884dd09de13a440b805b012215d40418333065a155c110955d02f6158220ac82108291a4685690810d6e42ba2b0c6910d5e42b484090af0d6e1582357c463210e42244b0908c8d231a44357873508c6423239ac76521ae258486a46af88c641fa348d09b21661d94855457585ba010c40b84e9012a13bc26e84f10e521d1439f871f0e4a0a6c14e8037024e0adc9b5935302aa0244957827500b615d43c7879b13a6192c085869114222b0c563843b19e51a461ce83388c9702240bd85568aeb0e2c09343f79dce0cfa1c5c2dd00861cfc14e8729073a0adc14d871f0e8a205c02d82e7067e021c19c4091873a0f7c03a86e3048e202c32a82e7061e024404380832a060cfc42986e481231a94957870f032a016c2ab80e708ce05ec29f86a12866042c1c5908721be42b486790c720f23f4402c803901210e2e1c580f101f63f1a1c5c88d0aea25244a5930f118e12d40fb90c31f9a50ec866412780860b7439f829d0e3e1ca440b805b0572035c09382c5876a0ce20fcc6af2111049e02d804309d2025416e873f053a0ae406b81f9006e08841a280e10e4a519c95c96890e921d1438784dd024e4fcc316807509e213bc0e782c504be06cc1c583f708b242ba1fbc6ab1c1a377c3068eac8717116485642c584d251c435282c5071642ea162c68720f6151416290a9215e1a44853438ba1b641e486390a1208a16e42098e08858b03f41fb90d321c641f443890ca824f016c02184e9012a0b7439f829d0572035c09381f9a49e508a093c38b0d4a0b7415c834501c2035c95c80430e7e0a74a33862d2d1200dc1d487250e3e1ca438784ef012a065440b805b0ce6049c074880b058a51c43d394330c963f24852907503f24102325c64b07ee3f4483c90a111964112325d0491faa41f446590a287ef03f42a387c112be25344b287aa8717025401b82dd0572) (ReplayFast.packedGroup 6 0xee898923f001e48ba008d1d3220a4714007c11b128d00362ac8009068a52f455b82dd00861cfc14e805b0c95002616e800d256e1d149ce80110ab2089416e8043001a4adc39f829d029a055414d87250e3e1d143a4870f25720efc1e683d509de4d4c00786870dc6137401b81692d3608c40ca84f109d2205c02d82a3082600ec369846700aa50cc28783c302f2228c45589351262153c059922507b2485400491c480ab1cfc14e81550e4a1c7c3a287490e1e0efc34386e302d25a6c1188195102e1a4402a83f7016608a40488571123215d202ac7330e7e0a6c187870f0462065402a83d909f61adc08d85e102e900ee04195030cbd004611282dd0086003495b873f05361c9438f874525720f341ea8369001e1a1c26e84ef0ab201d440b805b0ef60be419782a3071615a4742400d806e05a416e8043001a5554a33873f00760a72006c2dd044a00dc0b48043102e016c00687290e7e1c7c14e83b5007611aa006c55909ba00dc007823109de08940ca84f105ba4d4c274804300b606ac15e82bb1f3e0efc06b80e100f600442a280b30bc200340bc80fd01f622ac8a6888f228d02ce05980fd0ddd02ce2a2823100aa0bec89488cb21da44043e0807f24c100460ca845d118e004423191648023154c11885e1001a05e405980f911564bd48b7893111d5003e26e84ef044a15640ca84f105ba4d4c01b816909d2010c007850f02e600440d582bd2aaa0aec95b81dd016a045446380f908b2454a03dc07b0412053414b829d0f320cfa08ac115033e08bc110846323dd08be22d91fe844315442ee800da00e003429b419fa2de45748b2855108d20d8a08ac223045e454a05ac16910f621bc07280e101ae1e7c9a98043033e02d4111822f11fe045432b9156833f0efc9a9819f01fa03ec8a69149228e1c1c546419fa6a605a443d80e501c2035c0cf814d12d5067e0ca8547077e0bec02a804300b650cc03d8737119625c43e089450af21a9435190f122661ea4893407b823e5364015935f0c5a221a008c22505ba010c40b805b0e521cfc38f829d076a104c007850f02e60b74021881709d200dc112935309e215640ca84ef09ba1c3c394871f0e7e0a740a683b52866067c2a3822104460b1407d805b00220efc235401180aa0bec03d889b25de24c400884b52242144c7ef407b80f602047f042fb80fa2922162c22505ba010c39f829d076a1c7c3948817054508861108ff105470224405848111b9088628985111fdd067e0cf915d22e2202c32982fa833f088c0cf902d28da40e481b85dd02ea202c08d86551fc5067e111807b01da067c90d92150aa20a8a0cfc07b0a2a123491692250ca6202a0b9c00f0a1e1374277855909e20b741129353006e13a4021881702e61ca439f871f0e4a0a740a683b52866067c920921f2076202c28a86532471067e0cf82210712488c28c903c8443485c28c902e833f458c28c8ff682e7137427782250ab213c416e9353006e05a4274804303560af4aaa82bb256e3e7c06b80e101ca21bc43d819f08b9003e26e84ef044a156427882dd26a600dc274804300b6003c0b982c504420f6495b8f9f08bb483c22d917287b3065439f8725053a48fc917917323e6487c32585dd044603e423492390a9214da162c22505ba010c40b805b05720af406b872905890886007817309ba08942ac84f105ba4d4c01b816909d2010c02d83f72aaa0aec95b8f9f01ae0384072886f10f6067e1ec819f242611748ba419f81fa0efc0ca8115033e195c8bb83892465067e07e816911fe08840cf85431349067e02a92ef262a046c97a9129033e43ca110c07f00fa442a08ac169251a0efc0ca805b090a26240158115023e23fcada92ef0d4608821fbc3bf032a05a440b870f0e521cfc38f8725053a0ed43258413131223f41ec80fd07ee48ec914838922d90f661ec91f687ef020402a889b25de24c408d947b22510e2e3bf83f682e755441ae874505cd003e26e82250ab213c416e9353006e13a4021805b001e1ca439f87450e3e0a740b9838b273a0ed440b822908d70ae406b83388453151c3878195077e192c209853f045212e4a3d824f0bba4862114c2292242446c235854711964404890911b0f8203f4af242298a8e015403e82290236234497786ef81f645221c5c2dd00861cfc14d9467065e1dec1c5453f925a4c3c93e894925c21e944654173844a0b74021800f0e7e0a741da8559029a050c14d830f0e3e1d14394870f0f3e13742778075032a13c49a9803702d213a440b805b02e6021c17c9467065e1dec46e83bf0076192c3bf84672a6a3b9c22587390a7e1adc25a892d24fa4b84896819f21dd1ade3b2921489f744748878fe3287244aa0b9c70f02e6104e042833882e7104c27d822902e513ee8969105224644742ee8551101612e4329892909f644aa0b9c05500fa046c35b91c5242a45944058653244a1534004893712764bd444d817301f20efcb4491e48d6f15440ba85dd2436474c40584690ca612d491a892909f724d40044175adee05d2209d22d247a487489789a70bba5a1c08d93d0801f1e7c26e84ef044a156427882dd26a600dc0b4805509d2010c0d582bd2aaa0aec95b80e101ca21ec007874f05360a743ca8143029a18b43f081f110c623fc3518221082648b48f8923d22e248748ea912f0aa2)))) (q (q (ReplayFast.packedGroup 6 0x35c22c8c1830b21253e71886692d3e39e22e5c3890b950286a1089cf01412536651867117a11a4e3368bce837706ec349494b8de612a24a4c84519c10d7615d835d0679251e06880e50b29223e4cf888e907f0ffc41f4945aaaa3e7c3c0493b88762f6a498c18709f124a63198d8a924b05fc22583da924739743088e509243517c29a491987da0cfa094c6290251245e06980e304d1243e9478ef691ff10e421d8be891fb19b46124289886e0a22475d28f1ec11ea631e94bf0f524d7a473cbad0c2e2e62472c40917792376074866291a30ffc6c048cb837a3c42463c01d0535100e6d2840317791d9e4238766918b10642af88ac83c3169c0f048b7860a1e0a456c5a10cea22ae0a9811f0cc1228e333866d194d226e0678ce8912f20642d0880a8f83190c13087c0911f32c43088cb2910f112422580e68f8710e468644a982ba1f0a0a2c6810b460e240a284a90ba521ae35182410cc10f2e21d83ca90d305cc4b6461590d22da430a8d6e90d3183430d8b6a8a97152c306861517412146a0481d28fb710ec3ed481783ce10aa3efc66f0fbd1f86315807704be514a050c69501411f0e0a4802a838716640e147c18ce61b9436f869907151ea624881448f4b0e9494e479995120a7a3c4c8451d691d9e4228e1284670a2c1194765985a19bc61e474d8876532a39bc11f02c11cce28280668e53142c05d45df8c36177a300c6950c011c36285877e8e0f029c34282188de30554ad246efa3061a54a1786008da719f41b4416f811a05ba35bc97313022baa348c59f0ae11a360aa949c8cab07dc3ce465381a2499a28cc2370321045606980e304c5042e08581a1022a3d4c28885191ea1187e30f890a8c9707540e882570325031617580c48bbb056c8be458b815214d200bc0170e990ce600b833881d3005c074419b802e066a1e8c01707a115fe00b88e48afb005c3864579802e1bc20a2c017028915de00b88688aaf005c2ab4411802e104216dc01705b5078e00b81e285a7005c1694313802e0c4a0dfc017037d08b600b822c8663005c1984575802e367a2b8c0171b4d0fa600b83e88657005c1954569802e4bea2acc01729fd154e00b93ce8a9f005cb064545802e214229fc01728f114de00b943e89f7005c8094461802e118225cc017206512d600b8f768903005c2be446d802e4012235c01719f111a600b8d7688bb005cad44413802e56f21fbc0172a110f6600b8a0687ab005ca2443cd802e49ca1e1c0170da50e3e00b925e81cf005c073438b802e15fa015c01700550e2600b924e86d31e6c07f436383ee4e8a1adc39707750d4e37488251c550d36963865e85f7213424482fb05f10d1e0a694ec866f19b4244868d05f71f9c3f48a1f0dfd0be62f4949885bb04c4a4e42d98c36070a162c8ed12f2264c38082f10dce1e02151c79b014e0d0214bc87927521f1213cc42f00f509b637488588133005ca2c81ef290e141c3c4842108221e0c939858b013258f20acc30102b202ea127d1cb02060e4211ac0b90842516205cc78d0a0e02e43c186f527bd08bea438337100a08a633b85070172522c32f4225908a11b4a3d85492a8d088600b80e927fa00aa10ac7ed2b9a57220fdc80b03ef005c9dc41f58286077600b8e82835719dc9ca419f802e35dc37c833882f308d4102826282eb4d2c3d64173802e055c9e54169821a0d6c1c94127823a063208ac38f1e9d03f63f287ef291903e62cc85f081bb056ca3588092825036e4049674818f19d4a5b40b58f4204da030c0ad0429017e16c90be80bb029c3cd8342802f02d41f98aa5016a101c063805f00ba1a4c03080db0c12190c1368017255e29bc93d8a290cd609d421d8a4f051a50a458940db80ba017c1ed80dd01b627b40638b3300ba017c3498061016a101c40e8a6f01f24abc0aa927b01fa2ba43378a2881fb28a421d827515d22bdc527860d051a556c58940f9a13202d2030c06100ba18cc94840b5816a2cb2063c0b51406102459640c390c602ca05bc15b22fa504a05ac05f00ba02d43af8aa507de293a05ac693142e299c53740b38f2a03fa048c2d9217901ee4078f2a80b7216c02ac77f0f0a0d9c182404386ca0c3201dc7a10ece1f0a01bc3a529250086014802112da2c74a0640118c5e2cc2007c279122d00368258fe703f607d47eb400985ba010c40b805b09d200dc11284f10ab2065403a84ef09ba00241a280c3018e52f455b870f0e521cfc3a2871f0e4a0efc14d829d029a0ed40078413001a020c199832d28661b4c287846702f6004401d85dd2dde12d201dc03b23d60d4c8db403b868e0d348e44011818e02dc008803b23ce0d1c8e34011925a4c3c93e894925c221ac2bb400d80b6010c16e8817044a156426e8009068a52f455b87290e3e1c9439f829d076a00dc20984f1032a01d42778745001e0a6c18783bf0e1e031c061935309d2003400880552462488c81e88e70075015602a811b25c2251c4519217205e222ca0d4055a252447c0938fe48023031c0618353069a015403d80910bba0042048d10d05f2440203dc11b25c2251c45192f5111623140fb82f9201a506c8e0405580aa4b8445592f51262231401d81f705f2471a02ad11105f2441a01dc24f28f64862008c95302f1003e1df870f018e030c40b841300760d4c1a6801105f247948f7800f221d) (q (ReplayFast.packedGroup 6 0x165c0a6842f15d2568c2038ba5a96628ba574c0bf13b90e561ca8dca8b2f2ba41f9859716722d8444488a7134f121c4d345978b2e2ba641b82b51a82222419b88cc8b2f20dc2cb8528957b2ba4333866f18810b6e55e815505b52e8e5b080df82aa037a5cdc9ab12a225d41a54b998106032c06b8393067d2e5e4ba8907171f1bfc3f985c0971b166459649ffa84e27fa092c68102490e3e243838e970b18a42cf85248ea31d44294400b84be0534a1b862f28421a540058f1a8f7b20dc3de47c3885e1f0a5c0c837056a185c4664b7f873e360a5bec2911e652dee691860d1a4d0d1e12f834696eb10ec21c894b0c1a2f9a066c15501992dce732860d1d112daeae381550b4608f4a704a678f2e190c39f849d032e16040d1945f10ea13ca40cccef0cce33c2252ca671ade18446b844938522567420083b70926129425c4145957a0514a9b435b920e20342cc9569134604c41ad45878b0e1e4c321858d034621d45b54313a8be13ca16dc4a70626168c40c950a819b0b6cace8291019a52d48c084ad09712dae279874528bd0e3e13a861e81bb0e3c06e4b6187e610245c34b5f8cd619bc5cb40c38ce6030a5abd27b0c5a09d46b2416980ba05a41514b479bfa15bc7004b41921613ec01643878f2a03441c3830d0679187e30f805c967310ec21b8bf0961b373c5868dcc921f243c0b04b37885e10e46854b338f4209ca598c80313d212fc25c49d79bb6376405a8d00929710ec21c8be480c30644a789457019e08dc030493d90363d723d4c43b085e30123d3c43b08722f7a189d361157a252cacf40cdab620c4c066880700d908f6404823c896b275c50441f5873e07d219bc617066d037625a95c701b91a76abc87a880231a740084777806624f23b9c85b0ee51ab633b87a6803700a400d441d901a1ab2021c41d0085168e2d1877680b301649e94b2d8cce40c258fc8452ad51a0e30b868283c720bc0f1434b901e0d2a58ec05325cd1f8e02993968e6300a439844338cee10ca166c0f50599089e3f18226850f199c1434b15873a58ea158c42f056126e633689b885b7567416d4313ab3a0c4a589cdbb0cd237524ecc2a313b23bb2587c04d02cd208e21d842f167117763f488230b7a30220adc15b0bba389225ad5c709692c2e21c843b17c52bfe21d842f18252be621d8c4c813f1e6c04f954e95ef0a8c02e837f06192316456850d01c653644624af38196035c1c849e38946278a577ce610e9a3122446c0d711192bb69d68aeb8b4e15c2574ce570cd630c2570d5c713e2125405b4adb9b96199c6f04ad1895211a41de4acf9b7e19a46f0423d895208f425c4ac99b96532c6064ac787f2234a16cc15f0fd2208c5c38dd305b23042562c24b0e5d2b0e1f988d28c370fcc30d4a9d901a27044bb898d135620ec3f387e910462a746a889592abe2dec09a8c06953b208c3f48dcb17060b6460649fdab8e27f2251c4a3092212a41c49476941b28343358a9c958310dc57f49d7817e275a55fc4371b092ade21b8d48954b10bc21d8c18954338ec3388c4c952f27c437b84c1091e16b4a714a93973219bc5a044b78c86097c25b48a3914632cc3348ca2951b36343338d7481bb056c06e9413052a0e22544c48f13e116960c794570b4a59d20fac1f529652a1e779824303a5187663a861718e1186e30d86170c3a2df2524ca8714923722543c6170c22371a53acde50c2e373a538cdcd0c1a3762537cd470c2e350a50bca170cce19bc61f4a179caa19ac61748fd942e38a447e4a6994d22fdc3368bf494d319bc3388d6094cf185c3068d7e94c737843358c0c94c32984619866b1cb12986333866f1885296e6e5860d1bad296621b8bfc94af12a41dc4a4fad1618b40ef939101cd29263068dd49247248c30b8d9a91bb07b446e4a4783da19820c0c1811ffa5a6a521c439085e3442517c3f31901276e3f48823103e1d6c6e089db1bd5269640f89a48c372e0430d8dc89453399430d8bb6943b39ac30d8bbc942f38a46174a13887610e45e44a1198aa532c7354a0f87e60ffc6a54a07887610e45f54a039bc6185c6e648e787e6378a20fd61f11cd08fe20f823f13ff53641dc49fd82b602dc1dc89f98946124425c45979b1e01dc94d814f0c7a165c2d2864a888b38343368dc5088a37fa4face3b0cda39924f6c9ed1b7a19b46e449f18bfe0a2c4ef49ed8cd2199c6dc4997919a199c15a403f83c2169c4cb803e896f01dc25b49e990120e8476849e79bd2185c6e945ff876e0ef40ab84b8848f091c12185fe93bf12e40b983b893bb10e42178cfc93af10dc21c8cea9387270c33586711b7927564ea8c370cda30a24eac66f0ce238ba4e6c40907e62df43378b368dc31b846e4866b1811272e08f94b289a30e7c4e484d1250d27261cf83070849271e0aa8aec938b0edc1dc82832c6d270e6038669181526fe0f5829e934f18f49af494d929a36e43388c08929b19bc3368c068d27253433786928ecb30b43b28e5292e725ccae88cb2934b20844118dd8933f0fcc6e0499187e6323248cc919067920662d2838e8d230a3479943ed90321a42082c10507d9262612086a2930b10bc21c8d1293031fbc2dd49738cde199c5e949678cde27524b2c3ff1a89258633981528dc319bc370495f885e10e4687495387fe2ab21aed55506b91f7e3ef8bf70cd6) (ReplayFast.packedGroup 6 0xedc1dc85ab2c6d051658783bc826b04d409fc6e90c9d04a6419862f03061802092c62b0141033603b85810199037e601866f1af902ae113815e81374b540c1883307463c242158739066224a2005c00b07e637d2005c00b0eae440a01dc38701560e0200dc1550cf5002e00d851f00762d8406f83f30de2002c0948dd28017002c332825f029a087431783472b462a1404d87750d2a50842d381e1089e1b744e78569202e3ccc15e87b3065a0ccc1b740df87e600ec06f8125025319bc60841258a3e2d841f9801b0de2374a06fc3f31bde147c00d8b610d56049206ed2bb01521624372403b87e637bc28f80dd108a0fcc375803b114e33cc13a8dd3076e0e5c06f8b2b0e96440a06fc80d08de057a01dc03b0a3e006c1f98b61063e002c3d3403b8a3e037442283f316c220dc40686ab0076375c09e8dcb14b616643a5883b1bd626ac37689a306b60e5c14294e10f4e2b2201dc03b0a3e1aac06e801b108a0fcc5b08837101a1bac06f815f131a26844538cf31332261c24382751e6649ec0948587080e053c30681b30e96275a094c581090e182433e880d0f3626bc1db92b50a6602941cb84b908f6496427985b300ee04fa06fc01b07e62d8406f81288077147c35580dd108a0fcc5b0803b14b6057c21c831f1a0900ee1f9851f0d56037400d884516c22034375814502be26344d088a71332261c20382171b7232143a58a7100761d746e742178c1a12246dd414f87e633fc6428db105ea12620a2c12502530c7c3d3412584be19fc0a68f33042e09d4a7888a91ab5037e1a383a713b9037600d8b610de2147a066c4f30f361d2ca2f853280370fcc5b088370036033433280dd0f2e037c3708997029a3ccca708ad5052a0b4c40384b9092e140c38e84d50909037e31e814481bb0334332801b07e62d8441b80dd024a037c3708a49029a2b54a7085a7080e201c45a814f13e1049606e80cd07e62d8409286e115b63ccc13a8d5b103e04a43338de3080e1d2c6444129880e1d6a092c0dd019a006c1f98b61024a055435585a316d6298c5068d5b047a34e206ec0cd00360fcc5b08837132e0ad43358d19095503361f980dd0252033430b8757080e3222066c12916c2006c06680dd07e61574422840702be0b6c40f8c890e96378a16dc4070f2e2114341815f090e1fa440f85f102620b6c39f8c8c85b70a34a6194ae82532d8400d80cd01ba0fcc2ae82db108a1004203875b02bd03761f98845106e2034094832101ba26344cc84ad080e129c45a86170e96340c50180b50eba29d2253c845019a04a419083f301ba20344c689ab175a129c256c0cd02520fcc422832101ba20344c689ab175a27044bb957b04ea49ec4d0898719fe36c420382f5190a12663a5875d16190c8609480cd00360fcc4228b61101a0c7c24c83211bc2101c37588a7094e32244dd85b3107221cc994432196c20fcc00d80cd02520c7c24c88370c2e129c54f83210279129e4228cf302be09d43f483bd026217c224cca99080e3214190c8f52b464c0c99481510d5a12e218fc837087610bc203831f0f524c0c08c431f829a568c5d2414f891e12fca714129819a2e8c00d40dd95d21e9a066c7bd019a211441b82b50a52233432c8837019a2e04294801b07e603744d595c90bb9033600d83f3108a2d8441b814f0252033415a8965104218440af40cd894e2894066414f80360fcc41b82b5063e18440a7431f9112006c1f9884516c20c7c453815f090e20845c28964863f006c1f980dd135620ec410814fa7d6259206ec98312ea2adc25a86eb2b8255ec243827513b22ce200dc3f316c20c7c190866513da270cabc814f0036460406e8837056a19a46a04321863e0fcc24c8321080320dc203875711690c861f9831f093212b43a888450802057c40f84070642320c3a5899e864321141f9815f0fd2101c3ad85f1026252cc40f87eb101a268447688c10eae28bc6318bcd05ea105c046845906411d6e1f9875a91832d84348873f132110061f9831f093212b43a88845052210041de8487026223041d78dc8918310042438845080e0fcc0af86830eb732143a5875a8ea3211441b82b50a52233432cc287103e17763a58a0e895b0c7c1f98b61095a15762ae87a729221ea22aecb7d15d112b624c831f07e620dc25685dd0a5235043a0855d17ba283a2eec43714dd12b621b8d4689330c7c5b087bd02aa23041f98b61063e17743de8155108a057c20386ab0c52529c24c84ad28a20ee425c828d1469157641b85290ea21d042ae8b33141d177618f83f316c21964066c7a7019a2ce218fc3f316c20c7c4f689c32536053c5898821297e031c3048487039a2b3a2cbc9db02bd0c7e2cb880d108a0fcc5b0831f175227044a88bab0bba2eb61f98837027a0e543a595c91bd517762cb83f31756101c422880d16c20c7c5d489a110f2261c41b86eb19e6229c13a83bd076e04c41cb85dd107222d492c874b0eba16cc5018a75007636e22eec80d137a255c1f9815f0bba276c113874b19092eae406884507e62d842cb831f175227044a8883702aa2eac09e874b1bd62304ae44bab99e609d4a284ba997524a643d44ba98876302c6038c0d066e302218fc59707e621145b0880d029a2ea44d088ed080e538479994b3072e09d46798db3191623d4682841708b20c7a5d4cb6107e6))) (q (ReplayFast.packedGroup 6 0x1fbc2ef8e0c84cb2b1c19041e982ce01c41de862b095a053c09582e124ca55fa096c75f0eba04b20e0c873230a06cc4c883b5019e02a42e441358366559c3908b31031d04b6096828b051a0a1413a80db0e960bac16f82e903820e7ca598997119a04c40b080e103d23ff409184d104ca2e1c09a83f30c9d04d6297813484cb099c09586090c92181c40e81351e2e26ac4ba82650eca23fc16c84a381fa3992132d4e5142e281caad41c184ea099c22783cb04ca3c3432a88e103822ecc25183b9074216948c2818b019e02a482685ed0c6f199c59d44a384ea0f2c1328f0d089e195447081c1170e0ed40d984a3068d0706b2181c10dd210d43358bb2838307045dd44a3826223842278f0d0caa0f2c432881b0c12128c2f68665134601a22f6c43505b21ba45dd44a393a62a745c88bbb027e2e7a132c44f04ce09941dc8a33074246140c580cf0152128c2e4d04d1181128e13388f30fed099613383b50366128a096c0db02ce0ef402285c904ca01c43a5875f025a17b45e3927b089e3c3432a882310ca002c595878f01fe199430d815e8bdb0ef493d844f076e0e84133812b28ae50142b48419119e2b7c30d83f11bcd04b63af80db02ce01c4133812d09ce49ec251412d8ebe036c0b383bd008a172413288650e9649ec0968f0d10462f1c22786550c12002c595878f01fe19940af412d877a036c0b38045028a172493d93bf01c204b41b8875f0c9213ac304826510ca1d5c20e874b089e04c420c85ed0222199432a86370cf607843c594e9154a2bfc244856f23f11e2ea64856f1c911956133878b1e4d18de595815f07f21ea22e4c07124f61d2c3af875d06b64efc2d2c2670946139e2978bc68947113c439841988124512055c0fd01550d6e07080cf116904561c489e281b7139c31b80db08320a2c14682850e961d7c3ae82eb0c6e0ed42e485a5106a045409589a50712098c0058a0084c72014ac48388822b206c08a835b0946032c06a826286b718dca6e8805071233d4ac480d506b613ca2e4c6370b3e278c06580d52ace098c0958a0489cf1d7427345c58dd210d2273c41905d6139c20c85c507721724a5d85c68b93261c2e3c4a909224d7a2e2c39f076a261c4fc844689cf13c427383b90b8e17242e281490c762194312841910361954a5d885d095252ec145828d050a206c3a584eb106a202c48081f70f3a134429a80d10151195631284e70772171c2e281490c7610644c3828510ca0a2c146881b0e9620d441c885d0caa202a273c39f137627e42738986937710641da80c688330edc4048419134b55e44f14419876e10644d284e926bd269693d898713f24d7a4c3c44f130d10661de86370c7618942e3945708321d74133927b089e219407f878f001645142788873178d106627886250c6e0edc4d280cf113610624d2c75d076e18dc312874b116a038407286a30833509c20c49a3a72a002a4cbc39f29661cdc48649918e42062a3d8c2fb15fd129e11b84a681b7036c1dc47858f0a42f40d08f928f0b06940db8f64892b1e143d88304847b125411e4987aace099c5028abb10e5233e7c981b122a912b60d99457277e200c1da89e9019e038446784ad116921ce43981b1033a3d92439d08303423dca25cc39f09720aac4394435901e10d2470cbb507e62e0a399c4950e6623824b2c0290cea142c0a948cf81c2033c1c848cda30a4f0421348c188120fc460748b5872255fa454d57b29ca3afa2b1cd3d0ac62f0a439c8070dc212e23adce991d5a39d4305875a888321cc69e844118b520be20e89a112f221e4439882f1d3e22261398e3890e73b1c6798eb690731ab433b91cf005520be67992771c7a53942448e668f8b0a9c3e247eb9ce6185c75545cf907626ac4ba89070e0a173a3decacd15ce2c143058af48f4f1be43708785000e11ec23a87a3928e13ca3c8c305000d1e0628589608ac7391c7388c5b1d6e158c74a435b8b021e741ad47759d32392475d8e750ac6317a3adcec91c9239d43938eba8ea323549ef82208e770bac2794739ab12066a375c6f9070249e43dd46e18a0a500a341c6f90f0d161e2c38e428cf7396c71a8e9f027e3a8a0b7c16f1a7d19665dd8e690c323a8a327c8cf178d04d6a2c8c5f1d8a2f1c75d8e75026a39220f0ce471d6e3b0409f8e7082df317c0f08e49088205ba300cec329ca3ae2276c85510a621d427684e70a7917fe6ad94e51771177616c88471c2d173e2e18e648b13130423f88351015161e7368ebf027e3aca2b4c80309d613544f4412d825a0cea2aeca37148229143938a388a3f17fc14789de892f4fb424b44ad8e560bba255c82f0aea1cea253d2d3264e062a24ccf551f463e847cd85130f45125e37a8f1315d50dbe1b780e6891b0134044847508df12e452b4447a2fa173a200c0890a0a14da1fad01f26a10e1e2238a22800f001c3c043818f021e0c04481f686b71b249b2435786ae0b2c1678f9086af3e0416b9196868f0d1c1e283c121790d1ea73919c86731c4c2464333869e0d5c1aa91be864326940af431f805200740b0416782ce0ef216dc797092e0fd2169c81b29760e7c19c42b5864e1e42126d5af2af50006018802f0001013e51e8f68809b013402783bc847b08f40ee4217900e12120f0cbc71d5a093462f41b3876e0ee4025926c829f131441789e90c06) (q (ReplayFast.packedGroup 6 0x2c62858484809f1d2c06d803b18de4c0c94c89d303d252cc098927b04ea52ec0fa8029073e206c17585ad009e20d42c48477033e13cc0058c170c120a9c417858711fe2c2c393894a809f036c01d9303297607d4637874b24f60bac174839f09a64a644e981e9016252cc098827508ce00a40ca881b0586175431984bf03021cec486848708ea11e423b881d02da0da43cf83411d960a9c0f087630efe235442d9325044217e484a854d09fa24dc987888109660fd4027436986823b2c69686391d7507866838dc31bce37b40f08c0e86830fcc4f341e1811a15bc291416d93a6173c24c81e107ea21f4493816d0e6a1544259416d83c219ec0b685c312aa25e443c8705111105b67348e63025a05b20c0c4bf030104b672d8e710ade38b202dc5ad11aa1dfc181885b148e039a01dc75f00b60a1406d81e9025a00ec369867d2ae214dc03b86430b02123c27984bf01990bee8ac846323c10b6e813920b240e1edc7c9428188f612f429d412d8eba036c0f4805b00761e6c50c85372652201c4048285061e113c0ca83a9058621941b48077091e0b6c005812d228a1d2c153919123fa3e5401e828085b7123c40388090802121425e84c10a7504b63cd87b329a60cf41a0837f0a564fbc26384848077036c02d8285061e113c0f4819507520b0c096800b0076451403b874b054e1ecc8c88f9500660a06035887f11920a045118271234249248df412d80b60a143c7812d070a56441a1874728662442096c0db03d2016c3c78a190a6e4ca440388090a161dfc3a5853b01c6159c4ff866280b71d7406d812d0de2113c0f4805b05f6002c1fc8755051a1d0416d82a7228a0b641db87b30a6e3cfc1cb8b21156a105c53243f981b604b402d82fb0de207a43a5875f1c42002c1e5841d054e0b6469f8c231d950bee0f484012b0614dc37c813485b31ab429b8ae70cde289a02dc7570ebe016c34f8eba80b7036c09686f10796275402d875f03ff3884005880f138225dc7648e752ada392202dc74b01b607a4058812d0de20f2c227875f00b609d417d82d903fd0fae29b80e900521e020ffc80f138225dc93b843529ca1f9c3fa8e3f02be07fc5ce42fba28a386c3748435108e0fcc6db41ff8b6612240ff959b133e38fa0ffc1ff1c7e209c6e1412d8ebe04b20f4c28b2441059e28585ad090904b609683cb03d209d4146841d05f6002c60b8069228a059c4e089772af63b2217dc2fb01b607a414584010f1a04d440386f90dea0ee429b8143010e035c3ae86ea872b39b47218b431d21059e70a8ded1d660e6c0b342fb83d204b4146827505f60f2c3a5891f083a3aec4e989c112ee49dca728e3e85f704b40f4828d089e29541f582d907960fe43a582fb06cf0fcc1ca42fb93a6165a0a9c6f90052009c28580e905f6054c42d87a70efe0d9c3c843f9825a07a4146844f14aa0fac16c89d304ea0f2c1fc874b083a27044bb94e511ce185c73543f993a650a21f5c12d13a607a41468275079658741f588471c1a37fc19b8e1087d7587420e89c112ee1d2ca728e1a85f700a437a850b01d2054c42d849485b3211c77e8c1f1bfe023468b41e98eba113c0f4805b228a0c2c3a582a70f660b0682c91be80b7036c1db880710120ef40a8814300b509960468c5e83d3036c1db880710120ef40a881430016016e02d80890a1614da02dc05b02a5059e70a84171a6104d63c68054825b113c06d81550772202440183a1025a07048a2813502ce2b420e0c63f0b9a215494b41678b4619d44b281530a12297a09ad5c3112104b606d8155001618f41dc880710121734223885b091a015206dc0db025a04d41cf927b29660a2c0b089971ffa19cc50d414f91fe2c2c17d894a828b556c25141358ebe139c09680db0ebe04d414288f502ce01c49948809089e05148a2814f28ae1e1443986c70da2507432e414f874218ac3c284a7280a15a436e4145825a036c3af8135050a051447a8167008a26bc03881312652124c227814f28ae07a43c2961d088a152c0e041e9825a1d7c09a88f52652036c142814502ce01c402289af00161e3c0a79457089e0994439844503d1099636b86d101fd07a6096875f026a4ca430488f501b60a140a28167008a26bc0a78493026258740e0c7f70e96099470d94e9027e2bfa0a7c8030c561bba09ac75d09ce07a4145828d04ea113c09680db026a053c0e082c1001623043378d548583199414682d9025a036c160878510ea273446c85810f1a141c29c42c18cca0a3416c828b025a036c40d83eb11b24e5427682c087d7036c4e641c181b604d41e581c100160fac60b832087d70fc446943219d3239d40e18c5e85b31c840c741c181b604b422781e9026a09d4146828b029e10741e582eb0382092425383230f0a182427282d90642247c69f8563131a245498343218d56556c2ee42c183821b5c3c2414f879658748a2800b0a9650a433284452b0612e41dc80e907d504d606d81e9051a0a2c13a844f025a18ac09a814f05820bac3c242e180161ecc1539213034a4302160c41d07961fdcb0e91451c36207ca72897907f227344d08d510fde177a0f4c4e701b6059c03882c1077a01140a2844f025a07a4a2b832110e50b06170926505de1d2c160432187961fdc8a2800b05b21114132c74b04c90b662c0878d24d509968a286ab04ca) (ReplayFast.packedGroup 6 0x1982002c75f000900ce2d48050800b001493d82eb05d200ec1cf9329017e52ec4f8803317aa52cca708b0710361d2c0ad8649030a20d423b941709e6251c0b88e9d18e611520b8c427040a3c420adc005025b2dfc01d40338ebe001401d839f265202fca59839f10361d743a588650066109c212820b0ee22172019d3cd06da43e2002c03b006600144f88087003200940c0885b14320e040058087089e1d743a5875f054e451416040b7885e3452002c75d016e001401d803317aa02b4155874b0016113c3af82a7058102de019800517aa002c3af9144815b0a1457b40058076001423980b708fe05c4019844f098212fc25e875f09b21354056800b228a0a9c8fe920f242604b42dc8185029a41a2056c01d0052009c3bf868310b61e3c18280e10d460882002c0ad007600140058033089e0b0c4fe875f0e96451415392052412056c27484e509c23e54909920f01ee06dc096935110fa249c484860b1d59056e00582a7228a113c06d93290101036e4048216815b1d7c23a803b006600140059145016e119c22782c30e960a9c90291fd015a4ca414295a31006464401e80db242627a40c240db89e213ac3248f95241e17541c140ad80164514153844f01030c2c1604005803a00a401380330df2142c3bf868310a6216c3c7830501c2039411086a32b2600cc37c850b0efe1e3c34180af237200ec28b885b060a034400e80ad005203842d6848509ca27f401380e504421a8c25585d5090e1a1c4a3844f058613a41778275000a5844040821d0492056c71b80da82b7212c42387e5123e3cf43f58e11168e597c70b40db81b6257c1b3815a81b71c1493b897b130a1f0c59b896f0ade1af2040c14d277e1e1430d8bc6800b09d4233801d000a05340404033807600cc0b8856501b627c404380d70302216c3ae93ee830334bc55c40db806611f401d8171097e036a0b8c08908f627c2019c03b00661a140b881810f2658ac3e885392c12020c54441e993420ebc4c589790b6906063af818083b327c437c818b85561b820c0c171007600cc342881b10ca4e543d981810316053456a8a96831700ec019868515722a220c0c03b030253840a68809100e2b5424289f0830300ec55c89f1003a1bdc074848482e300cc01d80890a0627c206dc6791dbe19842b3898880671d7c019407181a2034c3dd40618f6607dc3bc876f01ae1baa027c809100e0182019c75d007600cc0f4804f00e21a44a7088091602568c40388031e6609d41d0814d0f3e0b0c17482eb0c9607440ea85d50bfa559c124825d0ace27c40568595090a121c3a580812c22036c7b68d3f0872056e48f92771d75036e3f581d91a590206227849902e2407c000920106fa481a038c03b006653844038809009e1d2c27287b300c31214ac489f080671d740199329100e20240c0804f0076018427482ed0e9612143d993670a3d0186432815b265220241d088031da2061447a9457061e113c06d874b09c21ecc3c780ff041e084c0958f0d05b500ce3ae803280b33d0c1128f40809b0d841c84033809e00ec3a587b3006601c427482eb076e202440384852b12277a019c757007606040ad874b009e0b0c06d8487274e0134257847909c2119c01982e905be001430d864e800b09d422781712402481c9058f9323ba46741a480050baa01841a38785170d001607b80810a92242402c8383125e087c00292c513220d1c1544171ac3a451438292571e2d00ce3d9803b02b6113c16183b706b60e5c40189e9031601540c2951d0612263c10a9201217a481c8de920b231e3e4c3c2854904e200ccb4080f716ca2e2c1c187e310fa0bcc0b88970842b1074b0e91451c1a377c70d82150d56166413640db89e6156c06d418180760d040c089f0868319e455c41818eba013c01d874b0f661be44fe864909ca49720b3c4191e19036e4a3874b0f75013e01d808913e21d2c3ae850b0f6500ee40d80db03d200eca5d930303ea013c0b3818108e6019c1a0867d272a134406880a906ff160429a434180760e7c40d94bb01b607d40c0941708fa059c027930306fe2f5426880e1068219dc2fa865a86ff060401d94bb01b607d41cf881b0aca0dfc7fe95250d450dfe01d94bb01b607d40c0847d02ce54cc0274181809e00eca5d80db03ea49ec0c0837f07eb1604247873a87e739cc5918e6e80e701cc1c2c26103a50dfe0c0864301b50da6220866f18b506060b3804f007652ec06d81f526060e7c0f4818106823ff446e43418cee16b432d86a301ca159c5ea84d083c350a4732418182ce013c01d927b04ea52ec06d81f5005252cc637929926060e7c0f4881b066215c403b875f091e18cc20e84f3090a1d742b586f90016305c03482a70301059e027803b2976036c28181f4809f00eca5d80db03ea0e7c40d875f02ce036c02786430ebe01dc01d927b04ea52cc63794bb03ea4a64981839f03d2206c0f0874b0eba20d423b84f306824a1c3ce94f12c690d0606d81e900764a64a59927b04ea013c3af81e10e9620d4a5d81f500520e7c40d819e83c331bc20e864300ee52ec0fa802926060e7c40d83310ae21d74a1084fb0a1613cc00582a7182e15ac46c8181888258bcab94145828a057a0b6c43908762fb20b3c4bf08fa1622027c75d0ebe00eca5d80db03ea4c0c027894709a21be427084d502cd))))) (q (q (q (ReplayFast.packedGroup 6 0x256c4d589750d0e03f438294e50fe6121c24284b10bc6253a063c83b135622e4aad8c4d04962eda056c05104ea0014022941f073a206c05682ab103a20ec4d589751306031c16082dc818f055406384870e0a0b72056c0450b4255e4028828b000a507c1ce8965095202b42839459290e04d4a1787ff07c20f7c1599274815b19d405685a112ca2c92155c6750b42225c1558aaf11550aaeabc8897018e4a3c2ac40fd81fa1c020f0c15512d903f64bc89b1055620ea028d40d000901163a58005073a011407e94bb10d2014468d405792da055c0a380570f1a560c030818b10d103f6002804512da04c41ce83b704ea03f40f082db05c2572475842e19356260c16eceb11d72385c69983591d690b6e0228679000a0e741db896d02ae051c957819f10021ffc9598869031627d20cfc39d1036067c06a888d2b59078613a92af03c209c4160c83b135625d420485fe83c319e413a896d02ae051c1ce881b03c2207410693ad033d078633c896d02ae051c1ce881b107626ac4d4897512b61c0438294e50dce1fcc243958923be21a411080e90a161a1c24284b10bc63a3a07ec0fd12be078207ec0fd0fce1f9440f8a43086903f641d955b135625d407e42ab903e20842048ba681fb257ca728a42808b1d2c02240b98a0e04d44029459290e50bc05c928c808b03f4002839d008a49eca598b1504ea04c4091811f250e51640a789d503c1011607e8005008a0aac40f8e6b0cde3152155c005107626ac07e804510920f2c508800501fa011441d82ab135625d4a0894e485571024549404587960114138c81f11c903f63a580fc8357159c29d40fd800a08cc07e94bb24f603a4a598143026209d40fa839d103606ac4198129033e58bc0f08a170eca2af440f8d5a83c305140f087e50fd217c20d5c81b041a20ec4d589750552051410682710cca20ec4d4895b135625d438094e51ab61c1437388fd090e140c033865b090a06ac34384b11cce29e474542a991fe539450340fd8e960f2c002839d03b2083441d89ab12ea011442480fd15de39cc3378c5119ee539207ec0fd04e331343378e6481fb083441d89b110f226ac07e866f109225d41e58a1113aa348cb138271249a121c2b5928881fb083441d89b110f226ac1e58c1f1092260c4ba8a1113aa2fbcb13924d06b2121c2b5928918b1011641d89ab101a263407e88471c2e382402282f91bfd0a164b387fc81fb20344ba898d0fda211c42287670e02381413a82dd01f909c61f981371a450766a5581db0b4e0acc93a948281734a2c05c4167862614ca02bc68503020762022c83b0a0e556c5cd8275090e4a245168057008a059c09a426da9760574254878d0e65092e12581fc82df2b940b74259968a19ac5d8425581c20c1cae942438c3e121cb134225826e34c210fc489202225620b8c171099508765c98ba1066e2eca10bd185121a090c21342159cda390c10a866d072908562178e1e84273a645e38e750c1e2f1c62f843b0641082e18381fe82e305c443241ff884a574c22a41b79c6619b472741af892212a20d6cbc718be34fc1258774834b53a43d88aa4816f10e405b419983323d7c0d89054833306b40d48f7282cf201c1dd412d825a06a40ce9042825b41540cc9082822706d40d29082821705742e540fba02a3bca062ce1505ea34c2056c2630ba101860fb8061010e0e0201dcbbf17222ed45cf815b1371004eacc80e90cb900163ae80050076206c3a5801329760e7ca5989f126521d7c0568835120211dc062928704120dfc01d801329660e7c994927b018a4a1c104874b29c20a34002875f00162f1c40d94bb13e202b441a84771202233412c879d05d604ac36783a7021638e2062c013007602bea5d805113e102b60968012810312fc31583f4809f0e2c07382e9022500fe84183c52279004e002803b0026002c01f89f12ac21d7c551403f800a00ec25b8013007e002c3af9145089e1d2c3d982a720d200a40278bc7031e0664860403f8076004c005875f228a27f4227874b029a013ca2b8081092602b401f8bb502b62e445cf866d03fd00fe00582a70f660b84278803e8103002c3af9145089e0a9c3d98080809f004c00580050ebe4514227874b0f660a9c3159213178e0b840da84a722b1013647d88f6807f43040d08f9480271d7c01d801307721d2c002867f007e01344f89589100a4aca026c147106a0edc145881b004e067a01fc03b000a19fc01f93ad13e100fe01d80130772051c1db828b000a19fc01386950441004e002803b007e03143af803b0e96201cac489f1000a19fc00e804d0a160e8411083b5007e063c2338763089e07cc4fe8167015e004c56181af178d004e3a5803b076a0bac16f804f00260d1c5c3404f89b2139402740afa086418c0579067158606945e340af8d4a1b0c363906520aa03ec2a08223033a095427e89351185015626d84d70dc9013601d874b100e56244f8801d0742001433f804d0f1e088428586970a7501363a583bd0076201cac489f11012001433f850b2b6a01541028853009a13c4452404d809a235405791b905dd0136038804d116a0dac177403f8076200c404803f000905c6247878d0a0a1604b04415b885e2e22062c67f029a3ccc12f80c4807f19fc95994210d2a27c423d8fd9007d00163ae800480a3079c33c85ad0a16) (q (ReplayFast.packedGroup 6 0x114a0f940d04ea0154a0786090cfe206c0e592af061600ec0ab8e210f660a9c3ce8a210dae1b1400f801301d2466c32d84f505d606b4062824d0429015602a80050102503202ac04500b6015400281cb281e25b4a06827502621d7c050c91f1eda02dc1554055809e011440d867f059200141ce92af12da50340ab8147017227c40fb80a101d20abc110850b024e1a5cada853b040a214c08380b100aa136406e410789c6139406ec12b178d028641680a080b727f4027c81b055252ec1cf927b29664ca4146828b01d2001402788330336016c94386fb282e08cc1548005009e20cc40d839f24f652ec146805b11d6156433a8a5c80b70aa4002927b0102013e174804f055249ec02d94b302620a3413a80450ebe1d6a027c75d008a016c154927b05d200143af8c17051a107446c839f265205b4943828b29661cdca5d81d701ba04c452a8275054e26344de89a1122a22fc4768077020e10942248d3f071607f412486e30d2e013a0fec1fd0e5e316a083c8d9083a05b44d08979131a266417881072bfe1104a72822485d3016c174875d055219d493d94bb073e4ca4002828d29661e74a87886504c720b431d80b4835b428c0d08f8c80b71d743af805b04c60aa493d828d008a3a6475d80bf9c9239d476280c91d59016e13182a924f60a2ca5d80e9051a0e7c99494b3008a19cc3af81ad03ea050c37c850b0442198434b80bf0a7618b4429877106061f0402d42e9855249ec14594bb0229041e20e82dd1c72312c0838d3085531d7c00281cb0796011448f813502620aa43328675281e0ba4a0642a9826a04c4022891f000a072c1e5839d10360bb417982a911b2014413a828d05550bce0228005039604d4098891f079601443ab827505e604d440082ed05ea00749598045000a072ca9c816f8262271c0b742f5915614345fd80e329b21972176c00503961d5c09a82f5008a2364098891f07960bb2138c41d123e09c217ac0050b4255e44b2814908d25032179c8d9055509c64d0897904e23aea176c05105d309d4155c41d134225e475d82ab05b9098e02280050396206c1ce813502aa05740a480b903ee098c4169539026205be08a826702dd098e131880a85c33a1c73188571d3d0b764de89a112ae25e438187f30dd217047344271855609c2062c0c51d650b6e058802a85833a34734860b1d450aaea7295fe8553231448088ac84e31c0ca8f86e91d7d092e21d842f1839011602281cb000908fe11f8662808b1d5c02242338e6e05f63199510825f477c557942081030b7c04040c78172031a040c28b073a206c419873907c20f7437c8187111a11a2014c39d2956076c0c18081111a0acc01481430b5604bc0fa92e4816303a405840dd8896575a063c1f7031600aa040c233073a206ca55888d03ee066a033c381010e07dc386802a808b1d740408005073a0144022802501aa223416f83e2808b019c0228609000a171c4b640bf88421d4205cc0d5111a56240c6928c816b05240ae881b005611dc08540a185be44fa040c00503c2019e3a580450c1200141ce881b0172019c2a58833010252ec93d94b3250e0f9447581dd0516243c0ef844908ee505c06380be8103001402280670a9602e41ce80dd076e028405a841f15ae020205ac005008a02e4033839d076e09d405a4081810227c205aca1d29ca10244ba8bc116ca2f144cc80b481431824050824a81bb02e4002804500ce152c1ce881b01ba054e35686fb23bd037671083cb101a27540a98a1c80cf01143048005073a206c119817d297607d407480671066505ca884067817200140be927b04664abca5994bb04ea07d40228609124619cc1388503091e019c06e81d884e32dd45b989d519e63a4c3068e6e83b3160424789210e7505f600292af008a0764028817d004a02244468acd12c20b7c790417d8172014400281d9255e08cc0228609103603a40be84690d5a1e7449189610aa6273c510867300ee1cec36086d90cba50bc0e9417d8c12050c0be958c818f0e2c39d40ad873a050c05683ba8173031c02280b9297649eca59828b01d202bc39b827128b2092a138c7372306152a0cfcbd50a7601c42ad80a9091e14d2063c0b9297607d437c927b051603a428580c70f1a521c0d58bd4818f011400292af073a02e4a5d881b24f60a2c0fa86f903362dd44ea80b9297649ec1458045103600141ce81f50df2066c49194b3028619cc406819f1382213c4bb88f124f609d45bd80c70c01067e93d82750fda2dcc5bd870112fa23c406388711d2d031e93d827529760de44c98b5705e21d4205cc0510516001402280c70a9620cc05c896d028e19e40cf40b99036001402280c70a960e74028828b0e72201430480b9049619cc34a92b307d1092e20f84090439054e4e08977081228a45c98471174104d64b68004818f0014119804512da050c0638085010e022406b80d92b121dcc9f78380818f08cc95786090aae0fac03b8152815b05f43d2800903a101163a580ad008a49ec13a9299000a507c0638271107626c443c81351d623ae469980b51d6904d641d89b5123a26ac47489751ab617fca728ebd1a6a2b1462740c7808a19d405694b3297649ec254828b07120524098827525320014a0f839d03ee09b40cf82210a1628ac40e86611076075c4d589750552031c550883b1352) (ReplayFast.packedGroup 6 0x2f5401540a38296028a175c2eb1c890a96152959a82b34a245168585012d02ee052849f1459026628380bb02b2201404c434d887610bc60f431388763152146c43b188d09361cf94b30162012c2088651085504f609e824d051a2c220c5c409031504f61468005049a20dca06813c851b0bd4a068fff03960a34174c3ff1ad90a961d58434851b0d3414689530cd219c4002840717a50a3617a940d069a0ffc152828d05d218446c442e987fe3652146c34d054a0a3418982e9052620841ac42e985d21f941acc9a70bf50ba60af874b04e10a9620383ff051a0d3417a82e9054a0aa430e832191260b82152c2f5069a0a3445095c3054a0d34189c3ff06150ba614683ff106e0c4c4b5834d05ea2284ae182e9054b1da443684bf05490ba645082491ae20c843ae82e8869b0bd41a686710cda0d64b3b868d186d0d6641b81d90fb10d361ac869d06990d6617a8359281a08f21acc34d05ea0ffc094800506a735f446b8312869b20dc0ec8d9686830dec44242f58682440a046c08d05e90d0641b800509750cae374897712fe1c5ca72413384fe04ca190c80d15e219343f28876843f1ba401d8139043d0c4e24481f4861736546be83371ad90c265cd8d7d091235b2055c0ab18050c1e5a58b712d322d7210fc7ef043d00ce40a8032860b0014a1543038df21b8217ac43f10250b264078858827710ec09d41c38c1e070a13cc0c5053d08d64078352845f211c13c42218592088204cc099046a08ba179c7c915550bb608f87b485d73a9c19b8e6e85d3364419b8d7885c3167c41981830ed217cc27c84bf08d90b6665e8cd1066e32ba164c0850112197a157c3ff15f90aae7ff828a8553101cae242a58b3e18a41e841f5901a07d44d5883b0fca2e520fac90703e90a5e1ff8614851b072c3b5428b82be21145f942719042207c468426d87fe29a212ac407111d09363ab81cb047b20dc4b54233999a19a46554225854a39aa10ac4ef01f5084e4238ca081c7141c1568677017614ec2b380e30699082635a886683fb07540e882370325012628382ad0a7601c42ad804883eb26044c641dd800a32f43068cc6839750340e541d9800a44da0e5c005220506de1f78dfa835f101c3494173828e0e7440d81730ab205ec77641ad93ee27bc4f5833713f506860438ab910b62e620cfc0cf18e5062e2038b5282fb020c0658ed482e3319c3338c6482bb1abc4b14153949628ec51c860d0ab904d639f829a825f03a4195412590ea4aeca2941078f1e125a06ec0cb07264d9a063c0270df50316002829a81734eec941833e816f251c78f40b1800a561a057c43b086902a635b957a8143383c703860b1c15020623b8eec80db0a5c4d04061aaf24d7c0d794be80b732dc6698ca919b2330c244858e80af327c64c8c9d19362ccc64b4051800a0af2027c59d0915005600a8e34808b11ac29a403b89123caa010c06d08dd007600e940a803f3a44752860b1cd900563058e32800b1d2c0024013942e1e8455e40058ebe011440d801529760e7c00281cb281e5034145801f0336004c01081f7074e3aea009c01529760014a06828b10360e7c00f819b12da0cc4419940f002600ec37d941702fa4fac18f403b800a5034040801f8eba005400281cb073e52ec009881b003e27c40b88d1a803f011400a8005281e072ca06827512da04c41cf816d0076305c94381d7009e4a6400f8015009e4a64002940d12da072c1cf803b002652ec943811f03ba140c14580e904aa206c27f80510892221c240826100ae06f41eb926f0d41015e321807280a300540278005073e52ec4b681cb281a00ec943811f03ba0a2c00989c901a20acc05483db037a0762027c013002a0014a06896d03960e7c01d8677051652ec0749287023e0774281865b04aa0c7c11e811511364f642c5403b802a00140e5940d051625b4a5d80130f1a09b401d81f508021be40cf403b82c21cdc0919458803f01a420e89bd1382255c4bb82e1003e04eca728ea280531e8458f40158eba00a4002940d04ea0144a07841d0396011401d8015009e01563338eac809f02dc027401580520014a07839d002a206c0974029805200140e580130eba015a00ac01300521a14022800503964abc4b6940f281a055c0a38275018e00543c98055030227c434280e90a06446476f8eff04124f64ac540558f2624f200acecb002a416476294e512fa23c44c98d3e802b38547578d311d660de400a403b8076381a028c01315c200a63ae8005073a004c40d802900aa0144146815280ab0114014800503960f2c48f801300aa014413a828d0516107402782d90425015609a801302ba1ab4abc846e809f247c4e0897711523aea014c00500261e340278029026a10cc1ce8a2b02920574030404f80261e3400281cb008a04d40278055028605440309589031614da02ac91f0425013e0098005039605540a4815d018d00ee6908e631ce21f4c736401f986a30ec42b8c448027004c1cf9329009e346c02780af00271d7c02a80050396013ca06827512da04c4a07941f008a004c09280a08027013c002941f281e0154022940d04ea25b4098875b008a015400281cb009e503c957941f12da5034009875d04ea00ec05b8271036e016c175801e80b7183c73a401f854e1ecc7d281a10362438c47c917480271d74027800512da))) (q (ReplayFast.packedGroup 6 0x3a4110850b00ce226c1e684291155029609f810680bb14940dd85d280871e6c02e82a3014a0d740218adc814b0d7479d409b8c6604840838653122e26dc1ae83431e7608e41ea406f8af20f643fc4027873a009406a888d2041005e418839d10362c540d9812308360f7c392872b04ad00460d281d9004e1bf406e8011060a52ac44681e280230374013809b0dfa0aa4008862f03060afc26287fb02ee21bc82882470d36005c073806f0709004641b83210c5e060c4198761020e218c2c68a85027a004409080a524a20984121892901cd037601381a501860694a06827512da0554098883701361bf40b9808701ae03745cc879b080e054a0b9c02701361bf441b8761034a155c0b9879b0cfa1604247817b0a6505ce0d2809b281a25b413a8155255e04444ea9429080e24ea0a2c407196d044620381dc814b029424f89ae80b720cc1ce896d063e06cc26f822c804f06940ec81a5004e016c3a2830480b706944b6814302aa4abc1ce83b704ea012c013879500b6021c50a94bb20a60d343e78cf307022c9a02dc0270e8a016a059c821080e331a02dc1a50aae009c3ca805b0b0622ea02dc1a512da055495789d3041a050c1ce83b704ea012c09880270f2a026c37e82551ab602cc02d836303ee0e041938145128a04420a2c6fd13a609d410682551ab6016c1c092b7028a4b8a02dc40700b50516106825513a61bf4492834d028902ce0d2820d013625b40aa8255073a0edc13a8d5b0aae050c957804b004e1f2c3e78f9f016604461ed81b9119502ce37e80b305d61ebc126850b01d202f411f41078306417c0f5854f08da4adc56e4027813620dc37e8761022205cc26281ab10360e74a06896d04ea0a3c098810700c208740128089162a009c77684e10059009e06592dd01b2009c0d684af0b2a102c27986090ab9087604d86fd106e1d840888173035625b4a06828f00c20e7440d821d04da1a140a38aec84db5034147896d06620e7440d8107098a20c458a831f03663c2c116841b29fa095e38f954c843b0874030c62500c105ce0b9940d035505ce088809b0dfa20dc3b0883103560a3c4b6825704da051c10e8685168205cc3cd84e12569087610e840b05b109b61ce881b106206cc58a841b02461c7c4054257835625b41ce88370222026c37e87611062052489f82058e3e225a0d5c111013656e2088c09b0dfa20dc3b08111098a18cc2d3951082230444a0681a5813608f209fc0190539044604d86fd106e1d8409f81a50356219408841ab84aa1e6c41b827505520a4c45e906f104210542cc8667107627940d580a7165906aea1480991e49069604d86fd106e1d84457813f84ea20c434e813f255e0a3c4b689d3028609540d293f50aea0b4a0d2c6fd034a50a209fc83705e622f419b906e81fb079ca47409f87fe3c0a04dc0fd013e06ac3a58005106e04fc6cb879b0d0a4b5445081410296081412b825d01364ad42708b40827f001441b813f0fc2365a09fc005106e0abc00292d5114204c40a5820504ae097404d8a6d07fe09b4541813f14e5026e3198183048620cc04d80e71252114c0bb426d94f6185c53942438aee12fc43d40fd813e06ac3a5875d000a09b441b8271107e1ee4201829705f220ec37480fd16ce26ac4d8827512ea21e4121426d813e06ac3a5875d000a0b8c332833d0f36029c174825f04d90ba613881e5107626ac4d8897510f20ffc54682e929ca589c3338275090e187c6c8433d85c600140d5830b87fe35f43368d6c85c7027c185867f04be0b8c185864300ee027c12f81d5026200141ff874b04e206ac46b883b1356241c6be82f92ad2358a185c0050eba0ffc3a5827100ee065404f81ab05860c3c40781e5107626ac4d8895112ea21e4185850f0f36029c1ad82e92972121c19e89c106a62afc5c68d9086a7242c2b5845f0f8d0cf678282091db90ba66bc8d7529ca0e3cb1342e38f36029c136c58124e2086432b93e281772d7c31b8b3e806f0b8c01b409f817609b40d58005106e027c6cb82e38b021e6c0028121002209840e682e305be0acc1a18083014a0ba20e6c07706c23c2479d92d705dd027e05d826d0356001441b8d97006f1e6c002812125aa570c48b80e305c60b7c1a1833d013e57c4209803681c70014090807706c23cec1ec82ee8177001441b8d97000a1d743a581ab04da02ec33e82710f36190c0668487069620ec0e689ab12ea1bfc37383ff01c636a21a5c3ff11ad02ee00288371b2e00143a581ab0eba0794138883b135625d4136835304ea0df403b82ab06960b8c55980ba869709d4002837d05de0dc41b393f5013102ee1be81e5107626cc4b789ab12ea2544792815f06960a2c423848707fe29ac6ab86ad11c602ec2d7802a86fb0ffc3ef43679e4a079441d89b110f226ac4ba895102be0d2c1458847090e0ffc6ae860525110d4ea728a59142e50a2136c1ab027a0b7c13642e98c56039c2a2869b09860fa47c78809033509b609e8005106e09b41b08d9684db00141368fff05d20ffc1a942af907e2d9c19b82ae86c320cc00292d50f4a59f20f2c3ff094906ae00288370d3a365a04ec78d0a0e1a5c34c9271013a039c499880503ee0794a2c416983561dfa02ec0a70f1a1a140b482a300ba53b410c82ff1e3e047c1c9958b2bbe14f2140c4c105010d6e27290fe86b3) (q (ReplayFast.packedGroup 6 0x742438e99004636bcb398599123e013c2db80bf0dd20b241cc8e22817f386469b87d707665882050c66d0912008a037c80f1e56368c407927713820ec44bb9293171d013e48f804f1a6e345402ac6e907320b22027c91f04fe58844bd89570b7e0eb40908ec4802b1d740088015000a1d7c024c4371b5d00563af8014806f4cc4add40158e96015424380150d3a001400886fd009217540c192d5114218cc07481310492245c03480e3054201bc01b8125137e013c73a80a10246041c05f8d9304fe34aa091c159182d02fe3748487000a203c08380bf04fe0c5c5168da8817f27044bf89bd117e2fb42268203044e2a043be8718814334dc3eb83791e5a041a027ce71000a4b5407486330dfa3a040928a2d06d1012634e801500aa1d2c24380050022048c0508101009e364c7518e7f0dd2166441280bf009204ce37482a4817f01a40538eed121628b427a856b1d4a1e84794404f8246121c0ca8011028201243748667090e00141618011101e0efc4d0843510f209d430f804f151e103454581331b0e3004481837315021f6c2b685730d164c52027c667101e26f44ab86e9086a00441d888571d3100f63748825086a00f413b83ab2b36166c02740a180223ab400880050d3a005402a84870e9639d433380a10093012460b40a1901e27044bb8ec50d525392046c5990a3a03e202ac75f0d3a001400880551ff61d2c050962712f6255c074808d109a10dc09996191b0d01560088ead0d3a0054008874b1cea015405f814b006f03a401b414b80223b14b13807b12f61fbc4ab85bb0c163a6205fc0050d3a004473a8055017e4b54098814b027a368a0a5d2d502621cb4002880f029e1f5c0a540bf80220594b13807b12f61fbc4ab80bf0b75059640787d70582054a02ac01100a9054e0f487ed0fde287c381414fa5aa04c409e414b8fe20b7209ec6e9101e1bfc795897b0fde3cba091c0111d95005634e875f002a00440914101802239d200fc80f137a10d4a64896f0756118c35e92590bae1b5200ac0110ebe1d2c0028015003e0284b138975133210dc22f8d93110a35aa050c4371b45023621b8d7a803f10dc6d5401580221d7c34e8f6d011a1d2c002813d1cea005496a88a101d218cc0988101122e038c03782df114e2e5c1a189990f1e0a9c75282731c8500560088e751eda203c0a0962700f6229c4bd88470fde255c2dd8133002a007c050821f06020e8c40b8c5e82830044762413d80221d7c76541339b263e246bd408d80221d7c34e8123011902fe0998e98811b1a743a58011000a1d7c5b78f6d017e4b5445080e90262040404680228267182c73a40bf817e3a62091ce49091239d2083c80f134225e4a7281071b450236572812318be3ab46d78d3f1c9209d4128808c8247317c6d78d3f02663922011c80f00463cac69b4023901e10f47958da280231bf40088023003204f414d940d027a048cadc413d8246008c41b80050e35048e011801900221bf4091829b281a0aa2091c6fd0022008c00c8005053e009409181412b9604f43068a770fc2059496a413d94a61bf400c829f0106021cab0813d2afa2bcc32183188283558409e93eb2ac204f403b874b09360072091c00500462b4c09195cb0c2e008c0028123004a006400881411412059496a8ad32b960cdc53680830cce07d42438a77104228b414541418046001456981232b960cdc53686670d0a050453b8145830620cc04480d501b2035c043808527ee4ebc0bb948082831a14410883b1356241cab4813115a9048eabc80228243203c98d411d96d2199c5b64107901e108a055c31d19a1008e01181d90155040e20d811d227d02ae3b5802380221bf4011809f800a10b2011c23d0dfa0044011809f020602ac039c1830c5e01cc450825b039a0acc073869b09861642055c1030dfa0044011809f14124b5409883ff06fa35f405586171b2902ae0558a3e8207008c074c18310664b543198141029600ac19884bf0c05037e53e8d94813f4fac94d81e10f3204f2011c02301d2044404f40dd8f3e0b1204fc011004600149578407142602cc04f8023016620ec4d58975080e037407480df255e00144248581281a09d46ad8705090e4a240a2874d17ad037e05992af000a09540088407000a284c4b9809f82be50a4423827524f63282011c023047900762c086430cfa059c27988531166517c38886db0a6a007419140498f1a141c944857b0a762014a2c948704824f62011c3ff0e9601dc07480dd00461d7446b80110b02190c33e83ff04e2027c4d58975009236a4ae0848702ce22cc06f82aa80931604321867d0f1a059c24386ff0dce141c024816927c5008e07483ff0e9609c40088a3f004612d479182871b29008e074874b07fe079404f89ab01ba28fc08384870046160c944402381ba03a403b874b00220ffc0f2809f135625d4081827500460acc3c68d7d020e121c2839289024215ec3ff853a82431e3428392890af611ac3dd8253116d040ea728289151a50a2011c78d03ca027c4d583ff00220bbc3ae8d7d020e121c5168103049e5064011410792ea589c54694b881d322bc06ec0110d3a03749578005035e044409e82750dfa053ca1440dd8d3a004406e834b013e26ac1ff8d7d061217a458c40dd8d3a0c2a059c0050165011624783030a0a0cb417f804480cf) (ReplayFast.packedGroup 6 0x7c4b6839d000e1994131401f806e005400f4037800e199c01b8055000e199c00a8cbc806f0054003808d006e012400383fb115e2ab201bc66b0cd200dc024c5a1183500de4578bce800f20b440a80150092001c1ce896d255e155c0f0940d00b2015c323926f282e1d24a06827512da4abc1828023127e13cc2b58cd11d560a341bd803680b320b442f8743252e06f401140578092001c2ab896d02620784957839d105a205402b805d282e24043a483051cd60c4c74785990c1601642f8405d8c8e012202bd40d04ea155c4b6813103c24abc1ce882d102a00543878305004606f449f926f282e13cc2b5805718ba3a5c73982510c16215c94f920c80af53944bd897512de26643e3846306f6158435f80438c1632f2011c39d09be0ada003c015000e007e2508d94800f20b40248647252e215442987490eb2003c003801f00460fec6d24023803e16c400a86fd00ae017404d80a506ba010c7848d6d29d6008c6af405d9b5a0dec6c485990c1620940648d6d00da0174a758fff0d1e02643d98da90f42353416a8fa480db211c79180991abd01763748015101e01ec4e0843524b25324243832b04ea0b1c16a83970ad61e841ae8f810a6636a41ee83e1232e01d4280947e80af0fec00fc01519ba16c400a86fd18fe10dc00f8cc7013602941ae80431e1232bc6508023908e008a00fc599104a03240998caf108e252404c8ca0800f1d2400f83fb1b4a003c024801f07f61d6400a80551b5a0dec00385f71ffd001e41687590c8e36b494b874905c22154429880f00ba357c0038f2300ae36a202ecdad0dd2203c423822f086a532424382750ad615bc1ae8d6d00ba059a00fc01518fe01243a48015003e0b8465e401f8e92005466e80150092331c0078cbd086e20b4323929710a61d6400a880f14a22934672801f1942001c670894900af1e84036401f886e20943748847003e08ba003c82d0c8e4a5c42987490eb20c0456c85a1000e15fc0e0405587f635f2024c057105a1d6400a808d001e25b4a06828f073a012440a8749009e18c4ac9833100b60fa442988551016147c343952509f21b9c23c84830df23bb402a840517650156a0682750e0225d44cc897b12de00541ce896d009e062402a80730c322f141a08b9280e725b40a3940d0d761ae4124856b09e64eec0048079017208648a180d12929015e00a808d001e0124416875912da50341478275073a20543a4804f0c620cc402d851f028e11dc0cd873103f61b9c77689490e0210d44ba842f13322ffc02b4055880a2e82024c00f105a02341ce896d004218ec248929710aa042a007c05500e6003c95781e10509003e0398015001e02ac1fd80de801f01543ac87490c8e01cc0508015001e1bf414c838d05c2028c1ba83fb231201246ca40a381460de48c4804919a1028e4a0823280931acc35386b12272462c8c3823b27b1003e37e800f009219ac2fb8bca80e720b402a8647252e214c3a48759002a1bf40518073281a02b64b688c7078501ce1c686fd05321c8c581807305ca3cb2039d331133233cc40789a1086a1ba405683fb1b5201cc6d040ad99b201cc66d40a3905a015432380150dfa0284056940d12da231c2be40a1802a2bec67d407381ba04da024c6fd001e199c039827b009101ce0b8827d1031015602a80a10eb201cc1ce80150dfa27144b6940d02ae031203bd13f256e0aec1ef80e1031901ce3a4801500e61f3437e838d0532203c0518077080a0fec1bd8439023a347418340a38f9a1bf41c68299158202d41fe8c7118ee028c63040b5969e2d245aa80a38cce0de43748f2d08690286416863b252e2154046839d016a25b2046c08d080a02761fd8b78811b00545bb8b5a80ef10141fd8b5c80e701cc20283fb16d901ce5a883fd18e901be20283fb1669015613a8015281a1c8a027c04f256e3c3c89f404f87be0f74b788126809309fc638403d8bce0f3a01dc3a5256100b62838677290e197c40088051012466c11483de802b1d7c00a4023901e19b401d401f803e15bc01e4015800a00546cb401d9762199c5cf4015803a001400a80110ebe10dc548401d803a4d7400a80110e96001454893f5156a211c1cc8129162e1ba40028a910dfa2bd441286432af22b9c2cc8133046a0b2433290e72946121c0668aca803b1d7c00a80110e962c5c0028a9127ea2ad400e88a125aa570c1078144803b2bd441286e9160a203c423957915ce1ef4333808c802b0044002801d002a4d74024401d80aa001434e8015004601dc3a5804f0eba00749ae864307460044016806f0cfa033424388a701323b22037cec5101e36bc724803b043e305c07e8c5e805b190c03b935d0cde01bc2c08665005a317a037c66507464d7446c825f03ce57f40e9821908560f4c194931280ab1a7400a935d020100769ae801100de39d43218073003a16042438daf1d8a015444c813c80e739d476286cd027a04c46d781d50272097c62f406fa6ba39d4337866d1c92317c2c0864300ab097c1d380a3013a3c6a011c69d002a1d2c321935d000a004448f804f004639d402a80730cfa0334243806e80e7247c724848900dd015648f8643000a1994337866d1c92160406684871d321664b39802d1802314c02a8c1c805b097c053802d1e36195c10c404f8fc201ca011c077000a39d448f80a11c92)))) (q (q (ReplayFast.packedGroup 6 0xe7440d80111ad2155c006801500230034008800f009225b4002804b00421182008c00f001a0c14008800d000a001c3ac803a8023003c0068305000e0034002803b001e20ccac9896d281a012c42a8853034e0e7440d884100c2004400f83e107ba05840c480c50a3e16a425f847712023bb45ff845108a64b743d14011a81a0184025839d000a206caaa92b70576554414d94a901c2039419f833107d2016c0c396511ff1003e007873f001a001400380110079005600380050e9200ea008c749001f0044006800f255e0762008c00d000a003c957839d12da051c03b882d00ad003e007874f001e0124384800f001a01240118055052a004400a801903b2050c22e853f078608340888005035e007400b4019801a005400c8022802f101c00b401982aa076200ac00f0e9e003c0248709001a00140078055008a05741c6801102da012452a8023052a09d40b788d90e1600640a183c30a7e00743d982a7182e3ce44ce8014803b0a0416d401991b2001402a815d071a05b41ce8737004e339c02e801d00de10ac40882f124aa099477c4017942625240af4011804600340078055073a00143cb849d002e00440ec401780ce003c24e879700460034024804500aa0e7400280170023299c1e186ad006e24940084017893a0154091879704ea04c41ce8005009e1d3c1c6816d02ba005c00e80690cfa065c0d1858128de517c04593bb012e13cc00c85eb005901a6324818500d2099c75680f9167a4532033c00f0f2e008c0068049052a01141ce800502aa0454340804f0e9e2194a37405d804e247c0ae806f003a20442aa8c5e8033009c0ae8019298e0c9202cc0b302bd0156148940c808b1d4c007c00d000a003c0224049a81a0032022c007007b335c2038eba804725b4006400f8eb20034007935d000e07843b2882d073a001440d803d12da155c098940d004606f449f929710a6505c23b84f3008a02dc4a3810505760cfc02480b10f123a847448af900a90116006800f000a20b401e940d004605fc9ae855710360e744b681bd252e505c49f847709e6240442a8131000e07843b28045285a11ac3c4832d15b22a947508e8900ab4aa4732403d813e003e0028007001e00ee0c58cd5080a2ed2007c005105a003a01bd555256e1092010c6f3106611b4498802a803f20cc01d40159a7a316c2aa8e46801b00344b58757002a001c58440158eae00340038eba80273cd476740118a060082006c7530ebe001c82d8d9c800f00340088007165d003600686fd0026016400a81e3060900560068059002a25b40a18151025d00560068013002a030c00f4015806e003402c8013000e206c00a86fd118e00f40a881550dfa1d8413786fd095e19cc2c6864310c60154a0586da80ab190c4954049873a4a14011401796b2005c5ec401d880a2e7a00cc05502ba1f1200bccc5038632ea009c00d103601b44b6940d051e004c19880590aae060ca5581db060a13244e8901d2959004e0098745002d004e006806d281a09d44b68131000e004400992af0aae05540348019003a3b24679843b18bd00862d6871d0cee4f6432d401d8df21ca200cc06904ea0062009c00d00da503413a896d02620e7400380150022013c400802119ce0124060801d123e004c202815a8093004400a8007001a25b40988ce7030a1924a06839d009e200414782750e6e0c7c024948f085659c4aaa835725ba034c44d88ef0cc501260088007002a339c00e8019923e092c00c4021802a0034036940d073a25b414780170f2a001c008941f0292008402e804900ce101421d8b4480cf10ec5ec405d982e19d4033404999ce012413a805c80df10145c84027804e31a2036c00d00b2005401b86fd0159017621a86e9080a2eea009c4350fe61ba4009401d880a007202cc007002a004402bcce7080a2f1a024c40504b1009e2028b62802f00340038015004e012400b940d12da012c02b839d1036147c6b4835080af1bf414d405599c610145e140498306155c2d482bf0609005e013800d002a01244b6805500c2005a02ac06100b50126013800d073a001c00a86fd007a0d4401b828300960fb458a4027801a001c00a86fd004e50344b68147009604bc3b04027801a01244b6940d051e007c0138143025d009e00f800d12da0e7400a8027106225b41ce8205002d012600a86fd006e00f4025829a807b25b40064037a81a0032013c8310205007e00a800706a10066407843513821fcc37492931cd20b042de40138cb217c4734400d800e00544b54007800e00349ae882d00264a5c42a91ce8027191c006c00701ae0354012882d002a1bf4006839d2976004c0d385ef08a60f7a009d579004a0064a06829b12da05841ce80d5019602240418087010a20b440a826b157256040d095192a064a5c3a180130f9e55443c1914307c2031c01e4013905a009a006c82d1c82004c37e8015000e04fc065801925ba03540418025010a007c0b1826b02fa01bc00682d51e91007eabc80068027001c00a8a3107fa2782003c82d1c82001a007c39d009e25b2003c759006e007ca06827512da012c1ce8007105a205400a800f255e155c0a18a6112e616b409781fb0026353455e400f806e007c007839d000e20b440a80150092015428f890108ee3bb471b4055880a02ea024c9731146147c2818080806f) (q (ReplayFast.packedGroup 6 0x37c46f78489027902460468007011d0166003866500b6253412f8058811f10bc21d8db7254a3042046c3fb000e354a027c04f02aa537a045c365010e104c4284085865e09e2041c083010a2a5400283ef14a102161f38083800e2a9a02ec0f10a26017404940819d3a246203fc749281501f6244822e80f7167c21840798ade329203bc029170d002e005800516b501d6b4c95a118ad01ce69d8855108501be50588552b2501b600384ba80c7001c76d4061a976293a02cc861034e014e322935d15c6085436f4041812a3392007c63b0c7a003a01ec0071bf500ee0038405190900a600383fd080a354c0028c94801f01646cb400b9b2e1d7c04e8b4a801300a40058009008242e48ce803b1f2600f4969806d0f0a47740078060807b00a402090b9001600ec7c9800922aa06c4030814d028e00f45a68f1100a60d1a01dc029008242e4005800926a61db48aa834700762d340a68061801600240148041217246740318f9326a61db40309155068e42f45e68b4d04a2050c644806f03e2006c061919480df445cab29387265a46f2031c00b001200a402090b9233a018c8ee806d1e21018e0148041217204c4005800906e2018c12492d3283a0d1c85e91170f522f345a692e108ca055493e8915190a220c45c866f10ce080a031c063001600240148041217246741d4915500e601d403788371e0204640e9942f2ac901d6813801b071a53641879565011d01be02080292172002c1d48009233a4554039902710ce220c482806f068e1032037d0b90016409ca17956500de023c49c830f232a4f92039d3190a36463c18783870eed01b607a834925a6507485e8b1b222d01860058060801f0534107803d00da0e340078efb10c20cd4266406d8faa3872029d3bf031e24e400d40418016002403680290016002402993530eda042402092dd029a01cc8ce9155217a0b1c111918f2a5a4c6426e84e9112a46f4813920123f6484c199807f01da0ce2039c109080e00248a2845b0e92450470d84dd112a459c389917480a71014014800b001234a4039845b1e1a050c03a92d3029a116c03a938f00a601e47c082d500ee45e203cc2c7059e3de403bd3470fba194c00c86c880a7116c03a810d00a60b1c1678f791ee24c6444a80771ea9014e22d8075021a0fbc20291af1f0243ec84b80f700a601f411592e125ea225491391b480ef08ac03e83ef080a0d541678fa51ed63e8c2a3811b01e24bba03ad141059e3dd2039d19d059e3e4a037c00b02324514ab24029801618b493d94b3009600a415a83272ab21d3c1c640298016002401491dd232e0f0464a800b001252cc036c35700c34d4c788402980160024a5984591e22467496982cb068e3252005c061089e3b6ca5980091d3a49ec023802902860e7ca709299009609d44469103036e1d243ac8357089e080400593cd06c60d641f78d091bf2374c6088dc506ee204479b855480170804a4d800b07de00b66fc8df10f4237d2014cedb089e52cc0308143073e538494c813124f6012c13a888d22062f6c49d8cbd19ce2044337806d19ca00b402b82f10e923374014806719c100b63378811089e03841b2836d121a075c016894901f204ec66381a719a100b6408861303ee541c66b802d195d01b6881875919cd01a61e2817480cf1d4c05840619d3a113c76d927b008e52cc025839f00124b7400f93c102560d5c5ad404782d6005a005d1b5058e464c005835f05cd002e8da82cb23ed0026030800928ce0ae415e836b008e55740058ce6808f0024a338529257218b485c80692d12477415e91bd00ce0c548138047026901a6294803d1e660024a3392b90c5a42e44d6906d05720344033833b276a0bdc1de40678f5631a2004c9ad057a519c0308529257218b4033806905a201b43a2800880db14a48c781cb22890026a3380610a524ae431682b900120dac7c9914500163244aae83772c2d01a6a338529257218b48ee82f52289019ea3380610a524ae431682d723ba101c8a240618e920af202fccbd044a374a02ec31b09ed016e02e800500b60f9c06f405d80b60fbc055405b800e374c3338de880531bb40144059800a00f202bc39f03fd005e1cf8016803b007404840558bb21cf4496895d0c41013e0aa917d038101267cd85db1ed101168d485db212500ee01d8195007b001c38a403b8492065400381b5035200f496e8041025a00ec833403d833a001c0ca80cf021200f401d81f8807b0654003819d036a06a485e93bf20cd00ee31880378322063c06793fe805b12240a94027800e0bd2011c0231cee250a012c04727aa0a6a011c5410a2249a2010c3c921621764854401b81c2006a00fc17924890076458805e8037033c1c94019866a0e3200bc1ff06be18b2007c52101c2003a00ac8610da5004640788111969003e0868392801b156c3dd4007801e00440068007111a52aa003c011001a4abc00794bb000a001c00b935d002a227cace8ab107962cbc00c8a67003606bc02c860d080e28e200cc4071475005e007800d000a001c00b80190e7e005200cc749002f003c06c80d50d460034446800501ae022404282bb1e42198a00aca41080e2c42008c011002a1cfc1ce8005001e035c06a8025057622341f14015801e1c6c3a98011801e001c4fd83fd080a29fc0028a40801f004439f800f001a) (ReplayFast.packedGroup 6 0x16c000908f006600fca599043210600545ad8c951942331c65e83c70c16166485e81c91eca00c402189690bc9010e217868b0d1201f423282b112360d3c4b78a9b00ed00fe03680330002009c8418005002a00e45ad804f038e00240218cc68067001400a801919a100060008005002a00e45ad8019049200fc01980418c12073c0a6804119a100ce019806c808300141288bda807f005464a4001800a005464a806d000200ce002801500722d6c3238346800301b40008005002a00e45ad804f004e006400e803f00da001400c801500722d6c027801d122e3bc44f985db198d00766438c890c163212000c06d000a005401c8b5b004e00640a68f3329c2200c0008609252e07ac0e781d109d21d4c42a825d09ba09e40c0803d01b600cc00e8cc68003001400a8c950032009c002801500722d6c0a68041022e53841d0880903e60ea41a383c5007e07247bd8001040e0844046400180022274800404180da191c8334039802a0014017c3f1192900ae033806c800701b422794b302a24a940f7839f24f61d6400c882b2ade169c3a988530afa09e4050809f00060152013c007000a0244036875300da1d64221927b0c5a09d417880b10e9200540028035004b335c0548ce0804701b4a59927b29765a2c08f804b00560e7c41e809e803301b4430809d0032110c3a980230c5a52cc02580850ce603fa011c005000e024400cc06d009a397c40181a710c200643398053038a0ee200cc06d009a1d643a98023004a01b40d38645000e02740028019050607f40258278803301b40d38861000a19cc029826104b60224003809d1cbe20a415e803d014603fc28487b300320cbc1b7402580da008c02687531cbe200ca7088010c8a001c04e81a710c219cc029825b04c24acc330865b29e21b2c34b81d103d60bb4073862d05fa09e2011c06d009a1d4c3ac8007013a397c414880329c21ffc322804f034e21843528029089e3a7410093cd081e4a8403d804b0ce602640298085038a491401386db0cae1e1c03687530096021400282bd002a252401a802f090e13cc03f8467118e00941878041008a008c8f991d721be01a481d402380463d5c01c805c808b005486c91ed23a201a481a4041a35a3e1401191b0805f001415e82750082469c2678531005d0106002893b19ae017c5ed866f24ed00be8d591b12012150c0174035800a010466e402fa35a3e14289802f1651009e0368007089e013472f8803013a1d4c950804b10c219cc04c808503fe0d14a7081a7000a014c0e2864500f6103c100875910524f3401482bd032a09d4352856b09aa13842c083110d96547400a80090166009c01a8049008a468c7be9091234e400c040855101d608c403a4045802a0184022909d238201947c340619e9e3f2c07a80f28093008468f8cc0808b00543d6817511be01cc4408866806b00548f190c923864694034902a804f01b400286a5009a06543228007013a397c41482bd005208043ac93cd089e103c0d3807b0ea64a8402588610ce602640428053038a200c26a94e10b020c4436580150166002401380351f163e747c194b11f4d00d600a8005075200d4035887f1106222c482895d015a02940558fd3004203bc1bc80930912335a013c015004e012401a806b10fa220c46d895d015600842ed80451f9a1eb484f4049802a01247b48f7f078a321a026c06d000e02740d38005009a51542278e9d2966549c3208061003f0e7c00f404d800e01b404e81a7000a020c0538037809a00dc28c8198814f515c053404d809a54a409640a78c820014004878526a6044a04ec06d10c219042664095800a31aa047c18f28ae0e841dd408d8cc219742af8ef120e101eea5980050eda0e7c46692d329e20232039cf67078a3df2037c75f00d901860958082806706fc07092a2800719dca5d81ed03de00ac24793b3000611aa00bc06d012a189c003882b009e01cc03d84cf00dd000e17e80e5073e2b6400b93b5051e0a4413a879b067e000c21585270a5a027400789cb10ca0e7ca5d802b0b5a196c43580330dce0ee4098805b000a018400a894917a602bc6644061873e10ac0eb8005002a2524008813b17b5000ea5d839f0d0a029c001821b168215ec2c28061011e039c1fb835f2b55023e0ef95d308261c1a036c015011e0014036405d8a820172004c005001100a6002802880170f9c00540ad802a02b2059c00519c9021e0438358810346cc2f085d9212d015600b8080804f009c02a40ad804e1032055c0270c4102960138622811f009c6734025811e0092051c08f08ad028604781fa813f023c480409d811e164a04dc08f0ab10266047885c812f005463c8b5a812b1d7c031400f801e535a048c0152171002e00a83f10015023e40a881b00d90236543968a810f021c0449402810700545ad407d81060b3203bc083163901d60418d4e80b3099c095403d8a6e0a3c910402d840202f2014c44f1d3a011a00ac3ef002a101c01e4015802a001c3ac8df8802b001c3a98def005a001c0468029170e1d246f8804f1ba6204404780591b8a01d44898d091332266c00a832b00b6380a016c007011a1efc0148b870e9201646e28aa90f3e00b45ea82ad100e0f0c1dc4059800e01dc003808d0ea6143c027874900b2024404a81312542374c6f88def00fa36da04ac0071ba6))) (q (ReplayFast.packedGroup 4 0x113ca59801100f61d64004800d0b2a003c00e800b254a2654018401180da00540028647005e2d6a006c001089e52cc93d8e9d002a001403d800d16b6007ca93812a801b01b400a800500021d646728019089e52cc004807b24f6012c0148275005a080474e888d009e1d249528143279a004413481d309ba00343a98cc1196a182c664400d800a005402d801b001a0d8c0fb8087142602541bc8021002601e465f401b800a24ec679401180da00043a4844f002a001493d8275073e0384ae982f10056082c01a84930049003600a8ce0800301b400a80270032001400080330c8e00340088245046e2b7c66840118002064c9f29326801b13bc03680330c8e000400880fb29e2003426683b710aa202432e401180da00cc3238001003206e411b810f03fa09a41d094e0801b01b4019804f002a00143a980110ad600643ac8647016600dc02d800129e25a2cab382132d0a075407d80e10036067c0a68151001a00fc01e878d0f3600d45099572807b001414d803d067e2f54186403f833e14b4293865e806f1d24036403380020054013800516b6515c01b808e806313bc0e9400180da00043a48050800301b4002801500722d6c0138001006600c41248005002a00e45ad8019008100ce32390bc806301b40028027007200545ad804f0032) (q (ReplayFast.packedGroup 3 0x16c00483bd04ea1d4c3a4800b800a084c6508cd719ba10bc2e2400380da000400b801500320014a5986310012000c9528b5b012e18641f8803a800701b40008631073e52cc00a8019000a002c0018b5b042e0162001c06d000252cc00587490eb200143a9959324f6012ca5d839f1056005401381950286000c0688e9d00e2015c011802b0ef609e404d8035061e47f47ca902924121454104400380da1d243ac800524f6006400a8027008e000cb45862d1e9a00ac3d9803505f5000e03694b30002002c31894bb073e080404580030855002e0368631105600143b684dd2c2500060368015003200140008e9d0402) (ReplayFast.packedGroup 2 0x6f00c6001c0368009002a0014000803916b6000c1098019002e016c3a987490016053464a8ca1197a335c66e834d104e0e6cacd85b3045d002e0368001002a1d243a980030032005c02d83bd04ea002a004c06d002a0014000803916b618d40018019002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40106 : (runProg 6 (evenMask 217) (s40106,get4 s40106 0) p40106).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h63 h64 h81 h94 h96 h100 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s40106 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u121 Z2956 121),Z6962,(R u1 Z4 1)⟩,⟨Z677,Z4044,Z7778,Z677⟩,⟨(R u28 Z1408 28),Z4950,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2238,Z5544,Z2238,Z2238⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3353,Z7191,(R u7 (R u1 Z207 1) 7)⟩,⟨Z885,Z4294,Z885,Z885⟩,⟨(R u65 Z1703 65),Z5088,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2391 126),(R (R Z5801 u63 63) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u71 Z362 71),Z3570,Z7336,(R u71 Z362 71)⟩,⟨Z1058,Z4666,Z1058,Z1058⟩,⟨Z1900,Z5213,Z1900,Z1900⟩,⟨(R (R Z2582 u52 52) u54 54),Z6079,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩,⟨⟨Z526,Z3801,Z7508,Z526⟩,⟨Z1212,Z4806,Z1212,Z1212⟩,⟨(R u100 Z2067 100),Z5385,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R Z2767 u125 125),Z6814,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z3021 57),Z6988,(R u65 Z25 65)⟩,⟨(R u7 Z707 7),Z4107,Z7812,(R u7 Z707 7)⟩,⟨Z1487,Z5002,Z1487,Z1487⟩,⟨(R Z2267 u36 36),(R (R Z5583 u63 63) u127 127),(R Z2267 u36 36),(R Z2267 u36 36)⟩⟩,⟨⟨Z290,Z3422,Z7233,Z290⟩,⟨Z917,Z4362,Z917,Z917⟩,⟨(R u100 Z1752 100),(R (R Z5114 u63 63) u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u109 Z2440 109),(R (R Z5842 u63 63) u127 127),(R u109 Z2440 109),(R u109 Z2440 109)⟩⟩,⟨⟨(R u65 Z421 65),Z3632,Z7377,(R u65 Z421 65)⟩,⟨(R Z1100 u54 54),Z4716,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R Z1949 u54 54),Z5275,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u116 Z2644 116),Z6214,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u28 Z554 28),Z3833,Z7604,(R u28 Z554 28)⟩,⟨(R u121 Z1271 121),(R (R Z4867 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5409,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z2826,Z6870,Z2826,Z2826⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u116 Z3114 116),Z7042,(R u65 Z63 65)⟩,⟨(R u71 Z746 71),Z4168,Z7847,(R u71 Z746 71)⟩,⟨(R u62 Z1520 62),Z5038,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u100 Z2285 100),(R (R Z5746 u63 63) u127 127),(R u100 Z2285 100),(R u100 Z2285 100)⟩⟩,⟨⟨(R u7 Z312 7),Z3458,Z7264,(R u7 Z312 7)⟩,⟨(R Z969 u81 81),Z4531,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u100 Z1794 100),Z5159,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2482,Z5866,Z2482,Z2482⟩⟩,⟨⟨Z467,Z3677,Z7419,Z467⟩,⟨(R Z1127 u94 94),Z4745,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1981 7),Z5316,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z2696 116),Z6639,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z579,Z3876,Z7660,Z579⟩,⟨(R u28 Z1346 28),(R (R Z4900 u63 63) u127 127),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2161,Z5459,Z2161,Z2161⟩,⟨Z2888,Z6897,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u126 Z3302 126),Z7137,(R u71 (R u65 Z127 65) 71)⟩,⟨Z802,Z4243,Z802,Z802⟩,⟨(R u32 (R u28 Z1618 28) 32),Z5057,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨(R (R u109 Z2346 109) u125 125),Z5776,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z3522,Z7287,(R u71 Z330 71)⟩,⟨Z1002,Z4579,Z1002,Z1002⟩,⟨(R u116 (R u100 Z1856 100) 116),(R (R Z5189 u63 63) u127 127),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2504,Z6029,Z2504,Z2504⟩⟩,⟨⟨Z488,Z3750,Z7465,Z488⟩,⟨(R u71 Z1165 71),Z4778,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),Z5363,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 Z2714 116),Z6744,(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨(R u109 Z629 109),Z3980,Z7704,(R u109 Z629 109)⟩,⟨(R Z1391 u92 92),Z4923,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2207,Z5488,Z2207,Z2207⟩,⟨Z2928,Z6926,Z2928,Z2928⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u121 Z2963 121),Z6970,(R u1 Z12 1)⟩,⟨Z683,Z4058,Z7786,Z683⟩,⟨(R u32 (R u28 Z1413 28) 32),Z4956,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2242,(R (R Z5550 u63 63) u127 127),Z2242,Z2242⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3372,Z7198,(R u71 (R u65 Z233 65) 71)⟩,⟨Z903,Z4302,Z903,Z903⟩,⟨Z1729,Z5095,Z1729,Z1729⟩,⟨Z2406,(R (R Z5806 u63 63) u127 127),Z2406,Z2406⟩⟩,⟨⟨(R u71 Z366 71),Z3593,Z7340,(R u71 Z366 71)⟩,⟨Z1073,Z4679,Z1073,Z1073⟩,⟨(R u109 Z1908 109),(R (R Z5221 u63 63) u127 127),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u116 Z2599 116),Z6102,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z538,Z3808,Z7518,Z538⟩,⟨Z1227,Z4824,Z1227,Z1227⟩,⟨Z2071,(R (R Z5389 u63 63) u127 127),Z2071,Z2071⟩,⟨(R u126 Z2800 126),Z6823,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z3046 121),Z7008,(R u65 Z32 65)⟩,⟨(R u7 Z716 7),(R (R Z4118 u63 63) u127 127),Z7822,(R u7 Z716 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5011 u63 63) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2272,Z5712,Z2272,Z2272⟩⟩,⟨⟨Z294,Z3428,Z7241,Z294⟩,⟨Z938,(R (R Z4368 u63 63) u127 127),Z938,Z938⟩,⟨Z1756,Z5144,Z1756,Z1756⟩,⟨Z2456,Z5850,Z2456,Z2456⟩⟩,⟨⟨(R u65 Z428 65),Z3644,Z7382,(R u65 Z428 65)⟩,⟨Z1105,Z4723,Z1105,Z1105⟩,⟨Z1957,Z5292,Z1957,Z1957⟩,⟨(R u116 Z2648 116),Z6334,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u28 Z558 28),Z3858,Z7614,(R u28 Z558 28)⟩,⟨Z1288,Z4874,Z1288,Z1288⟩,⟨(R u121 Z2123 121),(R (R Z5414 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2849 u63 63),Z6884,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u62 Z3182 62),Z7052,(R u65 Z68 65)⟩,⟨Z758,Z4182,Z758,Z758⟩,⟨Z1590,Z5044,Z1590,Z1590⟩,⟨Z2291,(R (R Z5752 u63 63) u127 127),Z2291,Z2291⟩⟩,⟨⟨(R u7 Z317 7),Z3489,Z7269,(R u7 Z317 7)⟩,⟨Z973,Z4543,Z973,Z973⟩,⟨Z1805,Z5172,Z1805,Z1805⟩,⟨Z2488,(R (R Z5871 u63 63) u127 127),Z2488,Z2488⟩⟩,⟨⟨Z476,Z3691,Z7437,Z476⟩,⟨(R u7 Z1135 7),Z4751,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z5321,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6715,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨Z590,Z3881,Z7672,Z590⟩,⟨(R u28 Z1351 28),Z4904,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2177,Z5466,Z2177,Z2177⟩,⟨(R u116 Z2905 116),Z6906,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3318,Z7144,(R Z164 u36 36)⟩,⟨(R Z808 u96 96),Z4254,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u1 Z1663 1),Z5071,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2362 62),Z5781,(R u62 Z2362 62),(R u62 Z2362 62)⟩⟩,⟨⟨Z334,Z3528,Z7296,Z334⟩,⟨(R u116 Z1009 116),(R (R Z4586 u63 63) u127 127),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5193,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u57 Z2509 57),Z6039,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z493,Z3758,Z7473,Z493⟩,⟨(R u71 Z1172 71),Z4789,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2024,Z5369,Z2024,Z2024⟩,⟨(R Z2741 u54 54),Z6757,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z637,Z3990,Z7715,Z637⟩,⟨(R u28 Z1396 28),Z4931,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2220,(R (R Z5493 u63 63) u127 127),Z2220,Z2220⟩,⟨(R u57 Z2940 57),Z6934,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u62 (R u57 Z2971 57) 62),Z6977,(R u1 Z16 1)⟩,⟨Z693,Z4080,Z7791,Z693⟩,⟨Z1455,(R (R Z4965 u63 63) u127 127),Z1455,Z1455⟩,⟨Z2248,(R (R Z5571 u63 63) u127 127),Z2248,Z2248⟩⟩,⟨⟨Z269,Z3382,Z7219,Z269⟩,⟨Z908,Z4308,Z908,Z908⟩,⟨(R u100 Z1740 100),Z5099,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2426 u63 63),Z5812,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u71 Z370 71),Z3613,Z7349,(R u71 Z370 71)⟩,⟨Z1077,Z4688,Z1077,Z1077⟩,⟨Z1925,Z5230,Z1925,Z1925⟩,⟨Z2629,Z6134,Z2629,Z2629⟩⟩,⟨⟨Z544,Z3822,Z7538,Z544⟩,⟨(R Z1232 u96 96),Z4857,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u100 Z2075 100),Z5400,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u126 Z2809 126),Z6835,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z3059 121),Z7023,(R u1 Z37 1)⟩,⟨(R u7 Z723 7),Z4128,Z7829,(R u7 Z723 7)⟩,⟨(R u62 Z1507 62),Z5017,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u100 Z2276 100),Z5720,(R u100 Z2276 100),(R u100 Z2276 100)⟩⟩,⟨⟨Z298,Z3446,Z7245,Z298⟩,⟨Z943,Z4408,Z943,Z943⟩,⟨Z1765,Z5148,Z1765,Z1765⟩,⟨Z2465,(R (R Z5856 u63 63) u127 127),Z2465,Z2465⟩⟩,⟨⟨Z440,Z3651,Z7391,Z440⟩,⟨Z1112,Z4733,Z1112,Z1112⟩,⟨Z1969,Z5301,Z1969,Z1969⟩,⟨Z2655,Z6430,Z2655,Z2655⟩⟩,⟨⟨(R u28 Z563 28),Z3862,Z7626,(R u28 Z563 28)⟩,⟨(R u28 Z1302 28),Z4887,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2136,Z5421,Z2136,Z2136⟩,⟨Z2864,Z6888,Z2864,Z2864⟩⟩⟩,⟨⟨⟨Z88,(R u126 Z3200 126),Z7069,Z88⟩,⟨(R u32 Z774 32),(R (R Z4187 u63 63) u127 127),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R (R Z1602 u96 96) u127 127),Z5048,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u109 Z2330 109),(R (R Z5760 u63 63) u127 127),(R u109 Z2330 109),(R u109 Z2330 109)⟩⟩,⟨⟨(R u71 Z321 71),Z3501,Z7274,(R u71 Z321 71)⟩,⟨(R u28 Z981 28),Z4563,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u100 Z1848 100),(R (R Z5177 u63 63) u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2493,Z5958,Z2493,Z2493⟩⟩,⟨⟨Z480,Z3708,Z7443,Z480⟩,⟨(R u7 Z1143 7),Z4761,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),Z5325,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 Z2705 116),Z6725,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R Z596 u92 92),Z3935,Z7677,(R Z596 u92 92)⟩,⟨Z1381,Z4911,Z1381,Z1381⟩,⟨Z2187,Z5471,Z2187,Z2187⟩,⟨Z2912,Z6912,Z2912,Z2912⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3326,Z7167,(R u100 Z183 100)⟩,⟨(R u1 Z817 1),Z4275,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1675 1),Z5078,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 Z2368 62),Z5786,(R u62 Z2368 62),(R u62 Z2368 62)⟩⟩,⟨⟨(R u7 Z338 7),Z3534,Z7304,(R u7 Z338 7)⟩,⟨Z1023,Z4596,Z1023,Z1023⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5201,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u121 Z2538 121),Z6047,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z506,Z3763,Z7480,Z506⟩,⟨Z1182,Z4794,Z1182,Z1182⟩,⟨Z2046,Z5375,Z2046,Z2046⟩,⟨Z2749,Z6775,Z2749,Z2749⟩⟩,⟨⟨Z646,Z4014,Z7724,Z646⟩,⟨(R u32 (R u28 Z1400 28) 32),Z4937,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2226,(R (R Z5502 u63 63) u127 127),Z2226,Z2226⟩,⟨(R u57 Z2944 57),Z6940,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u126 (R u121 Z2997 121) 126),Z6983,(R u65 Z20 65)⟩,⟨(R Z702 u94 94),Z4096,Z7804,(R Z702 u94 94)⟩,⟨Z1470,Z4973,Z1470,Z1470⟩,⟨Z2255,Z5579,Z2255,Z2255⟩⟩,⟨⟨Z286,Z3388,Z7224,Z286⟩,⟨(R Z912 u81 81),Z4332,(R Z912 u81 81),(R Z912 u81 81)⟩,⟨Z1746,Z5108,Z1746,Z1746⟩,⟨(R u109 Z2431 109),(R (R Z5816 u63 63) u127 127),(R u109 Z2431 109),(R u109 Z2431 109)⟩⟩,⟨⟨(R u1 Z392 1),Z3617,Z7367,(R u1 Z392 1)⟩,⟨Z1082,(R (R Z4706 u63 63) u127 127),Z1082,Z1082⟩,⟨Z1937,Z5258,Z1937,Z1937⟩,⟨(R Z2637 u52 52),Z6151,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u28 Z549 28),Z3827,Z7598,(R u28 Z549 28)⟩,⟨(R u57 Z1242 57),Z4862,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),Z5404,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2816 126),Z6858,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u28 Z3081 28),Z7028,(R u1 Z42 1)⟩,⟨(R u71 Z739 71),Z4152,Z7836,(R u71 Z739 71)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5022,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2281,Z5741,Z2281,Z2281⟩⟩,⟨⟨(R u7 Z306 7),Z3452,Z7259,(R u7 Z306 7)⟩,⟨(R Z964 u81 81),(R (R Z4419 u63 63) u127 127),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R Z1790 u36 36),Z5154,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2475 u64 64),(R (R Z5861 u63 63) u127 127),(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨Z459,Z3666,Z7400,Z459⟩,⟨Z1121,Z4737,Z1121,Z1121⟩,⟨Z1974,(R (R Z5306 u63 63) u127 127),Z1974,Z1974⟩,⟨Z2659,Z6529,Z2659,Z2659⟩⟩,⟨⟨Z573,Z3868,Z7637,Z573⟩,⟨(R (R Z1337 u92 92) u94 94),Z4894,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2151,Z5454,Z2151,Z2151⟩,⟨(R Z2875 u127 127),Z6893,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u126 Z3205 126),Z7077,(R u7 (R u1 Z101 1) 7)⟩,⟨Z788,Z4215,Z788,Z788⟩,⟨(R u32 (R u28 Z1611 28) 32),(R (R Z5053 u63 63) u127 127),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u109 Z2339 109),Z5771,(R u109 Z2339 109),(R u109 Z2339 109)⟩⟩,⟨⟨(R u71 Z326 71),Z3509,Z7282,(R u71 Z326 71)⟩,⟨(R Z993 u52 52),Z4570,(R Z993 u52 52),(R Z993 u52 52)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5183,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2500,Z5994,Z2500,Z2500⟩⟩,⟨⟨Z484,Z3715,Z7460,Z484⟩,⟨(R u7 Z1149 7),Z4766,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),Z5334,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6731,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨Z620,Z3959,Z7697,Z620⟩,⟨Z1387,Z4919,Z1387,Z1387⟩,⟨Z2194,Z5476,Z2194,Z2194⟩,⟨(R u116 Z2921 116),Z6919,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩⟩,⟨⟨⟨Z188,Z3335,Z7183,Z188⟩,⟨Z875,Z4286,Z875,Z875⟩,⟨(R u65 Z1695 65),Z5084,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z5797,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩⟩,⟨⟨(R u7 Z342 7),Z3551,Z7326,(R u7 Z342 7)⟩,⟨Z1046,(R (R Z4619 u63 63) u127 127),Z1046,Z1046⟩,⟨Z1894,Z5206,Z1894,Z1894⟩,⟨(R u121 Z2550 121),Z6059,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z518,Z3780,Z7497,Z518⟩,⟨(R u32 Z1197 32),(R (R Z4798 u63 63) u127 127),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2055 u36 36),Z5379,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2758,Z6802,Z2758,Z2758⟩⟩,⟨⟨Z657,Z4027,Z7771,Z657⟩,⟨(R u28 Z1404 28),Z4945,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2234,(R (R Z5507 u63 63) u127 127),Z2234,Z2234⟩,⟨(R u121 Z2949 121),Z6947,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z2957 121),Z6963,(R u1 Z5 1)⟩,⟨Z678,(R (R Z4046 u63 63) u127 127),Z7779,Z678⟩,⟨(R u28 Z1410 28),(R (R Z4951 u63 63) u127 127),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2239,Z5545,Z2239,Z2239⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3355,Z7193,(R u71 (R u65 Z221 65) 71)⟩,⟨Z887,Z4296,Z887,Z887⟩,⟨(R u65 Z1704 65),Z5091,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2393 126),Z5802,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u71 Z363 71),Z3583,Z7337,(R u71 Z363 71)⟩,⟨Z1064,Z4667,Z1064,Z1064⟩,⟨(R u109 Z1902 109),Z5215,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R Z2585 u54 54),Z6082,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z529,Z3803,Z7509,Z529⟩,⟨Z1220,Z4807,Z1220,Z1220⟩,⟨(R u100 Z2068 100),Z5386,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R Z2769 u125 125),Z6815,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z3022 57),Z7001,(R u65 Z27 65)⟩,⟨(R u7 Z710 7),Z4111,Z7814,(R u7 Z710 7)⟩,⟨Z1490,Z5005,Z1490,Z1490⟩,⟨(R Z2268 u36 36),(R (R Z5586 u63 63) u127 127),(R Z2268 u36 36),(R Z2268 u36 36)⟩⟩,⟨⟨Z291,Z3424,Z7237,Z291⟩,⟨Z924,Z4364,Z924,Z924⟩,⟨(R u100 Z1753 100),Z5138,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2452 u127 127),Z5845,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u65 Z422 65),Z3635,Z7378,(R u65 Z422 65)⟩,⟨(R Z1101 u54 54),(R (R Z4718 u63 63) u127 127),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R Z1950 u54 54),(R (R Z5276 u63 63) u127 127),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u116 Z2645 116),Z6247,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z555,Z3835,Z7605,Z555⟩,⟨(R u121 Z1274 121),Z4869,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2117 121),Z5410,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2832,Z6874,Z2832,Z2832⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3120 u92 92),Z7044,(R u65 Z64 65)⟩,⟨(R u71 Z748 71),Z4172,Z7850,(R u71 Z748 71)⟩,⟨Z1553,Z5039,Z1553,Z1553⟩,⟨(R u100 Z2286 100),Z5748,(R u100 Z2286 100),(R u100 Z2286 100)⟩⟩,⟨⟨(R u7 Z314 7),Z3470,Z7265,(R u7 Z314 7)⟩,⟨Z970,Z4532,Z970,Z970⟩,⟨(R u100 Z1796 100),Z5161,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2485,(R (R Z5867 u63 63) u127 127),Z2485,Z2485⟩⟩,⟨⟨Z469,Z3679,Z7428,Z469⟩,⟨(R Z1128 u94 94),Z4747,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1984 7),Z5317,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 Z2697 116),Z6659,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z581,Z3877,Z7664,Z581⟩,⟨(R u28 Z1347 28),Z4901,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2162,Z5462,Z2162,Z2162⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6898,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩⟩,⟨⟨⟨Z141,(R u126 Z3304 126),Z7139,Z141⟩,⟨(R Z805 u96 96),Z4247,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5058,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R (R u109 Z2347 109) u125 125),Z5777,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z3524,Z7289,(R u71 Z331 71)⟩,⟨(R u116 Z1003 116),Z4582,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R u100 Z1857 100),Z5190,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2505,Z6030,Z2505,Z2505⟩⟩,⟨⟨Z490,Z3754,Z7467,Z490⟩,⟨(R u71 Z1167 71),Z4782,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),Z5364,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2719,Z6749,Z2719,Z2719⟩⟩,⟨⟨Z631,Z3983,Z7709,Z631⟩,⟨(R Z1392 u92 92),Z4926,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2210,Z5489,Z2210,Z2210⟩,⟨(R u57 Z2933 57),Z6927,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R u121 Z2964 121) u125 125),Z6974,(R u1 Z13 1)⟩,⟨Z685,Z4062,Z7787,Z685⟩,⟨(R u28 Z1414 28),Z4959,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2243,Z5557,Z2243,Z2243⟩⟩,⟨⟨Z247,Z3373,Z7199,Z247⟩,⟨Z904,Z4305,Z904,Z904⟩,⟨(R Z1734 u36 36),Z5096,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2408,Z5807,Z2408,Z2408⟩⟩,⟨⟨(R u71 Z367 71),Z3594,Z7342,(R u71 Z367 71)⟩,⟨(R Z1074 u81 81),Z4683,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u109 Z1914 109),Z5224,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u116 Z2602 116),Z6111,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z540,Z3809,Z7519,Z540⟩,⟨(R Z1229 u96 96),(R (R Z4825 u63 63) u127 127),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2072,Z5397,Z2072,Z2072⟩,⟨(R u126 Z2803 126),Z6826,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u121 Z3047 121),Z7013,(R (R u65 Z34 65) u81 81)⟩,⟨(R u7 Z719 7),(R (R Z4119 u63 63) u127 127),Z7823,(R u7 Z719 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5014,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u100 Z2273 100),Z5713,(R u100 Z2273 100),(R u100 Z2273 100)⟩⟩,⟨⟨Z295,Z3430,Z7242,Z295⟩,⟨Z940,Z4383,Z940,Z940⟩,⟨Z1757,Z5145,Z1757,Z1757⟩,⟨Z2459,(R (R Z5851 u63 63) u127 127),Z2459,Z2459⟩⟩,⟨⟨(R u65 Z430 65),Z3645,Z7383,(R u65 Z430 65)⟩,⟨Z1106,(R (R Z4726 u63 63) u127 127),Z1106,Z1106⟩,⟨Z1959,Z5296,Z1959,Z1959⟩,⟨(R u116 Z2649 116),Z6338,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z559,Z3859,Z7617,Z559⟩,⟨(R u28 Z1290 28),(R (R Z4875 u63 63) u127 127),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u121 Z2125 121),Z5415,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2850 u63 63),Z6885,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u62 Z3183 62),Z7054,(R u65 Z69 65)⟩,⟨(R u32 Z770 32),Z4184,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1591,Z5045,Z1591,Z1591⟩,⟨(R u109 Z2323 109),Z5754,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u71 Z318 71),Z3495,Z7271,(R u71 Z318 71)⟩,⟨(R u28 Z975 28),Z4548,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1817,Z5174,Z1817,Z1817⟩,⟨Z2489,(R (R Z5872 u63 63) u127 127),Z2489,Z2489⟩⟩,⟨⟨Z477,Z3692,Z7439,Z477⟩,⟨(R u7 Z1137 7),Z4752,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),Z5322,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 (R u100 Z2702 100) 116),Z6716,(R u116 (R u100 Z2702 100) 116),(R u116 (R u100 Z2702 100) 116)⟩⟩,⟨⟨(R Z593 u92 92),Z3899,Z7673,(R Z593 u92 92)⟩,⟨Z1358,Z4905,Z1358,Z1358⟩,⟨Z2183,Z5467,Z2183,Z2183⟩,⟨(R u116 Z2909 116),Z6909,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3319,Z7158,(R Z165 u36 36)⟩,⟨(R Z809 u96 96),Z4260,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u1 Z1666 1),(R (R Z5072 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2364 62),(R (R Z5782 u63 63) u127 127),(R u62 Z2364 62),(R u62 Z2364 62)⟩⟩,⟨⟨(R u7 Z335 7),Z3530,Z7298,(R u7 Z335 7)⟩,⟨(R u116 Z1012 116),(R (R Z4587 u63 63) u127 127),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z5194,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u57 Z2512 57),Z6041,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z499,Z3759,Z7474,Z499⟩,⟨(R u71 Z1174 71),Z4790,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2030,Z5371,Z2030,Z2030⟩,⟨(R Z2743 u54 54),Z6760,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u109 Z638 109),Z4008,Z7717,(R u109 Z638 109)⟩,⟨(R u28 Z1397 28),Z4932,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2221,Z5494,Z2221,Z2221⟩,⟨(R u57 Z2941 57),Z6935,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u62 (R u57 Z2972 57) 62),Z6978,(R u1 Z17 1)⟩,⟨Z696,Z4082,Z7793,Z696⟩,⟨Z1461,Z4968,Z1461,Z1461⟩,⟨Z2249,Z5573,Z2249,Z2249⟩⟩,⟨⟨Z270,Z3384,Z7220,Z270⟩,⟨Z909,(R (R Z4310 u63 63) u127 127),Z909,Z909⟩,⟨(R u100 Z1741 100),Z5100,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2427 u45 45) u63 63),(R (R Z5813 u63 63) u127 127),(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩⟩,⟨⟨Z386,Z3614,Z7362,Z386⟩,⟨Z1078,(R (R Z4690 u63 63) u127 127),Z1078,Z1078⟩,⟨Z1928,Z5232,Z1928,Z1928⟩,⟨Z2632,Z6138,Z2632,Z2632⟩⟩,⟨⟨Z545,Z3823,Z7563,Z545⟩,⟨(R Z1233 u96 96),(R (R Z4858 u63 63) u127 127),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2076,Z5401,Z2076,Z2076⟩,⟨(R u126 Z2812 126),Z6852,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z3060 121),Z7024,(R u1 Z38 1)⟩,⟨(R u7 Z725 7),Z4130,Z7831,(R u7 Z725 7)⟩,⟨(R u62 Z1509 62),Z5018,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u100 Z2277 100),Z5723,(R u100 Z2277 100),(R u100 Z2277 100)⟩⟩,⟨⟨(R u7 Z302 7),Z3447,Z7247,(R u7 Z302 7)⟩,⟨Z948,Z4411,Z948,Z948⟩,⟨(R Z1787 u36 36),Z5150,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2467,Z5858,Z2467,Z2467⟩⟩,⟨⟨Z452,Z3661,Z7392,Z452⟩,⟨Z1114,Z4734,Z1114,Z1114⟩,⟨Z1971,(R (R Z5302 u63 63) u127 127),Z1971,Z1971⟩,⟨Z2656,Z6513,Z2656,Z2656⟩⟩,⟨⟨Z564,Z3863,Z7627,Z564⟩,⟨Z1313,(R (R Z4888 u63 63) u127 127),Z1313,Z1313⟩,⟨Z2138,Z5425,Z2138,Z2138⟩,⟨(R Z2872 u127 127),Z6889,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u126 Z3201 126),Z7071,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u32 Z777 32),Z4192,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R Z1603 u96 96) u127 127),Z5049,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u109 Z2332 109),Z5768,(R u109 Z2332 109),(R u109 Z2332 109)⟩⟩,⟨⟨(R u71 Z322 71),Z3503,Z7277,(R u71 Z322 71)⟩,⟨Z982,Z4564,Z982,Z982⟩,⟨(R u100 Z1849 100),Z5179,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2495,Z5962,Z2495,Z2495⟩⟩,⟨⟨Z481,Z3710,Z7456,Z481⟩,⟨(R u7 Z1145 7),Z4762,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),(R (R Z5326 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6726,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨(R Z597 u92 92),Z3939,Z7678,(R Z597 u92 92)⟩,⟨Z1384,Z4914,Z1384,Z1384⟩,⟨Z2188,(R (R Z5472 u63 63) u127 127),Z2188,Z2188⟩,⟨(R u116 Z2916 116),Z6914,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩⟩,⟨⟨⟨Z184,Z3327,Z7173,Z184⟩,⟨(R u1 Z823 1),Z4276,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),Z5079,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u109 Z2377 109) 126),(R (R Z5787 u63 63) u127 127),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩⟩,⟨⟨(R u7 Z339 7),Z3545,Z7306,(R u7 Z339 7)⟩,⟨Z1025,Z4614,Z1025,Z1025⟩,⟨(R u100 Z1866 100),Z5202,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u121 Z2541 121),Z6050,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z514,Z3775,Z7482,Z514⟩,⟨(R u32 Z1191 32),Z4795,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2050,Z5376,Z2050,Z2050⟩,⟨Z2751,Z6784,Z2751,Z2751⟩⟩,⟨⟨Z652,Z4022,Z7726,Z652⟩,⟨(R u32 (R u28 Z1401 28) 32),Z4938,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2230,Z5504,Z2230,Z2230⟩,⟨(R u57 Z2945 57),Z6941,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 (R u121 Z2998 121) 126),Z6985,(R u65 Z21 65)⟩,⟨(R Z703 u94 94),Z4098,Z7808,(R Z703 u94 94)⟩,⟨Z1472,Z4975,Z1472,Z1472⟩,⟨Z2258,(R (R Z5580 u63 63) u127 127),Z2258,Z2258⟩⟩,⟨⟨Z287,Z3390,Z7227,Z287⟩,⟨(R Z913 u81 81),Z4342,(R Z913 u81 81),(R Z913 u81 81)⟩,⟨(R u100 Z1749 100),Z5110,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2432,Z5838,Z2432,Z2432⟩⟩,⟨⟨(R u1 Z398 1),Z3618,Z7370,(R u1 Z398 1)⟩,⟨Z1087,(R (R Z4707 u63 63) u127 127),Z1087,Z1087⟩,⟨Z1942,Z5261,Z1942,Z1942⟩,⟨(R u116 Z2640 116),Z6158,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z551,Z3828,Z7599,Z551⟩,⟨(R u57 Z1248 57),Z4863,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2097 57),Z5406,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z2818 126),Z6865,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3092 u52 52) u64 64),Z7030,(R u1 Z44 1)⟩,⟨(R u71 Z740 71),Z4156,Z7839,(R u71 Z740 71)⟩,⟨(R u62 (R u32 Z1516 32) 62),Z5027,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R u100 Z2282 100),(R (R Z5742 u63 63) u127 127),(R u100 Z2282 100),(R u100 Z2282 100)⟩⟩,⟨⟨(R u7 Z308 7),Z3454,Z7260,(R u7 Z308 7)⟩,⟨(R Z966 u81 81),(R (R Z4420 u63 63) u127 127),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1791,Z5155,Z1791,Z1791⟩,⟨(R Z2477 u64 64),(R (R Z5862 u63 63) u127 127),(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨Z460,Z3670,Z7405,Z460⟩,⟨(R Z1123 u94 94),Z4741,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1975,(R (R Z5309 u63 63) u127 127),Z1975,Z1975⟩,⟨Z2665,Z6582,Z2665,Z2665⟩⟩,⟨⟨Z574,Z3873,Z7639,Z574⟩,⟨(R Z1339 u94 94),Z4896,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2157,Z5455,Z2157,Z2157⟩,⟨(R Z2876 u127 127),Z6894,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u126 Z3207 126),Z7078,(R u71 (R u65 Z115 65) 71)⟩,⟨Z791,Z4227,Z791,Z791⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5054,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R (R u109 Z2342 109) u125 125),Z5772,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),Z3517,Z7283,(R u71 Z327 71)⟩,⟨Z997,Z4574,Z997,Z997⟩,⟨(R u100 Z1853 100),Z5184,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2501,Z6002,Z2501,Z2501⟩⟩,⟨⟨Z485,Z3716,Z7462,Z485⟩,⟨(R u71 Z1158 71),(R (R Z4767 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),Z5336,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u116 Z2710 116),Z6732,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨(R Z621 u45 45),Z3974,Z7700,(R Z621 u45 45)⟩,⟨(R Z1388 u92 92),(R (R Z4920 u63 63) u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2196,Z5478,Z2196,Z2196⟩,⟨(R u116 Z2922 116),Z6920,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3341,Z7185,(R u7 (R u1 Z195 1) 7)⟩,⟨Z877,Z4288,Z877,Z877⟩,⟨(R u65 Z1698 65),Z5085,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2386 126),Z5798,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u7 Z343 7),Z3566,Z7328,(R u7 Z343 7)⟩,⟨Z1049,Z4651,Z1049,Z1049⟩,⟨(R Z1895 u45 45),(R (R Z5207 u63 63) u127 127),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R Z2556 u81 81),Z6066,(R Z2556 u81 81),(R Z2556 u81 81)⟩⟩,⟨⟨Z519,Z3782,Z7504,Z519⟩,⟨(R u32 Z1200 32),Z4802,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u100 Z2057 100),Z5380,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2761,Z6809,Z2761,Z2761⟩⟩,⟨⟨Z663,Z4028,Z7772,Z663⟩,⟨(R u32 (R u28 Z1405 28) 32),Z4946,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2235,(R (R Z5508 u63 63) u127 127),Z2235,Z2235⟩,⟨(R u121 Z2952 121),Z6953,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z2961 121),Z6965,(R u1 Z6 1)⟩,⟨Z679,(R (R Z4048 u63 63) u127 127),Z7781,Z679⟩,⟨(R u32 (R u28 Z1411 28) 32),Z4952,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2240,Z5547,Z2240,Z2240⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3357,Z7195,(R u71 (R u65 Z231 65) 71)⟩,⟨Z901,Z4298,Z901,Z901⟩,⟨Z1706,Z5092,Z1706,Z1706⟩,⟨(R u126 Z2394 126),Z5803,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u71 Z364 71),Z3585,Z7338,(R u71 Z364 71)⟩,⟨(R Z1070 u81 81),Z4668,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z1903,Z5216,Z1903,Z1903⟩,⟨(R (R Z2586 u52 52) u54 54),Z6087,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨Z531,Z3805,Z7516,Z531⟩,⟨Z1221,Z4811,Z1221,Z1221⟩,⟨(R u100 Z2069 100),Z5387,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R Z2770 u125 125),Z6817,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u57 Z3032 57),Z7004,(R u65 Z28 65)⟩,⟨(R u7 Z713 7),Z4114,Z7818,(R u7 Z713 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5007,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u100 Z2270 100),Z5710,(R u100 Z2270 100),(R u100 Z2270 100)⟩⟩,⟨⟨Z292,Z3425,Z7239,Z292⟩,⟨Z926,(R (R Z4366 u63 63) u127 127),Z926,Z926⟩,⟨(R u100 Z1754 100),Z5139,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2454,Z5848,Z2454,Z2454⟩⟩,⟨⟨(R u65 Z424 65),Z3637,Z7379,(R u65 Z424 65)⟩,⟨(R Z1102 u54 54),(R (R Z4719 u63 63) u127 127),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z1951,Z5279,Z1951,Z1951⟩,⟨(R u116 Z2646 116),Z6271,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u28 Z556 28),Z3839,Z7609,(R u28 Z556 28)⟩,⟨(R u121 Z1277 121),Z4870,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2119 121),(R (R Z5411 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2838,Z6880,Z2838,Z2838⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u62 (R u57 Z3129 57) 62),Z7048,(R u65 Z66 65)⟩,⟨(R u71 Z749 71),Z4176,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u32 Z1554 32),Z5040,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2287,(R (R Z5749 u63 63) u127 127),Z2287,Z2287⟩⟩,⟨⟨(R u7 Z315 7),Z3471,Z7266,(R u7 Z315 7)⟩,⟨Z971,Z4539,Z971,Z971⟩,⟨(R u100 Z1799 100),Z5163,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2486,(R (R Z5868 u63 63) u127 127),Z2486,Z2486⟩⟩,⟨⟨Z470,Z3689,Z7431,Z470⟩,⟨Z1129,Z4749,Z1129,Z1129⟩,⟨(R u7 Z1986 7),Z5318,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6690,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨Z583,Z3878,Z7668,Z583⟩,⟨(R u28 Z1349 28),(R (R Z4902 u63 63) u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2166,(R (R Z5463 u63 63) u127 127),Z2166,Z2166⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6900,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩⟩,⟨⟨⟨Z162,(R (R Z3315 u96 96) u127 127),Z7140,Z162⟩,⟨Z806,Z4248,Z806,Z806⟩,⟨(R (R u32 Z1630 32) u64 64),Z5063,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2348,(R (R Z5778 u63 63) u127 127),Z2348,Z2348⟩⟩,⟨⟨(R u71 Z332 71),Z3525,Z7291,(R u71 Z332 71)⟩,⟨(R u116 Z1006 116),Z4583,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R (R Z5191 u63 63) u127 127),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2506,Z6031,Z2506,Z2506⟩⟩,⟨⟨Z491,Z3756,Z7469,Z491⟩,⟨(R u71 Z1169 71),(R (R Z4783 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),Z5366,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2735,Z6755,Z2735,Z2735⟩⟩,⟨⟨(R u109 Z632 109),Z3986,Z7713,(R u109 Z632 109)⟩,⟨Z1393,Z4927,Z1393,Z1393⟩,⟨Z2212,Z5491,Z2212,Z2212⟩,⟨(R u57 Z2938 57),Z6931,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u62 (R u57 Z2966 57) 62),Z6975,(R u1 Z14 1)⟩,⟨Z689,Z4064,Z7788,Z689⟩,⟨(R u28 Z1418 28),Z4960,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2245,(R (R Z5558 u63 63) u127 127),Z2245,Z2245⟩⟩,⟨⟨Z267,Z3375,Z7201,Z267⟩,⟨Z905,Z4306,Z905,Z905⟩,⟨(R Z1736 u36 36),Z5097,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2423 u45 45),Z5809,(R Z2423 u45 45),(R Z2423 u45 45)⟩⟩,⟨⟨(R u71 Z368 71),Z3596,Z7346,(R u71 Z368 71)⟩,⟨(R Z1075 u81 81),Z4686,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z1920,Z5228,Z1920,Z1920⟩,⟨Z2611,Z6118,Z2611,Z2611⟩⟩,⟨⟨Z541,Z3818,Z7533,Z541⟩,⟨(R Z1230 u96 96),Z4849,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u100 Z2073 100),Z5398,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u126 Z2806 126),Z6828,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z3048 121),Z7017,Z35⟩,⟨(R u7 Z720 7),Z4123,Z7824,(R u7 Z720 7)⟩,⟨(R Z1499 u125 125),Z5015,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2274,Z5715,Z2274,Z2274⟩⟩,⟨⟨Z296,Z3443,Z7243,Z296⟩,⟨Z941,Z4399,Z941,Z941⟩,⟨Z1758,Z5146,Z1758,Z1758⟩,⟨Z2461,(R (R Z5852 u63 63) u127 127),Z2461,Z2461⟩⟩,⟨⟨(R u65 Z431 65),Z3647,Z7388,(R u65 Z431 65)⟩,⟨Z1108,(R (R Z4730 u63 63) u127 127),Z1108,Z1108⟩,⟨Z1965,(R (R Z5297 u63 63) u127 127),Z1965,Z1965⟩,⟨Z2651,Z6359,Z2651,Z2651⟩⟩,⟨⟨(R u28 Z560 28),Z3860,Z7622,(R u28 Z560 28)⟩,⟨(R u28 Z1291 28),Z4883,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z5416 u63 63) u127 127),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R Z2851 u63 63),Z6886,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u62 Z3193 62),Z7059,(R u65 Z70 65)⟩,⟨Z771,(R (R Z4185 u63 63) u127 127),Z771,Z771⟩,⟨(R Z1600 u96 96),(R (R Z5046 u63 63) u127 127),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u109 Z2325 109),Z5758,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u71 Z319 71),Z3498,Z7272,(R u71 Z319 71)⟩,⟨Z976,Z4556,Z976,Z976⟩,⟨(R u100 Z1846 100),Z5175,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2490,Z5911,Z2490,Z2490⟩⟩,⟨⟨Z478,Z3694,Z7440,Z478⟩,⟨(R u7 Z1139 7),Z4753,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),Z5323,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z2703 116),Z6719,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z594,Z3903,Z7674,Z594⟩,⟨Z1378,Z4906,Z1378,Z1378⟩,⟨Z2185,Z5468,Z2185,Z2185⟩,⟨(R u116 Z2910 116),Z6910,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3321,Z7163,(R Z166 u36 36)⟩,⟨(R Z810 u96 96),Z4272,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u1 Z1672 1),Z5073,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2365 62),Z5784,(R u62 Z2365 62),(R u62 Z2365 62)⟩⟩,⟨⟨(R u7 Z336 7),Z3531,Z7300,(R u7 Z336 7)⟩,⟨(R u116 Z1015 116),Z4594,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R u100 Z1862 100),Z5197,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u57 Z2518 57),Z6042,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z500,Z3760,Z7478,Z500⟩,⟨(R u71 Z1175 71),Z4792,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2038,(R (R Z5372 u63 63) u127 127),Z2038,Z2038⟩,⟨(R Z2744 u54 54),Z6764,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u109 Z641 109),Z4010,Z7722,(R u109 Z641 109)⟩,⟨(R u28 Z1398 28),Z4935,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2222,Z5497,Z2222,Z2222⟩,⟨(R u57 Z2942 57),Z6937,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u126 (R u121 Z2992 121) 126),Z6979,(R u1 Z18 1)⟩,⟨(R Z699 u94 94),Z4084,Z7798,(R Z699 u94 94)⟩,⟨Z1464,Z4969,Z1464,Z1464⟩,⟨Z2252,Z5575,Z2252,Z2252⟩⟩,⟨⟨Z271,Z3385,Z7221,Z271⟩,⟨Z910,(R (R Z4311 u63 63) u127 127),Z910,Z910⟩,⟨Z1743,(R (R Z5101 u63 63) u127 127),Z1743,Z1743⟩,⟨(R u109 Z2428 109),Z5814,(R u109 Z2428 109),(R u109 Z2428 109)⟩⟩,⟨⟨Z387,Z3615,Z7365,Z387⟩,⟨Z1079,(R (R Z4691 u63 63) u127 127),Z1079,Z1079⟩,⟨Z1931,Z5233,Z1931,Z1931⟩,⟨Z2633,Z6142,Z2633,Z2633⟩⟩,⟨⟨Z546,Z3824,Z7582,Z546⟩,⟨(R Z1234 u96 96),Z4859,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2080,(R (R Z5402 u63 63) u127 127),Z2080,Z2080⟩,⟨(R u126 Z2813 126),Z6855,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3069 u127 127),Z7026,(R u1 Z39 1)⟩,⟨(R u71 Z733 71),Z4132,Z7833,(R u71 Z733 71)⟩,⟨(R u62 Z1510 62),Z5019,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2278,Z5736,Z2278,Z2278⟩⟩,⟨⟨(R u7 Z304 7),Z3449,Z7257,(R u7 Z304 7)⟩,⟨Z952,Z4416,Z952,Z952⟩,⟨(R Z1788 u36 36),Z5151,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2469,(R (R Z5859 u63 63) u127 127),Z2469,Z2469⟩⟩,⟨⟨Z453,Z3663,Z7394,Z453⟩,⟨Z1115,Z4735,Z1115,Z1115⟩,⟨Z1972,Z5303,Z1972,Z1972⟩,⟨Z2657,Z6515,Z2657,Z2657⟩⟩,⟨⟨(R u28 Z565 28),Z3864,Z7629,(R u28 Z565 28)⟩,⟨Z1322,Z4892,Z1322,Z1322⟩,⟨Z2145,Z5429,Z2145,Z2145⟩,⟨(R Z2873 u127 127),Z6890,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u126 Z3202 126),Z7073,(R u7 (R u1 Z99 1) 7)⟩,⟨Z780,Z4199,Z780,Z780⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5050 u63 63) u127 127),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u109 Z2334 109),Z5769,(R u109 Z2334 109),(R u109 Z2334 109)⟩⟩,⟨⟨(R u71 Z324 71),Z3505,Z7278,(R u71 Z324 71)⟩,⟨(R u28 Z984 28),Z4566,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5181,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2497,Z5978,Z2497,Z2497⟩⟩,⟨⟨Z482,Z3712,Z7457,Z482⟩,⟨(R u7 Z1146 7),Z4763,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),Z5330,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u116 Z2707 116),Z6727,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨(R Z598 u92 92),Z3947,Z7679,(R Z598 u92 92)⟩,⟨Z1385,Z4915,Z1385,Z1385⟩,⟨Z2189,Z5474,Z2189,Z2189⟩,⟨(R u116 Z2917 116),Z6916,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3328,Z7177,(R u100 Z185 100)⟩,⟨Z864,Z4278,Z864,Z864⟩,⟨(R u65 Z1692 65),Z5081,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R (R Z5788 u63 63) u127 127),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z3547,Z7308,(R u7 Z340 7)⟩,⟨Z1032,Z4616,Z1032,Z1032⟩,⟨Z1871,Z5203,Z1871,Z1871⟩,⟨(R u121 Z2544 121),Z6055,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z515,Z3776,Z7485,Z515⟩,⟨(R u32 Z1193 32),Z4796,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2052 u36 36),Z5377,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2755,Z6789,Z2755,Z2755⟩⟩,⟨⟨Z653,Z4023,Z7727,Z653⟩,⟨(R u28 Z1402 28),Z4941,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2232,(R (R Z5505 u63 63) u127 127),Z2232,Z2232⟩,⟨(R u57 Z2946 57),Z6942,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3018,Z6986,(R u65 Z23 65)⟩,⟨(R Z704 u94 94),Z4099,Z7809,(R Z704 u94 94)⟩,⟨Z1484,Z4977,Z1484,Z1484⟩,⟨Z2261,Z5581,Z2261,Z2261⟩⟩,⟨⟨Z288,Z3413,Z7230,Z288⟩,⟨(R Z914 u81 81),Z4344,(R Z914 u81 81),(R Z914 u81 81)⟩,⟨(R u100 Z1750 100),Z5111,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2434,Z5839,Z2434,Z2434⟩⟩,⟨⟨(R u65 Z415 65),Z3619,Z7372,(R u65 Z415 65)⟩,⟨Z1088,Z4711,Z1088,Z1088⟩,⟨(R Z1945 u54 54),Z5266,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u116 Z2642 116),Z6159,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u28 Z552 28),Z3829,Z7601,(R u28 Z552 28)⟩,⟨(R u121 Z1265 121),Z4864,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2099 57),(R (R Z5407 u63 63) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2821,Z6866,Z2821,Z2821⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u116 Z3102 116),Z7033,(R u1 Z45 1)⟩,⟨(R u71 Z742 71),Z4162,Z7843,(R u71 Z742 71)⟩,⟨(R u62 Z1518 62),Z5036,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u100 Z2283 100),Z5743,(R u100 Z2283 100),(R u100 Z2283 100)⟩⟩,⟨⟨(R u7 Z309 7),Z3455,Z7261,(R u7 Z309 7)⟩,⟨(R Z967 u81 81),Z4516,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u100 Z1792 100),(R (R Z5156 u63 63) u127 127),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R Z2478 u64 64),Z5863,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨Z461,Z3671,Z7414,Z461⟩,⟨(R Z1124 u94 94),Z4742,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1976,Z5310,Z1976,Z1976⟩,⟨(R u116 Z2694 116),Z6583,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z576,Z3874,Z7656,Z576⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z4897 u63 63) u127 127),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2159,Z5457,Z2159,Z2159⟩,⟨(R Z2877 u127 127),Z6895,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u126 (R (R Z3210 u94 94) u125 125) 126),Z7079,(R u71 (R u65 Z125 65) 71)⟩,⟨Z795,Z4231,Z795,Z795⟩,⟨(R u32 Z1614 32),(R (R Z5055 u63 63) u127 127),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R u109 Z2344 109) u125 125),(R (R Z5773 u63 63) u127 127),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),Z3519,Z7284,(R u71 Z328 71)⟩,⟨Z999,Z4575,Z999,Z999⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R Z5186 u63 63) u127 127),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2502,Z6015,Z2502,Z2502⟩⟩,⟨⟨Z486,Z3729,Z7463,Z486⟩,⟨(R u71 Z1161 71),Z4768,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),Z5337,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 (R u100 Z2711 100) 116),Z6733,(R u116 (R u100 Z2711 100) 116),(R u116 (R u100 Z2711 100) 116)⟩⟩,⟨⟨(R Z625 u45 45),Z3978,Z7701,(R Z625 u45 45)⟩,⟨(R Z1389 u92 92),Z4921,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2198,Z5479,Z2198,Z2198⟩,⟨(R u116 Z2923 116),Z6923,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3351,Z7187,(R u7 (R u1 Z205 1) 7)⟩,⟨Z879,Z4290,Z879,Z879⟩,⟨(R u65 Z1700 65),Z5086,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2388 126),Z5799,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u7 Z344 7),Z3568,Z7332,(R u7 Z344 7)⟩,⟨Z1051,Z4658,Z1051,Z1051⟩,⟨(R Z1897 u45 45),Z5208,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2560,Z6067,Z2560,Z2560⟩⟩,⟨⟨Z522,Z3783,Z7506,Z522⟩,⟨Z1205,Z4803,Z1205,Z1205⟩,⟨Z2058,(R (R Z5381 u63 63) u127 127),Z2058,Z2058⟩,⟨Z2764,Z6810,Z2764,Z2764⟩⟩,⟨⟨Z675,Z4035,Z7775,Z675⟩,⟨(R u32 (R u28 Z1406 28) 32),Z4947,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2236,Z5532,Z2236,Z2236⟩,⟨(R u121 Z2953 121),Z6955,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z2962 121),Z6968,(R u1 Z7 1)⟩,⟨Z680,Z4055,Z7783,Z680⟩,⟨(R u32 (R u28 Z1412 28) 32),Z4955,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2241,Z5549,Z2241,Z2241⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3359,Z7197,(R u71 (R u65 Z232 65) 71)⟩,⟨Z902,Z4299,Z902,Z902⟩,⟨Z1712,Z5093,Z1712,Z1712⟩,⟨Z2401,Z5805,Z2401,Z2401⟩⟩,⟨⟨(R u71 Z365 71),Z3589,Z7339,(R u71 Z365 71)⟩,⟨(R Z1072 u81 81),(R (R Z4670 u63 63) u127 127),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u109 Z1905 109),Z5220,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u116 Z2590 116),Z6090,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z535,Z3806,Z7517,Z535⟩,⟨Z1224,(R (R Z4812 u63 63) u127 127),Z1224,Z1224⟩,⟨Z2070,Z5388,Z2070,Z2070⟩,⟨(R Z2771 u125 125),Z6821,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u57 Z3033 57),Z7005,(R u65 Z30 65)⟩,⟨(R u7 Z714 7),Z4116,Z7820,(R u7 Z714 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5010,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2271,Z5711,Z2271,Z2271⟩⟩,⟨⟨Z293,Z3427,Z7240,Z293⟩,⟨Z935,(R (R Z4367 u63 63) u127 127),Z935,Z935⟩,⟨Z1755,Z5141,Z1755,Z1755⟩,⟨Z2455,(R (R Z5849 u63 63) u127 127),Z2455,Z2455⟩⟩,⟨⟨(R u65 Z427 65),Z3642,Z7380,(R u65 Z427 65)⟩,⟨Z1103,(R (R Z4720 u63 63) u127 127),Z1103,Z1103⟩,⟨Z1954,(R (R Z5284 u63 63) u127 127),Z1954,Z1954⟩,⟨(R u116 Z2647 116),Z6315,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z557,Z3854,Z7611,Z557⟩,⟨(R u121 Z1280 121),Z4871,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5413,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2848,Z6882,Z2848,Z2848⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u62 (R u57 Z3131 57) 62),Z7049,(R u65 Z67 65)⟩,⟨(R u71 Z751 71),Z4179,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1579 u63 63),(R (R Z5041 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u100 Z2288 100),Z5750,(R u100 Z2288 100),(R u100 Z2288 100)⟩⟩,⟨⟨(R u7 Z316 7),Z3472,Z7267,(R u7 Z316 7)⟩,⟨(R u28 Z972 28),Z4540,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1803,(R (R Z5164 u63 63) u127 127),Z1803,Z1803⟩,⟨Z2487,Z5869,Z2487,Z2487⟩⟩,⟨⟨Z472,Z3690,Z7436,Z472⟩,⟨(R u7 Z1132 7),(R (R Z4750 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),Z5320,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 Z2699 116),Z6713,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z585,Z3879,Z7669,Z585⟩,⟨(R u28 Z1350 28),(R (R Z4903 u63 63) u127 127),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2175,Z5464,Z2175,Z2175⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6902,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3317,Z7141,(R Z163 u36 36)⟩,⟨(R Z807 u96 96),(R (R Z4251 u63 63) u127 127),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1659,Z5066,Z1659,Z1659⟩,⟨(R u62 Z2360 62),Z5779,(R u62 Z2360 62),(R u62 Z2360 62)⟩⟩,⟨⟨(R u71 Z333 71),Z3527,Z7293,(R u71 Z333 71)⟩,⟨Z1008,Z4584,Z1008,Z1008⟩,⟨(R u100 Z1859 100),(R (R Z5192 u63 63) u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2507,Z6034,Z2507,Z2507⟩⟩,⟨⟨Z492,Z3757,Z7470,Z492⟩,⟨(R u71 Z1171 71),Z4788,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),Z5367,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2740 u54 54),Z6756,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u109 Z635 109),Z3988,Z7714,(R u109 Z635 109)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z4928,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2219,Z5492,Z2219,Z2219⟩,⟨(R u57 Z2939 57),Z6932,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u62 (R u57 Z2970 57) 62),Z6976,(R u1 Z15 1)⟩,⟨Z691,Z4067,Z7790,Z691⟩,⟨Z1447,Z4964,Z1447,Z1447⟩,⟨Z2246,Z5570,Z2246,Z2246⟩⟩,⟨⟨Z268,Z3380,Z7218,Z268⟩,⟨Z907,Z4307,Z907,Z907⟩,⟨(R u100 Z1739 100),Z5098,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2425 u45 45) u63 63),(R (R Z5810 u63 63) u127 127),(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩⟩,⟨⟨(R u71 Z369 71),Z3610,Z7348,(R u71 Z369 71)⟩,⟨Z1076,Z4687,Z1076,Z1076⟩,⟨Z1924,Z5229,Z1924,Z1924⟩,⟨Z2613,Z6126,Z2613,Z2613⟩⟩,⟨⟨Z543,Z3821,Z7535,Z543⟩,⟨Z1231,Z4852,Z1231,Z1231⟩,⟨(R u100 Z2074 100),Z5399,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 Z2807 126),Z6833,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u121 Z3058 121),Z7021,(R u1 Z36 1)⟩,⟨(R u7 Z722 7),Z4126,Z7826,(R u7 Z722 7)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z5016,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨Z2275,(R (R Z5716 u63 63) u127 127),Z2275,Z2275⟩⟩,⟨⟨Z297,Z3445,Z7244,Z297⟩,⟨Z942,Z4407,Z942,Z942⟩,⟨Z1763,(R (R Z5147 u63 63) u127 127),Z1763,Z1763⟩,⟨Z2463,Z5855,Z2463,Z2463⟩⟩,⟨⟨Z436,Z3649,Z7389,Z436⟩,⟨Z1109,(R (R Z4732 u63 63) u127 127),Z1109,Z1109⟩,⟨Z1966,Z5298,Z1966,Z1966⟩,⟨Z2652,Z6379,Z2652,Z2652⟩⟩,⟨⟨(R u28 Z562 28),Z3861,Z7623,(R u28 Z562 28)⟩,⟨(R u28 Z1299 28),Z4884,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z5417 u63 63) u127 127),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2854,Z6887,Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R u62 (R Z3194 u54 54) 62) u64 64),Z7068,(R u65 Z71 65)⟩,⟨Z773,(R (R Z4186 u63 63) u127 127),Z773,Z773⟩,⟨(R (R Z1601 u96 96) u127 127),Z5047,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u109 Z2326 109),Z5759,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u71 Z320 71),Z3500,Z7273,(R u71 Z320 71)⟩,⟨(R u28 Z978 28),Z4562,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5176,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2491,Z5954,Z2491,Z2491⟩⟩,⟨⟨Z479,Z3696,Z7441,Z479⟩,⟨(R u7 Z1141 7),Z4758,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),Z5324,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6723,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨(R Z595 u92 92),Z3911,Z7675,(R Z595 u92 92)⟩,⟨Z1379,Z4910,Z1379,Z1379⟩,⟨Z2186,Z5470,Z2186,Z2186⟩,⟨(R u116 Z2911 116),Z6911,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3322,Z7164,(R u100 Z182 100)⟩,⟨(R u1 Z814 1),Z4274,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1674 1),Z5077,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 Z2367 62),(R (R Z5785 u63 63) u127 127),(R u62 Z2367 62),(R u62 Z2367 62)⟩⟩,⟨⟨(R u7 Z337 7),Z3533,Z7302,(R u7 Z337 7)⟩,⟨(R Z1017 u92 92),Z4595,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5198,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u121 Z2535 121),Z6043,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z503,Z3762,Z7479,Z503⟩,⟨Z1177,Z4793,Z1177,Z1177⟩,⟨Z2044,Z5373,Z2044,Z2044⟩,⟨Z2746,Z6767,Z2746,Z2746⟩⟩,⟨⟨(R u109 Z644 109),Z4012,Z7723,(R u109 Z644 109)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R (R Z4936 u63 63) u127 127),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2224,(R (R Z5498 u63 63) u127 127),Z2224,Z2224⟩,⟨(R u57 Z2943 57),Z6938,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u126 (R u121 Z2996 121) 126),Z6981,(R u65 Z19 65)⟩,⟨(R Z701 u94 94),Z4094,Z7802,(R Z701 u94 94)⟩,⟨Z1469,Z4972,Z1469,Z1469⟩,⟨Z2254,(R (R Z5576 u63 63) u127 127),Z2254,Z2254⟩⟩,⟨⟨Z272,Z3386,Z7223,Z272⟩,⟨(R Z911 u81 81),Z4330,(R Z911 u81 81),(R Z911 u81 81)⟩,⟨Z1744,Z5104,Z1744,Z1744⟩,⟨(R u109 Z2429 109),(R (R Z5815 u63 63) u127 127),(R u109 Z2429 109),(R u109 Z2429 109)⟩⟩,⟨⟨(R u1 Z389 1),Z3616,Z7366,(R u1 Z389 1)⟩,⟨Z1081,Z4704,Z1081,Z1081⟩,⟨Z1935,(R (R Z5234 u63 63) u127 127),Z1935,Z1935⟩,⟨(R Z2635 u52 52),Z6150,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z548,Z3825,Z7584,Z548⟩,⟨Z1235,Z4861,Z1235,Z1235⟩,⟨Z2083,Z5403,Z2083,Z2083⟩,⟨(R u126 Z2815 126),Z6857,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3071,Z7027,(R u1 Z40 1)⟩,⟨(R u71 Z736 71),Z4148,Z7834,(R u71 Z736 71)⟩,⟨(R u62 (R u32 Z1513 32) 62),(R (R Z5020 u63 63) u127 127),(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R u100 Z2279 100),(R (R Z5737 u63 63) u127 127),(R u100 Z2279 100),(R u100 Z2279 100)⟩⟩,⟨⟨(R u7 Z305 7),Z3451,Z7258,(R u7 Z305 7)⟩,⟨Z961,(R (R Z4418 u63 63) u127 127),Z961,Z961⟩,⟨(R Z1789 u36 36),Z5153,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2472,Z5860,Z2472,Z2472⟩⟩,⟨⟨Z456,Z3665,Z7399,Z456⟩,⟨Z1118,Z4736,Z1118,Z1118⟩,⟨Z1973,Z5305,Z1973,Z1973⟩,⟨Z2658,Z6519,Z2658,Z2658⟩⟩,⟨⟨(R u28 Z566 28),Z3866,Z7636,(R u28 Z566 28)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z4893 u63 63) u127 127),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2149,(R (R Z5430 u63 63) u127 127),Z2149,Z2149⟩,⟨Z2874,Z6892,Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u126 Z3204 126),Z7075,(R u7 (R u1 Z100 1) 7)⟩,⟨Z785,Z4211,Z785,Z785⟩,⟨(R Z1605 u127 127),Z5052,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u109 Z2336 109),Z5770,(R u109 Z2336 109),(R u109 Z2336 109)⟩⟩,⟨⟨(R u71 Z325 71),Z3506,Z7279,(R u71 Z325 71)⟩,⟨(R u28 Z987 28),Z4568,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u100 Z1851 100),(R (R Z5182 u63 63) u127 127),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2499,Z5987,Z2499,Z2499⟩⟩,⟨⟨Z483,Z3713,Z7458,Z483⟩,⟨(R u7 Z1148 7),Z4765,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2010 71),Z5333,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u116 (R u100 Z2708 100) 116),Z6730,(R u116 (R u100 Z2708 100) 116),(R u116 (R u100 Z2708 100) 116)⟩⟩,⟨⟨Z599,Z3951,Z7681,Z599⟩,⟨Z1386,Z4917,Z1386,Z1386⟩,⟨Z2190,Z5475,Z2190,Z2190⟩,⟨Z2920,Z6918,Z2920,Z2920⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3333,Z7179,(R u100 Z187 100)⟩,⟨Z873,Z4280,Z873,Z873⟩,⟨(R u65 Z1694 65),Z5083,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z5796,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩⟩,⟨⟨(R u7 Z341 7),Z3550,Z7314,(R u7 Z341 7)⟩,⟨Z1044,(R (R Z4618 u63 63) u127 127),Z1044,Z1044⟩,⟨(R Z1893 u45 45),Z5204,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u121 Z2547 121),Z6058,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z517,Z3778,Z7487,Z517⟩,⟨Z1195,Z4797,Z1195,Z1195⟩,⟨(R Z2053 u36 36),Z5378,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2757,Z6800,Z2757,Z2757⟩⟩,⟨⟨Z654,Z4024,Z7729,Z654⟩,⟨(R u28 Z1403 28),Z4942,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2233,Z5506,Z2233,Z2233⟩,⟨(R u57 Z2948 57),Z6945,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u57 Z3020 57),Z6987,(R u65 Z24 65)⟩,⟨Z705,Z4106,Z7811,Z705⟩,⟨Z1485,(R (R Z4978 u63 63) u127 127),Z1485,Z1485⟩,⟨(R Z2264 u36 36),Z5582,(R Z2264 u36 36),(R Z2264 u36 36)⟩⟩,⟨⟨Z289,Z3415,Z7231,Z289⟩,⟨(R Z915 u81 81),Z4348,(R Z915 u81 81),(R Z915 u81 81)⟩,⟨(R u100 Z1751 100),Z5112,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u109 Z2438 109),Z5841,(R u109 Z2438 109),(R u109 Z2438 109)⟩⟩,⟨⟨(R u65 Z418 65),Z3620,Z7376,(R u65 Z418 65)⟩,⟨(R Z1098 u54 54),Z4715,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R Z1948 u54 54),(R (R Z5267 u63 63) u127 127),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u116 Z2643 116),Z6166,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z553,Z3830,Z7602,Z553⟩,⟨(R u121 Z1268 121),Z4866,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2112 121),Z5408,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2825,Z6869,Z2825,Z2825⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3103,Z7038,(R u65 Z62 65)⟩,⟨(R u71 Z745 71),Z4167,Z7845,(R u71 Z745 71)⟩,⟨(R u62 Z1519 62),Z5037,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2284,Z5745,Z2284,Z2284⟩⟩,⟨⟨(R u7 Z310 7),Z3456,Z7262,(R u7 Z310 7)⟩,⟨Z968,Z4527,Z968,Z968⟩,⟨(R u100 Z1793 100),Z5158,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2480 u64 64),Z5864,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨Z462,Z3675,Z7417,Z462⟩,⟨(R Z1126 u94 94),Z4744,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1977,(R (R Z5312 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6597,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨Z577,Z3875,Z7659,Z577⟩,⟨Z1341,Z4899,Z1341,Z1341⟩,⟨Z2160,Z5458,Z2160,Z2160⟩,⟨Z2878,Z6896,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u126 Z3301 126),Z7112,(R u71 (R u65 Z126 65) 71)⟩,⟨Z797,Z4239,Z797,Z797⟩,⟨(R u32 (R u28 Z1617 28) 32),(R (R Z5056 u63 63) u127 127),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R (R u109 Z2345 109) u125 125),Z5774,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z3521,Z7286,(R u71 Z329 71)⟩,⟨(R u116 Z1000 116),Z4578,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u100 Z1855 100),Z5188,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2503,Z6018,Z2503,Z2503⟩⟩,⟨⟨Z487,Z3732,Z7464,Z487⟩,⟨(R u71 Z1163 71),Z4773,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),(R (R Z5339 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u116 (R u100 Z2712 100) 116),Z6739,(R u116 (R u100 Z2712 100) 116),(R u116 (R u100 Z2712 100) 116)⟩⟩,⟨⟨Z628,Z3979,Z7702,Z628⟩,⟨(R Z1390 u92 92),Z4922,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2200,(R (R Z5480 u63 63) u127 127),Z2200,Z2200⟩,⟨Z2924,Z6925,Z2924,Z2924⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3352,Z7190,(R u7 (R u1 Z206 1) 7)⟩,⟨Z882,Z4292,Z882,Z882⟩,⟨(R u65 Z1701 65),(R (R Z5087 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2390 126),Z5800,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u71 Z361 71),Z3569,Z7335,(R u71 Z361 71)⟩,⟨Z1053,Z4659,Z1053,Z1053⟩,⟨(R u109 Z1899 109),Z5212,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6074,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨Z525,Z3787,Z7507,Z525⟩,⟨Z1209,Z4804,Z1209,Z1209⟩,⟨(R u100 Z2061 100),Z5383,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R Z2766 u125 125),Z6811,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z676,Z4039,Z7777,Z676⟩,⟨(R u32 (R u28 Z1407 28) 32),Z4948,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2237,(R (R Z5541 u63 63) u127 127),Z2237,Z2237⟩,⟨(R u121 Z2955 121),Z6959,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40106 ok40106)
