import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s36608 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457381) (lf 57349) (lf 57349)) (node (lf 1008911880453079184) (lf 918820090991149084) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 117111747289221) (lf 117656200806486) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 909801896888844296) (lf 16577847527) (lf 16577847527))) (node (node (lf 9740205138888510980100) (lf 123154362794024) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884532267570048622602) (lf 1008918473160097832) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921925) (lf 1130493676355878932) (lf 44535388921925) (lf 44535388921925)) (node (lf 1076488969238724782) (lf 882786896194338836) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 2214731789) (lf 10469310492) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 7379562419573154644020) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531272257522516036) (lf 1130534359494672422) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3285391) (lf 891802891542118436) (lf 3285391) (lf 3285391))) (node (node (lf 50031738724379) (lf 12483166266) (lf 50031738724379) (lf 50031738724379)) (node (lf 11511308769138242388008) (lf 8043744292016778559552) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1558297154224275482) (lf 5903651732698609958920) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244337) (lf 108857960038470) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 55528894275619) (lf 8043699236229295472668) (lf 55528894275619) (lf 55528894275619)) (node (lf 127008023044291) (lf 123153758847072) (lf 127008023044291) (lf 127008023044291)) (node (lf 16644882632) (lf 666609716033650700) (lf 16644882632) (lf 16644882632))) (node (node (lf 1400971) (lf 1053936880133685292) (lf 1400971) (lf 1400971)) (node (lf 1351106279510458380) (lf 123152013983784) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1062962225558880396) (lf 1130511268676403222) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056371) (lf 7305703369191469744150) (lf 2056371) (lf 2056371))) (node (node (lf 1204243) (lf 10470015004) (lf 1204243) (lf 1204243)) (node (lf 12550856883) (lf 1116991671688364084) (lf 12550856883) (lf 12550856883)) (node (lf 9003002018649834291348) (lf 1103490772705525816) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162383) (lf 7969822193439333613606) (lf 3162383) (lf 3162383))) (node (node (lf 1286173) (lf 13422690376) (lf 1286173) (lf 1286173)) (node (lf 1126002723126591642) (lf 8265105225299742343240) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832804045) (lf 6125057697579801018376) (lf 14832804045) (lf 14832804045)) (lf 3547567))) (node (node (node (lf 872488965) (lf 12886007872) (lf 872488965) (lf 872488965)) (node (lf 30239724216359) (lf 918828887084204072) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166948361) (lf 1130488177992351752) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224435015574619766954) (lf 6272631652368769122316) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 7527046280383705464964) (lf 109957874253835) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 810742499382820908) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 137999044706330) (lf 16040714439) (lf 16040714439)) (node (lf 16577781975) (lf 7305649328194964455450) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182836931262867980292) (lf 1032232) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1098979476296319140) (lf 1053942376819408950) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1108004270018969750) (lf 138002265931850) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3162395) (lf 8781541985277836836906) (lf 3162395) (lf 3162395))) (node (node (lf 990879889489084556) (lf 14227996756) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362477601) (lf 8634031101774372962380) (lf 4362477601) (lf 4362477601)) (node (lf 1843297) (lf 747672310303211528) (lf 1843297) (lf 1843297)) (lf 3440973))) (node (node (node (lf 11074183301) (lf 1106046) (lf 11074183301) (lf 11074183301)) (node (lf 22542605918217) (lf 1008908577555300392) (lf 22542605918217) (lf 22542605918217)) (node (lf 99739700883462732043010058) (lf 1130485979237498892) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076833871) (lf 7969885229540465754124) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1187975) (lf 1008923970718318603) (lf 1187975) (lf 1187975)) (node (lf 1958063) (lf 9150566939844758159404) (lf 1958063) (lf 1958063)) (node (lf 6107619411) (lf 1130500274499485732) (lf 6107619411) (lf 6107619411)) (node (lf 1040497) (lf 828750297735561248) (lf 1040497) (lf 1040497))) (node (node (lf 47832447049751) (lf 12080513076) (lf 47832447049751) (lf 47832447049751)) (node (lf 100617327796375) (lf 981886981804605498) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441764553) (lf 6789068426640514777096) (lf 119311441764553) (lf 119311441764553)) (node (lf 3211559) (lf 891813886658396216) (lf 3211559) (lf 3211559))) (node (node (lf 1318945) (lf 136354475212896) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 1117009263874408532) (lf 15235342531) (lf 15235342531)) (node (lf 15772475619) (lf 7231952413996934955016) (lf 15772475619) (lf 15772475619)) (lf 3211609)))) (node (node (node (node (lf 548869) (lf 3359083) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 85769423487004) (lf 2886000675) (lf 2886000675)) (node (lf 954873085387358340) (lf 1008926170815397978) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15503777959) (lf 972852292611670024) (lf 15503777959) (lf 15503777959))) (node (node (lf 900799099506311300) (lf 126453166161960) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129205167038635) (lf 116555749425192) (lf 129205167038635) (lf 129205167038635)) (node (lf 1495239061920104516) (lf 1130504671472320532) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 811059) (lf 909808493958610964) (lf 811059) (lf 811059))) (node (node (lf 3288473609) (lf 105563585773596) (lf 3288473609) (lf 3288473609)) (node (lf 864788446912544912) (lf 8043681235024925491252) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510599237843) (lf 1130512369530224682) (lf 121510599237843) (lf 121510599237843)) (node (lf 3178761) (lf 6789167522324991524902) (lf 3178761) (lf 3178761))) (node (node (lf 85231410240267290920763402) (lf 119859653066816) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136902151184565) (lf 981890280339488832) (lf 136902151184565) (lf 136902151184565)) (node (lf 1126020867820241098) (lf 6789095448238279049224) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3424565))) (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (node (lf 55528894341157) (lf 981870489130188828) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466154191170060422) (lf 123153758945376) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 61030076604459) (lf 5903633720499123699724) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 80999653353768227677749252) (lf 900825483422728203) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577771) (lf 8456536104) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465227) (lf 137998776385558) (lf 5436465227) (lf 5436465227)) (node (lf 9224480056518695862450) (lf 828744801116946454) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10134659219) (lf 12482723880) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 918834386253217846) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 138001057972280) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293455) (lf 882796791798988838) (lf 3293455) (lf 3293455))) (node (node (lf 18143888187405) (lf 117661435084876) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953510063) (lf 8634058121173113978952) (lf 12953510063) (lf 12953510063)) (node (lf 53332690034775) (lf 7231862342004387381256) (lf 53332690034775) (lf 53332690034775)) (lf 3342661))) (node (node (node (lf 1409392645) (lf 14362402902) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 1035922479140667432) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 110514274869385) (lf 1130496974085505032) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906480301) (lf 7453232280287582666764) (lf 15906480301) (lf 15906480301))) (node (node (lf 253969) (lf 981896874993221643) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 7822284272944942678060) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192783) (lf 1130494776672829472) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712130777) (lf 828746999200677914) (lf 16712130777) (lf 16712130777))) (node (node (lf 99516339626131) (lf 119858310889516) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098979476296204436) (lf 900822188511789114) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 48934106603593) (lf 16845094992) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326235) (lf 7969822198936891752496) (lf 3326235) (lf 3326235))) (node (node (lf 2214846491) (lf 123159664394326) (lf 2214846491) (lf 2214846491)) (node (lf 106115288670369) (lf 112157703045196) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332689952801) (lf 6494019600652427411464) (lf 53332689952801) (lf 53332689952801)) (lf 3178833))) (node (node (node (lf 1105927) (lf 1053928081825431559) (lf 1105927) (lf 1105927)) (node (lf 31339370061861) (lf 102263037575208) (lf 31339370061861) (lf 31339370061861)) (node (lf 113813212455107) (lf 1130494775330652172) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826438291535) (lf 6493992585651732906004) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1302667) (lf 1117015860944044043) (lf 1302667) (lf 1302667)) (node (lf 35737416622121) (lf 1035922479812231212) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698586323) (lf 1130514568150859812) (lf 14698586323) (lf 14698586323)) (node (lf 991329) (lf 891800692518862880) (lf 991329) (lf 991329))) (node (node (lf 10256777044239291965446) (lf 119858981978166) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076626847213796245654) (lf 1035930177333149754) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136903762043081) (lf 666607517949919240) (lf 136903762043081) (lf 136903762043081)) (node (lf 3326247) (lf 909828285167910968) (lf 3326247) (lf 3326247))) (node (node (lf 87046201075363972919820304) (lf 1032292) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1613893) (lf 981902373222563926) (lf 1613893) (lf 1613893)) (node (lf 15772442787) (lf 7969822176946659196936) (lf 15772442787) (lf 15772442787)) (lf 3359067)))) (node (node (node (node (lf 155659) (lf 3539307) (lf 155659) (lf 155659)) (node (lf 15235063971) (lf 810733702350274588) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 1035947768579670106) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941383) (lf 6051198665889813790732) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 109960827576452) (lf 864785690750451719) (lf 109960827576452) (lf 109960827576452)) (node (lf 8633913991695816810634) (lf 117655261069352) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 130305886871749) (lf 1130534358286712852) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007251) (lf 6125012669280108625942) (lf 2007251) (lf 2007251))) (node (node (lf 5436219409) (lf 117658213859356) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 8043744285419708792884) (lf 3691421747) (lf 3691421747)) (node (lf 121510599237829) (lf 1130534359763107882) (lf 121510599237829) (lf 121510599237829)) (node (lf 3293449) (lf 792724799251415078) (lf 3293449) (lf 3293449))) (node (node (lf 102814874558611) (lf 12885934144) (lf 102814874558611) (lf 102814874558611)) (node (lf 136352328261812) (lf 1116998269160849472) (lf 136352328261812) (lf 136352328261812)) (node (lf 1126020317460381850) (lf 6051252706886319079432) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3408183))) (node (node (node (lf 1204363) (lf 123154362793995) (lf 1204363) (lf 1204363)) (node (lf 810742502000967812) (lf 1035913683719208988) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120453701) (lf 1053968764158951526) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407546245323) (lf 6272586616372495335436) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 81000834017453136196747268) (lf 1116998268757737483) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130304007577765) (lf 128650377510952) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302214727) (lf 1130494776270176282) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 891795194960723990) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 14227767336) (lf 10403111059) (lf 10403111059)) (node (lf 1387139475112869924) (lf 8486484158687564480566) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 135804250415303) (lf 1130512371275055172) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227925) (lf 972868784883367974) (lf 3227925) (lf 3227925))) (node (node (lf 88521223397525) (lf 136353133035596) (lf 88521223397525) (lf 88521223397525)) (node (lf 864793395251757214) (lf 109959619313736) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 69825498701855) (lf 738665111987978248) (lf 69825498701855) (lf 69825498701855)) (lf 3260743))) (node (node (node (lf 4630683653) (lf 15033171979) (lf 4630683653) (lf 4630683653)) (node (lf 127005875364007) (lf 819754091852234792) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564270277) (lf 1103490769484300296) (lf 14564270277) (lf 14564270277)) (node (lf 69826572574827) (lf 792710505600253964) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 385035) (lf 112157702848523) (lf 385035) (lf 385035)) (node (lf 11879702695) (lf 954857686519414828) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192777) (lf 1103490771094913056) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056411) (lf 6125057710773940551712) (lf 2056411) (lf 2056411))) (node (node (lf 117110136283269) (lf 105565196386356) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107957927) (lf 954865384040333370) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332425) (lf 6051162634893771505672) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178785) (lf 891809488611885104) (lf 3178785) (lf 3178785))) (node (node (lf 6375596059) (lf 14362329174) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 981901274516242516) (lf 5033730115) (lf 5033730115)) (node (lf 15101296856) (lf 6789194527430081380360) (lf 15101296856) (lf 15101296856)) (lf 3293521))) (node (node (node (lf 581639) (lf 85771236130844) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 105561572507688) (lf 1400875) (lf 1400875)) (node (lf 129206375243971) (lf 1130512367516958732) (lf 129206375243971) (lf 129206375243971)) (node (lf 110621361574202983892762670) (lf 6789194534027151147028) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1433735) (lf 8456536075) (lf 1433735) (lf 1433735)) (node (lf 62125695672361) (lf 1053936879261270060) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134467) (lf 1130500274633703462) (lf 14430134467) (lf 14430134467)) (node (lf 794689) (lf 7231871364596804927524) (lf 794689) (lf 794689))) (node (node (lf 963857191810515078) (lf 136351656640566) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 35737953558569) (lf 8043681241621995257920) (lf 35737953558569) (lf 35737953558569)) (node (lf 136904298930377) (lf 6124994647185017716744) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260715) (lf 1071957873766678584) (lf 3260715) (lf 3260715))) (node (node (lf 123705863954589) (lf 136355146301546) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042054213) (lf 981902374967394390) (lf 55531042054213) (lf 55531042054213)) (node (lf 195719848296484) (lf 7453367386077380771848) (lf 195719848296484) (lf 195719848296484)) (lf 3211615)))) (node (node (node (node (lf 548883) (lf 3342703) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 8043618171436002656284) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 1117012562409291866) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870067985174806694) (lf 6789068428839538032652) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 352267) (lf 981879282806915079) (lf 352267) (lf 352267)) (node (lf 26941055131685) (lf 1053962166686400552) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793800333) (lf 1130494776001740822) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023635) (lf 7305631311597431685142) (lf 2023635) (lf 2023635))) (node (node (lf 10805715081) (lf 126454307012636) (lf 10805715081) (lf 10805715081)) (node (lf 12282405043) (lf 98964503035956) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834406084) (lf 1130514568956166192) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3244301) (lf 7231952430489609371686) (lf 3244301) (lf 3244301))) (node (node (lf 8043492070650799079562) (lf 119860189937736) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12550824107) (lf 918844283602698312) (lf 12550824107) (lf 12550824107)) (node (lf 14832853149) (lf 7305631303900850290696) (lf 14832853149) (lf 14832853149)) (lf 3359035))) (node (node (node (lf 1597587) (lf 327691) (lf 1597587) (lf 1597587)) (node (lf 810742502000967812) (lf 85770363600924) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120453641) (lf 136347898544240) (lf 44535120453641) (lf 44535120453641)) (node (lf 129207851638955) (lf 6272613637970259607564) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112711552835717) (lf 963880280480464968) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062946280693907620) (lf 6862999537914772619308) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449731143) (lf 1130511268944838682) (lf 7449731143) (lf 7449731143)) (node (lf 7986667575) (lf 6125039693076896153626) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 819240) (lf 14161240211) (lf 14161240211)) (node (lf 1387139475112755220) (lf 1008906379606097974) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 135804116066455) (lf 134703462613062) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227927) (lf 828755795293700138) (lf 3227927) (lf 3227927))) (node (node (lf 121506840682645) (lf 123159530176596) (lf 121506840682645) (lf 121506840682645)) (node (lf 105565331505310) (lf 1053952272424058952) (lf 105565331505310) (lf 105565331505310)) (node (lf 105785658228184424664186958) (lf 6789149491433807593480) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3195211))) (node (node (node (lf 13221568645) (lf 15704612970) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981531652230) (lf 100062269456424) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 972888033719779464) (lf 137997836861448) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129856897103) (lf 828739302619283468) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 647199) (lf 116554944118795) (lf 647199) (lf 647199)) (node (lf 1433771) (lf 963864884968865836) (lf 1433771) (lf 1433771)) (node (lf 101553901350691461298487312) (lf 137999447474208) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1941725) (lf 747685504442744864) (lf 1941725) (lf 1941725))) (node (node (lf 954862087049461892) (lf 119858847760436) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16577405111) (lf 963872583295090746) (lf 16577405111) (lf 16577405111)) (node (lf 12691792317210438565960) (lf 7231754255613330292744) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3293473) (lf 7453367412465659838520) (lf 3293473) (lf 3293473))) (node (node (lf 1319071) (lf 14630764634) (lf 1319071) (lf 1319071)) (node (lf 14161584323) (lf 116556689080404) (lf 14161584323) (lf 14161584323)) (node (lf 123709823844512) (lf 792708306576998408) (lf 123709823844512) (lf 123709823844512)) (lf 3473749))) (node (node (node (lf 1630343) (lf 109955994943499) (lf 1630343) (lf 1630343)) (node (lf 58827831877675) (lf 109957874253864) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478226456714) (lf 1130534357749841932) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407344877742) (lf 7305739396888977145876) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1695919) (lf 1117021358502264843) (lf 1695919) (lf 1695919)) (node (lf 91882494582086001678942224) (lf 819754094939258932) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8043744303020015894674) (lf 1130512369261789222) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3219847) (lf 7231952429390097743908) (lf 3219847) (lf 3219847))) (node (node (lf 1269787) (lf 117660227125306) (lf 1269787) (lf 1269787)) (node (lf 66524279119913) (lf 8043735284817523802176) (lf 66524279119913) (lf 66524279119913)) (node (lf 1117015867454570696) (lf 7305586267904576503816) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3506477) (lf 972885277557784644) (lf 3506477) (lf 3506477))) (node (node (lf 123708011454621) (lf 16644030584) (lf 123708011454621) (lf 123708011454621)) (node (lf 117111478853827) (lf 117656200708182) (lf 117111478853827) (lf 117111478853827)) (node (lf 13208400238163494748198) (lf 891787498379329544) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3342687))))) (node (node (node (node (node (lf 90117) (lf 3506533) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 981870486713860124) (lf 1335331) (lf 1335331)) (node (lf 954875284611965122) (lf 1008926170010091610) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16040911047) (lf 972852292208951304) (lf 16040911047) (lf 16040911047))) (node (node (lf 79791760605864921497911300) (lf 123151745089547) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884532267569981440010) (lf 112156897542184) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921869) (lf 1130494775867523092) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211025) (lf 891794095449096212) (lf 7584211025) (lf 7584211025))) (node (node (lf 3288473613) (lf 94568469331996) (lf 3288473613) (lf 3288473613)) (node (lf 864788446912544912) (lf 7822284277342989189172) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531272257522515988) (lf 1130500274902138922) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3318163) (lf 7969885242734605287460) (lf 3318163) (lf 3318163))) (node (node (lf 50029859659795) (lf 12483280954) (lf 50029859659795) (lf 50029859659795)) (node (lf 106115288719541) (lf 8634058116775067467840) (lf 106115288719541) (lf 106115288719541)) (node (lf 1558295504352788506) (lf 6051225685288554807304) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260721) (lf 972886377472131142) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 8265060165114212745244) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023109831) (lf 1035951067114553440) (lf 127008023109831) (lf 127008023109831)) (node (lf 16644882632) (lf 7969660049559096819724) (lf 16644882632) (lf 16644882632))) (node (node (lf 1663115) (lf 94565516541963) (lf 1663115) (lf 1663115)) (node (lf 1351104630041640972) (lf 1053965465221333032) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1062970472097464460) (lf 1130512368188047382) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1859795) (lf 7305739397988488773654) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 11543085096) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 98964503134260) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 1130512370469748792) (lf 1761367) (lf 1761367)) (node (lf 3211535) (lf 828753597209968678) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236565) (lf 136352864600136) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953542839) (lf 963880278936961096) (lf 12953542839) (lf 12953542839)) (node (lf 14832803997) (lf 6272631650169745866760) (lf 14832803997) (lf 14832803997)) (lf 3178821))) (node (node (node (lf 1409359877) (lf 12885426187) (lf 1409359877) (lf 1409359877)) (node (lf 56628540153895) (lf 954857684640038952) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933703852041) (lf 1130491476527284232) (lf 48933703852041) (lf 48933703852041)) (node (lf 9224444022773874507946) (lf 7231862344203410636812) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 7527046286980775231620) (lf 1053952271081603083) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719403) (lf 819749696892747820) (lf 3288719403) (lf 3288719403)) (node (lf 130855776895174) (lf 137999044821018) (lf 130855776895174) (lf 130855776895174)) (node (lf 16577781943) (lf 6494001596149522546714) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981046450943836164) (lf 98967589650476) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1098979476296319124) (lf 1116992771199991862) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1108003719927611542) (lf 138002266046538) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195163) (lf 7305739412282139934768) (lf 3195163) (lf 3195163))) (node (node (lf 990878240020267148) (lf 136353669906516) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953526449) (lf 954875278705459276) (lf 12953526449) (lf 12953526449)) (node (lf 53332690018385) (lf 7969741112153366380552) (lf 53332690018385) (lf 53332690018385)) (lf 3457357))) (node (node (node (lf 13221666949) (lf 837755301926486044) (lf 13221666949) (lf 13221666949)) (node (lf 31339370061863) (lf 1035930175722176552) (lf 31339370061863) (lf 31339370061863)) (node (lf 99740291179273090748661770) (lf 1130488178260787212) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076833839) (lf 972854491232206860) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1302673) (lf 1053962166686400523) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 1008900881242652716) (lf 1450033) (lf 1450033)) (node (lf 6107586627) (lf 1130504672546062372) (lf 6107586627) (lf 6107586627)) (node (lf 1040481) (lf 828750298675085344) (lf 1040481) (lf 1040481))) (node (node (lf 10256632915856606773254) (lf 136351522422836) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282290327) (lf 1008908579568877626) (lf 12282290327) (lf 12282290327)) (node (lf 136903762043093) (lf 7305577260705321746440) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227943) (lf 7969885253729721565240) (lf 3227943) (lf 3227943))) (node (node (lf 53330676293661) (lf 15033417824) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161633475) (lf 116556689178708) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 7305739390291907379208) (lf 15504007363) (lf 15504007363)) (lf 3227993)))) (node (node (node (node (lf 155655) (lf 3441003) (lf 155655) (lf 155655)) (node (lf 11208532131) (lf 85770363011100) (lf 11208532131) (lf 11208532131)) (node (lf 954875284410613892) (lf 1008926171754922074) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407143526599) (lf 5534689831825006821388) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 900799099506311300) (lf 128649974317067) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129205167022243) (lf 116556688949288) (lf 129205167022243) (lf 129205167022243)) (node (lf 1495239061920104460) (lf 1130514567077117972) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1666396739890462770) (lf 972858889278717972) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5435957257) (lf 109961632350236) (lf 5435957257) (lf 5435957257)) (node (lf 105564995960976) (lf 900818889037381684) (lf 105564995960976) (lf 105564995960976)) (node (lf 119311307530437) (lf 1130514568553513002) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211529) (lf 6789194543922755797030) (lf 3211529) (lf 3211529))) (node (node (lf 85232590831888008332066826) (lf 128655746220096) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565532897460) (lf 9150639008433912496192) (lf 105565532897460) (lf 105565532897460)) (node (lf 1126020867820241050) (lf 7305604282303086018568) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3473717))) (node (node (node (lf 1204359) (lf 1105931) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 1008892085149630492) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466157489772093574) (lf 1117015861346893920) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1630363545429098538) (lf 6051207673089068548108) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 81000833945388945089052676) (lf 954868679756480523) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 1053968763756265512) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 1130534358420930582) (lf 5436465223) (lf 5436465223)) (node (lf 2040053) (lf 8781478923887937257494) (lf 2040053) (lf 2040053))) (node (node (lf 10403094675) (lf 12885426216) (lf 10403094675) (lf 10403094675)) (node (lf 6863008549520194945170) (lf 8486421108292781178934) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232641372183) (lf 138001058086968) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326223) (lf 882796792738512934) (lf 3326223) (lf 3326223))) (node (node (lf 1279039888305635340) (lf 123158993305676) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953510047) (lf 981894678385999944) (lf 12953510047) (lf 12953510047)) (node (lf 69825498701915) (lf 7305649318299359805448) (lf 69825498701915) (lf 69825498701915)) (lf 3162439))) (node (node (node (lf 2483134469) (lf 14630469643) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952419553286) (lf 1053936877918584872) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564270279) (lf 1130500272620437512) (lf 14564270279) (lf 14564270279)) (node (lf 130307833036972) (lf 747674510265991180) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 385041) (lf 1008918473160097803) (lf 385041) (lf 385041)) (node (lf 7449468971) (lf 8043645201829859950636) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 1130496975696117792) (lf 53331750395977) (lf 53331750395977)) (node (lf 16711884985) (lf 828747000140202010) (lf 16711884985) (lf 16711884985))) (node (node (lf 117110136283283) (lf 11543543852) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 8486421110491804434490) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 138004682096720) (lf 66526426882133) (lf 66526426882133)) (node (lf 3375389) (lf 8781478938181588418608) (lf 3375389) (lf 3375389))) (node (node (lf 2214846487) (lf 128657222615126) (lf 2214846487) (lf 2214846487)) (node (lf 106115221553312) (lf 963886876006727764) (lf 106115221553312) (lf 106115221553312)) (node (lf 53332287299617) (lf 6789167505832317108232) (lf 53332287299617) (lf 53332287299617)) (lf 3211601))) (node (node (node (lf 73735) (lf 1053928084040663068) (lf 73735) (lf 73735)) (node (lf 26940786647049) (lf 900825483422728232) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410416455883) (lf 1130496974353940492) (lf 120410416455883) (lf 120410416455883)) (node (lf 110620845065368920025317422) (lf 6789140490831622602772) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1433739) (lf 128649974808587) (lf 1433739) (lf 1433739)) (node (lf 62125695688745) (lf 1035922480751755308) (lf 62125695688745) (lf 62125695688745)) (node (lf 14295916739) (lf 137999715909668) (lf 14295916739) (lf 14295916739)) (node (lf 991297) (lf 7969885240535582031904) (lf 991297) (lf 991297))) (node (node (lf 84023517546408279781031942) (lf 123157516910646) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1515577) (lf 1053944574903140410) (lf 1515577) (lf 1515577)) (node (lf 123709622493385) (lf 5682272789415183171592) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162411) (lf 909828286107435064) (lf 3162411) (lf 3162411))) (node (node (lf 10625756967207516225552) (lf 15435956326) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 42336097181763) (lf 8634058128869695373398) (lf 42336097181763) (lf 42336097181763)) (node (lf 195719848542276) (lf 828737104535552008) (lf 195719848542276) (lf 195719848542276)) (lf 3440987)))) (node (node (node (node (lf 286731) (lf 3162479) (lf 286731) (lf 286731)) (node (lf 11476983971) (lf 7527091322972686172188) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 1035947769519194202) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805726941351) (lf 6124985642184786214924) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1138699) (lf 864785690750451723) (lf 1138699) (lf 1138699)) (node (lf 8633913990596238000266) (lf 117656200593448) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 112713566560397) (lf 1130488178931875862) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007219) (lf 6789095455934860443670) (lf 2007219) (lf 2007219))) (node (node (lf 9731940489) (lf 119857237147676) (lf 9731940489) (lf 9731940489)) (node (lf 3959857203) (lf 963869283820683316) (lf 3959857203) (lf 3959857203)) (node (lf 121510599237781) (lf 1130504673351368752) (lf 121510599237781) (lf 121510599237781)) (node (lf 3326217) (lf 7969786164642314584102) (lf 3326217) (lf 3326217))) (node (node (lf 120409073885339) (lf 112163608428616) (lf 120409073885339) (lf 120409073885339)) (node (lf 1531963) (lf 7822338331533634011208) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 6125039683181291503624) (lf 15101305051) (lf 15101305051)) (lf 3178809))) (node (node (node (lf 1335435) (lf 10470088732) (lf 1335435) (lf 1335435)) (node (lf 98967590576290) (lf 1035913684658733084) (lf 98967590576290) (lf 98967590576290)) (node (lf 48933166964805) (lf 126452293828710) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411962059) (lf 7305604284502109274124) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 95118293082253) (lf 918844280247222283) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577741) (lf 128651317035048) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989323) (lf 1130496975293464602) (lf 6375989323) (lf 6375989323)) (node (lf 8523800631) (lf 7969885235038023893014) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 14362001448) (lf 12013723795) (lf 12013723795)) (node (lf 1387139475112869908) (lf 8634058111277509328950) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 119311441649815) (lf 138001863278660) (lf 119311441649815) (lf 119311441649815)) (node (lf 3277077) (lf 91265773994022) (lf 3277077) (lf 3277077))) (node (node (lf 88521223397517) (lf 13691240524) (lf 88521223397517) (lf 88521223397517)) (node (lf 105565600006318) (lf 8634112164368642523208) (lf 105565600006318) (lf 105565600006318)) (node (lf 69825364451415) (lf 8781388844198808289288) (lf 69825364451415) (lf 69825364451415)) (lf 3293511))) (node (node (node (lf 9463472261) (lf 819211) (lf 9463472261) (lf 9463472261)) (node (lf 819750800901554310) (lf 1008905279020367912) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502109321) (lf 1130512367248523272) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856929871) (lf 7231952416195958210572) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 253959) (lf 1117004865827602443) (lf 253959) (lf 253959)) (node (lf 1450159) (lf 9150539918246993887276) (lf 1450159) (lf 1450159)) (node (lf 53331750363153) (lf 1130512368859136032) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056379) (lf 7305649331493499338784) (lf 2056379) (lf 2056379))) (node (node (lf 810733704834072708) (lf 109963242962996) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107957911) (lf 8043744288718243676218) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769429) (lf 6124949611188743929864) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211553) (lf 7969885249331675054128) (lf 3211553) (lf 3211553))) (node (node (lf 6375596055) (lf 123159932829786) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 9150566961834990714964) (lf 5033746499) (lf 5033746499)) (node (lf 123709823844512) (lf 7231916385199915925512) (lf 123709823844512) (lf 123709823844512)) (lf 3342673))) (node (node (node (lf 1122439) (lf 94560953106439) (lf 1122439) (lf 1122439)) (node (lf 32438747504683) (lf 918844280247222312) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314768067) (lf 1130514566540247052) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411994831) (lf 7453277320681902964756) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695879) (lf 126451354222603) (lf 1695879) (lf 1695879)) (node (lf 35737416572945) (lf 1116987273641852972) (lf 35737416572945) (lf 35737416572945)) (node (lf 14430134419) (lf 1103483074916057126) (lf 14430134419) (lf 14430134419)) (node (lf 3162371) (lf 747687703466000420) (lf 3162371) (lf 3162371))) (node (node (lf 963870385950048390) (lf 12214845494) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524279136297) (lf 900825486107148352) (lf 66524279136297) (lf 66524279136297)) (node (lf 9150593986187843240136) (lf 6493929528659879837704) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3309867) (lf 891820483728162884) (lf 3309867) (lf 3309867))) (node (node (lf 123708011454623) (lf 15704506474) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042086981) (lf 1008923970986836054) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 882780299124572168) (lf 1892455) (lf 1892455)) (lf 3244383)))) (node (node (node (node (lf 548899) (lf 3482023) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 837755301054070812) (lf 15235113123) (lf 15235113123)) (node (lf 113812943986883) (lf 119855224062042) (lf 113812943986883) (lf 113812943986883)) (node (lf 16711999689) (lf 7231790286609372577804) (lf 16711999689) (lf 16711999689))) (node (node (lf 614411) (lf 981879286095626284) (lf 614411) (lf 614411)) (node (lf 26941055131661) (lf 119854284357672) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 1130496975025029142) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023603) (lf 6494001593950499291158) (lf 2023603) (lf 2023603))) (node (node (lf 11879456905) (lf 128653330300956) (lf 11879456905) (lf 11879456905)) (node (lf 12550840499) (lf 1053941276368257076) (lf 12550840499) (lf 12550840499)) (node (lf 9003002018649834406036) (lf 138000521101360) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260685) (lf 7305739406784581795878) (lf 3260685) (lf 3260685))) (node (node (lf 8043618172539944263818) (lf 123158724870216) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12550824091) (lf 954873079682203720) (lf 12550824091) (lf 12550824091)) (node (lf 15101305045) (lf 720650712538939400) (lf 15101305045) (lf 15101305045)) (lf 3391803))) (node (node (node (lf 1597603) (lf 11543830572) (lf 1597603) (lf 1597603)) (node (lf 98967590576260) (lf 810742494416699432) (lf 98967590576260) (lf 98967590576260)) (node (lf 48933166964745) (lf 1130480481410842632) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224444023324234498250) (lf 7305631306099873546252) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 112711552966797) (lf 1008916274136809479) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062946280693907596) (lf 8043591158634331406380) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449862223) (lf 1103490770692259866) (lf 7449862223) (lf 7449862223)) (node (lf 16712130791) (lf 7305631313796454940698) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 15704342568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 1008906380545622070) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108004270019068102) (lf 138001997496390) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3277079) (lf 828755796233224234) (lf 3277079) (lf 3277079))) (node (node (lf 121506572181645) (lf 14227898452) (lf 121506572181645) (lf 121506572181645)) (node (lf 102266796621982) (lf 1117002666804641864) (lf 102266796621982) (lf 102266796621982)) (node (lf 105784551419033653416149022) (lf 7231871349203642138632) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244363))) (node (node (node (lf 10000375941) (lf 1106032) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 1053942375476805672) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 1130534357481406472) (lf 1663051) (lf 1663051)) (node (lf 62129856897071) (lf 828739303558807564) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 647215) (lf 1053958868151468043) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 963864886713696300) (lf 16040452267) (lf 16040452267)) (node (lf 101553901350691461298454544) (lf 1130534359092019232) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 137455329968348) (lf 7305676353091263610912) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 7822230220957683957892) (lf 12080414772) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107859607) (lf 8265123232001670463546) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900407449987498056) (lf 7305541231908302716936) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3326241) (lf 882806687403638840) (lf 3326241) (lf 3326241))) (node (node (lf 10671579287) (lf 126458870415456) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 1035944470044786772) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 7969786148149640167432) (lf 6913040483) (lf 6913040483)) (lf 3490133))) (node (node (node (lf 1122313) (lf 112159246352424) (lf 1122313) (lf 1122313)) (node (lf 58827831894059) (lf 109958679560232) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634058123378647646346) (lf 1130485979774369812) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1076488969238724782) (lf 828743700665794580) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7600842271574581133446) (lf 136347495825419) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 91882494649641645491191824) (lf 819754095744565300) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1744981) (lf 1130514568285077542) (lf 1744981) (lf 1744981)) (node (lf 3227907) (lf 7305739405685070168100) (lf 3227907) (lf 3227907))) (node (node (lf 32437673631771) (lf 119859250413626) (lf 32437673631771) (lf 32437673631771)) (node (lf 66524816023593) (lf 954868681635692608) (lf 66524816023593) (lf 66524816023593)) (node (lf 1794139) (lf 675614716265152520) (lf 1794139) (lf 1794139)) (node (lf 3522861) (lf 107758448410692) (lf 3522861) (lf 3522861))) (node (node (lf 123708011454609) (lf 774704900767809564) (lf 123708011454609) (lf 123708011454609)) (node (lf 117111747289283) (lf 1035945569556414550) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040911075) (lf 7969885227341442498568) (lf 16040911075) (lf 16040911075)) (lf 3514795))))) (node (node (node (node (node (lf 155653) (lf 3539301) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 1008892084880736284) (lf 2617548835) (lf 2617548835)) (node (lf 7822338331541218279556) (lf 8486511200076538052698) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911015) (lf 74773099577352) (lf 16040911015) (lf 16040911015))) (node (node (lf 9740205152083120300038) (lf 6711214091) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 102815948431523) (lf 112157702848552) (lf 102815948431523) (lf 102815948431523)) (node (lf 42336231399437) (lf 1130496974890811412) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856716849) (lf 7969885233938512265236) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435957261) (lf 98966515908636) (lf 5435957261) (lf 5435957261)) (node (lf 105564995961004) (lf 8633941016587685855284) (lf 105564995961004) (lf 105564995961004)) (node (lf 1531270608053633044) (lf 1130504672948715562) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3350935) (lf 972867685371740196) (lf 3350935) (lf 3350935))) (node (node (lf 50031738740763) (lf 109964048269376) (lf 50031738740763) (lf 50031738740763)) (node (lf 136901614297269) (lf 981890279399964736) (lf 136901614297269) (lf 136901614297269)) (node (lf 121510733373595) (lf 6125012661583527231496) (lf 121510733373595) (lf 121510733373595)) (lf 3309873))) (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 8265096193911231774748) (lf 55528357437477) (lf 55528357437477)) (node (lf 7896134315035445444742) (lf 1035951068054077536) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2031816) (lf 666609716973174796) (lf 2031816) (lf 2031816))) (node (node (lf 1155085) (lf 1116987273641295883) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 123152819290152) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062970472097415308) (lf 1130514567211335702) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1859763) (lf 828744800177422358) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 12080021544) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 7822284278442500816950) (lf 12282388627) (lf 12282388627)) (node (lf 52232775721031) (lf 1130514569493037112) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244303) (lf 8781478932684030279718) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236557) (lf 13422805064) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953542831) (lf 963880279876485192) (lf 12953542831) (lf 12953542831)) (node (lf 14832738461) (lf 6493992579054663139336) (lf 14832738461) (lf 14832738461)) (lf 3195205))) (node (node (node (lf 2483101701) (lf 13422878792) (lf 2483101701) (lf 2483101701)) (node (lf 88858040197222780681601030) (lf 981879282806915112) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119310502125765) (lf 1130493675550572552) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726093) (lf 6494001588452941152268) (lf 15906726093) (lf 15906726093))) (node (node (lf 139275) (lf 1117002666804314123) (lf 139275) (lf 139275)) (node (lf 3288719399) (lf 8043618180232095678508) (lf 3288719399) (lf 3288719399)) (node (lf 53331750412361) (lf 1130534358689366042) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577650871) (lf 6789149501329412243482) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981059645083369476) (lf 102266124582956) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9002839869819446395028) (lf 100064014762038) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 1130534361910591562) (lf 1777753) (lf 1777753)) (node (lf 3244315) (lf 7453313364872084783152) (lf 3244315) (lf 3244315))) (node (node (lf 990879889489035404) (lf 14228111444) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12953526433) (lf 963882477154910284) (lf 12953526433) (lf 12953526433)) (node (lf 53332690018337) (lf 747672311242735624) (lf 53332690018337) (lf 53332690018337)) (lf 3490125))) (node (node (node (lf 13221798021) (lf 954848888546885643) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663433) (lf 1053944574500093992) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385855918090) (lf 1130491476795719692) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438324303) (lf 6125012668180596998164) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1433745) (lf 123152013983755) (lf 1433745) (lf 1433745)) (node (lf 26941189365801) (lf 1008900882047959084) (lf 26941189365801) (lf 26941189365801)) (node (lf 6107586579) (lf 1130511269615927332) (lf 6107586579) (lf 6107586579)) (node (lf 1040449) (lf 7305793446681575456800) (lf 1040449) (lf 1040449))) (node (node (lf 10256777031044682629126) (lf 12080627764) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16577388711) (lf 8634112156672061128762) (lf 16577388711) (lf 16577388711)) (node (lf 123709622509769) (lf 666607517010395144) (lf 123709622509769) (lf 123709622509769)) (node (lf 3260711) (lf 891813887597920312) (lf 3260711) (lf 3260711))) (node (node (lf 10625612834976808796176) (lf 15704342628) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235375299) (lf 1117009264277127252) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 7453313342881852227592) (lf 15504007331) (lf 15504007331)) (lf 3277145)))) (node (node (node (node (lf 286727) (lf 3457387) (lf 286727) (lf 286727)) (node (lf 11476967587) (lf 7084324429206577840156) (lf 11476967587) (lf 11476967587)) (node (lf 954875284611965060) (lf 119855223963738) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 131407143526567) (lf 5682263784414951669772) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 109960357789828) (lf 128652189450280) (lf 109960357789828) (lf 109960357789828)) (node (lf 6862972516324592599178) (lf 1008923970718318632) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495237412451287052) (lf 137998642053140) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056437) (lf 81370169344020) (lf 2056437) (lf 2056437))) (node (node (lf 3288604689) (lf 112160655638556) (lf 3288604689) (lf 3288604689)) (node (lf 105564995944592) (lf 900818889976905780) (lf 105564995944592) (lf 105564995944592)) (node (lf 119311307530389) (lf 138000118448170) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227913) (lf 7231916401692590342182) (lf 3227913) (lf 3227913))) (node (node (lf 85232590957988797898440714) (lf 12885819456) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 136351858475188) (lf 1116998268758130752) (lf 136351858475188) (lf 136351858475188)) (node (lf 1126020867820175514) (lf 693629114774667272) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3506485))) (node (node (node (lf 1335431) (lf 9060024331) (lf 1335431) (lf 1335431)) (node (lf 99517413499043) (lf 85770363502620) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466157489704943750) (lf 128650377511012) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1630363545428901930) (lf 7231799293808627335180) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 81000834017446539126980612) (lf 1008911876090232843) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 126451354222632) (lf 130303739125925) (lf 130303739125925)) (node (lf 6376005711) (lf 1130491477735243802) (lf 6376005711) (lf 6376005711)) (node (lf 2007253) (lf 7305793441184017317910) (lf 2007253) (lf 2007253))) (node (node (lf 12013707411) (lf 13422362664) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 954863184077553718) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 1130534360702631992) (lf 119311441748167) (lf 119311441748167)) (node (lf 3178773) (lf 891803991053746214) (lf 3178773) (lf 3178773))) (node (node (lf 1279038238836817932) (lf 13691027532) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12550856879) (lf 8634085142770878251080) (lf 12550856879) (lf 12550856879)) (node (lf 69825498701911) (lf 7453223270889304653832) (lf 69825498701911) (lf 69825498701911)) (lf 3211591))) (node (node (node (lf 4630618117) (lf 15033171975) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 94565516541992) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502125705) (lf 1130504670667014152) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 7231889365801174908940) (lf 1957999) (lf 1957999))) (node (node (lf 647185) (lf 112156897542155) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 8633941012189639344172) (lf 7449468967) (lf 7449468967)) (node (lf 62127843418185) (lf 1130500274231050272) (lf 62127843418185) (lf 62127843418185)) (node (lf 1121531563521802424) (lf 7305793443383040573466) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 99516339626117) (lf 11543642156) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772698647) (lf 8633995063081749282874) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348809) (lf 138004682096734) (lf 53332287348809) (lf 53332287348809)) (node (lf 3490077) (lf 7305793455477668479024) (lf 3490077) (lf 3490077))) (node (node (lf 6375612447) (lf 14362214486) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 9150548947436481200212) (lf 1597507) (lf 1597507)) (node (lf 6510223393) (lf 7231889363602151653384) (lf 6510223393) (lf 6510223393)) (lf 3244369))) (node (node (node (lf 188423) (lf 85771236016156) (lf 188423) (lf 188423)) (node (lf 31338833158153) (lf 1053947873035026472) (lf 31338833158153) (lf 31338833158153)) (node (lf 129206509478091) (lf 1130500272888872972) (lf 129206509478091) (lf 129206509478091)) (node (lf 110621361578709332567638062) (lf 6789149498030877360148) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1695883) (lf 7517011979) (lf 1695883) (lf 1695883)) (node (lf 62126769446959) (lf 1053936878321745964) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916691) (lf 1130534359360454692) (lf 14295916691) (lf 14295916691)) (node (lf 925793) (lf 6494001601647080685604) (lf 925793) (lf 925793))) (node (node (lf 118209782145171) (lf 128655075131446) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953558581) (lf 1053944575842664506) (lf 35737953558581) (lf 35737953558581)) (node (lf 136904298930389) (lf 5903633718300100444168) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195179) (lf 972878680488017976) (lf 3195179) (lf 3195179))) (node (node (lf 10625756967207516209168) (lf 15436071014) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 46734412161093) (lf 981902374027870294) (lf 46734412161093) (lf 46734412161093)) (node (lf 195719848542244) (lf 8781478916191355863048) (lf 195719848542244) (lf 195719848542244)) (lf 3473755)))) (node (node (node (node (lf 548875) (lf 3285391) (lf 548875) (lf 548875)) (node (lf 12013854883) (lf 8633895967397272535068) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 1053962167089184858) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 6272559594774731063308) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 106507) (lf 918828887084204043) (lf 106507) (lf 106507)) (node (lf 8633913991695749628042) (lf 1008926169741606952) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121509793849485) (lf 1130491477466808342) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056439) (lf 6051252714582900473878) (lf 2056439) (lf 2056439))) (node (node (lf 10805715085) (lf 123155772080156) (lf 10805715085) (lf 10805715085)) (node (lf 3557187619) (lf 981883682330198068) (lf 3557187619) (lf 3557187619)) (node (lf 119311307415701) (lf 1130511270421233712) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178765) (lf 792724800190939174) (lf 3178765) (lf 3178765))) (node (node (lf 120409073868947) (lf 116561655005256) (lf 120409073868947) (lf 120409073868947)) (node (lf 172627285393450) (lf 8265060189303468556360) (lf 172627285393450) (lf 172627285393450)) (node (lf 14832853205) (lf 6789122469836043321352) (lf 14832853205) (lf 14832853205)) (lf 3227961))) (node (node (node (lf 1597579) (lf 10469212171) (lf 1597579) (lf 1597579)) (node (lf 94569074278532) (lf 1053928082228723740) (lf 94569074278532) (lf 94569074278532)) (node (lf 40136939708425) (lf 1117021358502314090) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411962027) (lf 6051252709085342334988) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112710479126669) (lf 954873077803057163) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739076749) (lf 8456634408) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731147) (lf 1130500273828397082) (lf 7449731147) (lf 7449731147)) (node (lf 7986798679) (lf 972859988790345750) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 14630469672) (lf 14161207443) (lf 14161207443)) (node (lf 11363446580124630417428) (lf 9150566945342316298294) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 135804250415255) (lf 1130534361507938372) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162391) (lf 6789194546121779052586) (lf 3162391) (lf 3162391))) (node (node (lf 86322065875085) (lf 117661971955796) (lf 86322065875085) (lf 86322065875085)) (node (lf 105565600006302) (lf 1035937872975020104) (lf 105565600006302) (lf 105565600006302)) (node (lf 69825364451359) (lf 6272640657369000624136) (lf 69825364451359) (lf 69825364451359)) (lf 3342663))) (node (node (node (lf 10000343173) (lf 15704580202) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583015338118) (lf 98963563118632) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490495625) (lf 1130514566271811592) (lf 13490495625) (lf 13490495625)) (node (lf 62129856929839) (lf 7305739392490930634764) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 385031) (lf 963886877550231636) (lf 385031) (lf 385031)) (node (lf 16040468655) (lf 8043744281021662281772) (lf 16040468655) (lf 16040468655)) (node (lf 101553310987325458780586000) (lf 1130514567882424352) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056429) (lf 6789149504627947126816) (lf 2056429) (lf 2056429))) (node (node (lf 954848892909928580) (lf 116560312827956) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416639143) (lf 8265105217603160948794) (lf 12416639143) (lf 12416639143)) (node (lf 66526426865737) (lf 6493884492663606050824) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244321) (lf 972874282441506864) (lf 3244321) (lf 3244321))) (node (node (lf 10805829787) (lf 128657491050586) (lf 10805829787) (lf 10805829787)) (node (lf 13356277955) (lf 1008922872280514644) (lf 13356277955) (lf 13356277955)) (node (lf 15101296800) (lf 7305703361494888349704) (lf 15101296800) (lf 15101296800)) (lf 3375445))) (node (node (node (lf 1237127) (lf 94560953106443) (lf 1237127) (lf 1237127)) (node (lf 58827026571307) (lf 954873077803057192) (lf 58827026571307) (lf 58827026571307)) (node (lf 8043708269824413548682) (lf 137998105182220) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411994799) (lf 8781442893991406600212) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1433759) (lf 126452293746699) (lf 1433759) (lf 1433759)) (node (lf 62126769446953) (lf 94566456623148) (lf 62126769446953) (lf 62126769446953)) (node (lf 14698569923) (lf 1130504672680280102) (lf 14698569923) (lf 14698569923)) (node (lf 3187075) (lf 7305676355290286866468) (lf 3187075) (lf 3187075))) (node (node (lf 963870386419851398) (lf 112162668904506) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 35737953542185) (lf 900825487046672448) (lf 35737953542185) (lf 35737953542185)) (node (lf 1008925627905638600) (lf 6789077433839769534472) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3375405) (lf 7969885260326791331908) (lf 3375405) (lf 3375405))) (node (node (lf 106113677893777) (lf 16643981424) (lf 106113677893777) (lf 106113677893777)) (node (lf 97926090784102505085681668) (lf 1008923972731666518) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029808136231) (lf 882780300064096264) (lf 61029808136231) (lf 61029808136231)) (lf 3277151)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359091) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 8043645193033766928412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118211393167559) (lf 1117012562812010586) (lf 118211393167559) (lf 118211393167559)) (node (lf 2031846) (lf 7305577262904345001996) (lf 2031846) (lf 2031846))) (node (node (lf 1155211) (lf 94564711235595) (lf 1155211) (lf 1155211)) (node (lf 24741897609229) (lf 1117012562409111592) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472097464516) (lf 1130500273559961622) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2056419) (lf 6789149499130388987926) (lf 2056419) (lf 2056419))) (node (node (lf 11879587985) (lf 10469900316) (lf 11879587985) (lf 11879587985)) (node (lf 12148170915) (lf 9150639001836842729524) (lf 12148170915) (lf 12148170915)) (node (lf 9002984002601856041108) (lf 138000521216048) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293453) (lf 7453313359374526644262) (lf 3293453) (lf 3293453))) (node (node (lf 8043618171440365453450) (lf 13422592072) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12550758555) (lf 954873080621727816) (lf 12550758555) (lf 12550758555)) (node (lf 15101305037) (lf 7969714090555602108424) (lf 15101305037) (lf 15101305037)) (lf 3440955))) (node (node (node (lf 7158066364012550996100) (lf 11543085067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 819749693805658152) (lf 1368103) (lf 1368103)) (node (lf 48933703852101) (lf 1130484879457419272) (lf 48933703852101) (lf 48933703852101)) (node (lf 9224444023324234498218) (lf 720652911562194956) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 6346382602072256233604) (lf 1008916276754251848) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062944631225090188) (lf 8264952087519248678956) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13893198023) (lf 1130512368456482842) (lf 13893198023) (lf 13893198023)) (node (lf 16712130775) (lf 720660608143589402) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 917544) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 8634112154473037873206) (lf 99517816152213) (lf 99517816152213)) (node (lf 972895731106496662) (lf 138001997611078) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3293463) (lf 882798990822244394) (lf 3293463) (lf 3293463))) (node (node (lf 720662262378037388) (lf 126458065109076) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1581121) (lf 109959619412040) (lf 1581121) (lf 1581121)) (node (lf 105785658228184424664121374) (lf 7305658325498614562824) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3260747))) (node (node (node (lf 11074117765) (lf 917515) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663461) (lf 100064014286888) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979623499) (lf 1103463281961631756) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574767) (lf 882782498147827724) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 81605370723245044590002182) (lf 1117009263874179083) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433767) (lf 8634058105779951190060) (lf 1433767) (lf 1433767)) (node (lf 5839167571) (lf 1130494776941264932) (lf 5839167571) (lf 5839167571)) (node (lf 8523735135) (lf 7305703374689027883040) (lf 8523735135) (lf 8523735135))) (node (node (lf 954862087519248516) (lf 126455917625396) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12282388647) (lf 8634058113476532584506) (lf 12282388647) (lf 12282388647)) (node (lf 12691900407449987481672) (lf 7453115184498247565320) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3195173) (lf 882806688343162936) (lf 3195173) (lf 3195173))) (node (node (lf 1302683) (lf 128657893703776) (lf 1302683) (lf 1302683)) (node (lf 13624729795) (lf 9150639019429028773972) (lf 13624729795) (lf 13624729795)) (node (lf 7181475939) (lf 792708307516522504) (lf 7181475939) (lf 7181475939)) (lf 3539285))) (node (node (node (lf 40134926016521) (lf 112155286634507) (lf 40134926016521) (lf 40134926016521)) (node (lf 90067113590792198824411146) (lf 109959619084328) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058124478159274122) (lf 1130488178797658132) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407344681134) (lf 828743701605318676) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1187857) (lf 8456634379) (lf 1187857) (lf 1187857)) (node (lf 91882494649641645491159056) (lf 837768494254080052) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 46734814781461) (lf 137999850012710) (lf 46734814781461) (lf 46734814781461)) (node (lf 3252619) (lf 828752496758816804) (lf 3252619) (lf 3252619))) (node (node (lf 32437539397651) (lf 123157785346106) (lf 32437539397651) (lf 32437539397651)) (node (lf 11511056563710617616424) (lf 9150539929242110165056) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 52232909840411) (lf 7969669054559328321544) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178801) (lf 972885277960503364) (lf 3178801) (lf 3178801))) (node (node (lf 864779649745649808) (lf 810733698323644444) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 117111747322053) (lf 1053959968065929302) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007367) (lf 891787499318853640) (lf 15504007367) (lf 15504007367)) (lf 3375461))))) (node (node (node (node (node (lf 286725) (lf 3359079) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 1053928081825529884) (lf 2885984291) (lf 2885984291)) (node (lf 918844288368394372) (lf 8634085152666482901082) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16577781959) (lf 1071931485487497224) (lf 16577781959) (lf 16577781959))) (node (node (lf 79174032212100) (lf 126450682626059) (lf 79174032212100) (lf 79174032212100)) (node (lf 129204227498147) (lf 116554944118824) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388872717) (lf 1130500273425743892) (lf 44535388872717) (lf 44535388872717)) (node (lf 811091) (lf 891794096388620308) (lf 811091) (lf 811091))) (node (node (lf 2214731785) (lf 100066027552796) (lf 2214731785) (lf 2214731785)) (node (lf 97318457409680) (lf 9150449850652492824628) (lf 97318457409680) (lf 97318457409680)) (node (lf 1531272257522401300) (lf 1130511270018580522) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3416479) (lf 6494019617145101828134) (lf 3416479) (lf 3416479))) (node (node (lf 50031738707987) (lf 116561118134336) (lf 50031738707987) (lf 50031738707987)) (node (lf 136902151184567) (lf 9150566950839874437184) (lf 136902151184567) (lf 136902151184567)) (node (lf 120410684874907) (lf 6493947543058389352456) (lf 120410684874907) (lf 120410684874907)) (lf 3375413))) (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 8634058096983858167836) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486430125394151096454) (lf 1117015860944175200) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 8781316788803793485836) (lf 1925227) (lf 1925227))) (node (node (lf 42334217805837) (lf 1053944576715079738) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292621) (lf 7517012008) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 137998776270870) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 7969822184643240591382) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 12214255656) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 864791192469504054) (lf 12550824099) (lf 12550824099)) (node (lf 52232775720983) (lf 134702523088952) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260687) (lf 7305793449980110340134) (lf 3260687) (lf 3260687))) (node (node (lf 15944730714125) (lf 116561923440716) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953542815) (lf 8265123239698251857992) (lf 12953542815) (lf 12953542815)) (node (lf 8265136760400524181660) (lf 6789140484234552836104) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3227973))) (node (node (node (lf 4630585349) (lf 14227767307) (lf 4630585349) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 1008900880973791272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512069) (lf 1130494775062216712) (lf 13490512069) (lf 13490512069)) (node (lf 15906726061) (lf 6789149493632830849036) (lf 15906726061) (lf 15906726061))) (node (node (lf 139271) (lf 954875276826345483) (lf 139271) (lf 139271)) (node (lf 7449485359) (lf 7379562415175108132908) (lf 7449485359) (lf 7449485359)) (node (lf 62127843434569) (lf 1130493677161185312) (lf 62127843434569) (lf 62127843434569)) (node (lf 2039929) (lf 7231952423892539605018) (lf 2039929) (lf 2039929))) (node (node (lf 10182981059645553156100) (lf 105564659515436) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1098977826827436180) (lf 7896071256936496496698) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287348821) (lf 134704670638160) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277083) (lf 828759093828583472) (lf 3277083) (lf 3277083))) (node (node (lf 1302559) (lf 119861129461846) (lf 1302559) (lf 1302559)) (node (lf 12953460897) (lf 1008918473428697164) (lf 12953460897) (lf 12953460897)) (node (lf 6510338129) (lf 8781397851398063046664) (lf 6510338129) (lf 6510338129)) (lf 3539277))) (node (node (node (lf 7231862348606289805445) (lf 981870490002604060) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31338833174537) (lf 102262098051112) (lf 31338833174537) (lf 31338833174537)) (node (lf 99740291233317385788735498) (lf 1130493675819008012) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324271) (lf 6125039689778361270292) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1695889) (lf 1053965465221333003) (lf 1695889) (lf 1695889)) (node (lf 35737416622125) (lf 8634112148975479734316) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430150867) (lf 1130512369127571492) (lf 14430150867) (lf 14430150867)) (node (lf 991345) (lf 882793493264105504) (lf 991345) (lf 991345))) (node (node (lf 10256777044238822162438) (lf 109963377180726) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16577388695) (lf 1035930176393625658) (lf 16577388695) (lf 16577388695)) (node (lf 136904298930391) (lf 7969660047360073564168) (lf 136904298930391) (lf 136904298930391)) (node (lf 3309863) (lf 8781541992974418231352) (lf 3309863) (lf 3309863))) (node (node (lf 10625756950164884652048) (lf 917604) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8338874188302428700867) (lf 8265123247394833252438) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442819) (lf 828737103596027912) (lf 15772442819) (lf 15772442819)) (lf 3342681)))) (node (node (node (node (lf 548871) (lf 3506539) (lf 548871) (lf 548871)) (node (lf 12013838499) (lf 8043555121041219354652) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 8634112174264247173210) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 5903624713299868942348) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 109960827576454) (lf 810742499986800684) (lf 109960827576454) (lf 109960827576454)) (node (lf 8633859947400709554314) (lf 1053959967663112232) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495239061920055308) (lf 137998642167828) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2007267) (lf 6051225692985136201750) (lf 2007267) (lf 2007267))) (node (node (lf 5436088337) (lf 116558702215196) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 954862084565925940) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 138000118562858) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260681) (lf 7453277330577507614758) (lf 3260681) (lf 3260681))) (node (node (lf 85232590957989897410068490) (lf 136352327729216) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136352328261814) (lf 105561572900928) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224362949183415074970) (lf 693629115714191368) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3522869))) (node (node (node (lf 1597575) (lf 117656804573195) (lf 1597575) (lf 1597575)) (node (lf 99517413499013) (lf 8634112140179386712092) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 8456634468) (lf 1646665) (lf 1646665)) (node (lf 1630361895557480490) (lf 6125012663782550487052) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 81000834017453136398098442) (lf 105559827677195) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 97318390243469) (lf 126452293746728) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 1130493676758532122) (lf 7449747535) (lf 7449747535)) (node (lf 2007221) (lf 882787995705966614) (lf 2007221) (lf 2007221))) (node (node (lf 14161191059) (lf 13690830888) (lf 14161191059) (lf 14161191059)) (node (lf 31339638464533) (lf 9150539923744552026166) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748119) (lf 1103490773510832196) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195157) (lf 7969885243834116915238) (lf 3195157) (lf 3195157))) (node (node (lf 1279039888305586188) (lf 13691125836) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12550856863) (lf 1008916276150272072) (lf 12550856863) (lf 12550856863)) (node (lf 53332690001951) (lf 738665111048454152) (lf 53332690001951) (lf 53332690001951)) (lf 3227975))) (node (node (node (lf 2483200005) (lf 15033491552) (lf 2483200005) (lf 2483200005)) (node (lf 127005875298467) (lf 94566456066088) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490512009) (lf 1130511267736879112) (lf 13490512009) (lf 13490512009)) (node (lf 62129856929895) (lf 765688907835981836) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 253963) (lf 1053954470104891403) (lf 253963) (lf 253963)) (node (lf 11879702699) (lf 864785694911365164) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192781) (lf 1130504672277626912) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056427) (lf 891797393983979546) (lf 2056427) (lf 2056427))) (node (node (lf 117110136348821) (lf 11543756844) (lf 117110136348821) (lf 117110136348821)) (node (lf 11437512781245968695334) (lf 918836587021303866) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 66526426882121) (lf 5460866824533992112136) (lf 66526426882121) (lf 66526426882121)) (node (lf 3522845) (lf 882802289357127728) (lf 3522845) (lf 3522845))) (node (node (lf 2080595991) (lf 136353804124246) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 963886876946251860) (lf 4765294659) (lf 4765294659)) (node (lf 123709890961569) (lf 765686708812726280) (lf 123709890961569) (lf 123709890961569)) (lf 3260753))) (node (node (node (lf 319495) (lf 1116978477548142603) (lf 319495) (lf 319495)) (node (lf 31339370061833) (lf 105560632983592) (lf 31339370061833) (lf 31339370061833)) (node (lf 120410282221763) (lf 1130504670935449612) (lf 120410282221763) (lf 120410282221763)) (node (lf 110621361578709332299202606) (lf 6494019607249497178132) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1302663) (lf 136347495727115) (lf 1302663) (lf 1302663)) (node (lf 26941055115281) (lf 9150638997438796218412) (lf 26941055115281) (lf 26941055115281)) (node (lf 14698602707) (lf 1130496976098770982) (lf 14698602707) (lf 14698602707)) (node (lf 925761) (lf 6789149506826970382372) (lf 925761) (lf 925761))) (node (node (lf 819742003734659206) (lf 12214730806) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 31339772813353) (lf 102263038017594) (lf 31339772813353) (lf 31339772813353)) (node (lf 136903762026697) (lf 6051207670890045292552) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244331) (lf 101161378644024) (lf 3244331) (lf 3244331))) (node (node (lf 106113677910173) (lf 15704391786) (lf 106113677910173) (lf 106113677910173)) (node (lf 55530505183301) (lf 9150566962934502342742) (lf 55530505183301) (lf 55530505183301)) (node (lf 1603336999258325028) (lf 7305793433487435923464) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3162463)))) (node (node (node (node (lf 286739) (lf 3309935) (lf 286739) (lf 286739)) (node (lf 15235080355) (lf 819740901605031964) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768226848774) (lf 1053962168028708954) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805189808295) (lf 6493920523659648335884) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 221195) (lf 954857684640038923) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 1035947767908483112) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 1130493676490096662) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023651) (lf 6125039690877872898070) (lf 2023651) (lf 2023651))) (node (node (lf 11879456909) (lf 10469802012) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 1008905279289163828) (lf 3959873587) (lf 3959873587)) (node (lf 121510330671253) (lf 1130512369932877872) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195149) (lf 8781442903887011250214) (lf 3195149) (lf 3195149))) (node (node (lf 6862900449933387776138) (lf 117661166649416) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 172627285393434) (lf 918844282663174216) (lf 172627285393434) (lf 172627285393434)) (node (lf 14832853197) (lf 7231844327605877866504) (lf 14832853197) (lf 14832853197)) (lf 3277113))) (node (node (node (lf 1335443) (lf 1105960) (lf 1335443) (lf 1335443)) (node (lf 98967120789636) (lf 1053928083168247836) (lf 98967120789636) (lf 98967120789636)) (node (lf 48933703852103) (lf 128651317084266) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411765419) (lf 6125039685380314759180) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112711552868493) (lf 963880277192015879) (lf 112711552868493) (lf 112711552868493)) (node (lf 792728653582860428) (lf 6715425585324827770924) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989319) (lf 1130504671874973722) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 82469680971798) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 15033172008) (lf 12013756563) (lf 12013756563)) (node (lf 1387137825643986964) (lf 1008906378800791606) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 118211661586583) (lf 1130514570432561222) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211543) (lf 7305703380186586021930) (lf 3211543) (lf 3211543))) (node (node (lf 88521223348365) (lf 119860995244116) (lf 88521223348365) (lf 88521223348365)) (node (lf 105565599940766) (lf 1035937873914544200) (lf 105565599940766) (lf 105565599940766)) (node (lf 69825364418591) (lf 6494001586253917896712) (lf 69825364418591) (lf 69825364418591)) (lf 3162443))) (node (node (node (lf 11074084997) (lf 15704342539) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981061849222) (lf 98964502642728) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564270217) (lf 137997836746760) (lf 14564270217) (lf 14564270217)) (node (lf 69826572574823) (lf 7453313345080875483148) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 385055) (lf 1008922871206674443) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 8265105209906579554348) (lf 11745452199) (lf 11745452199)) (node (lf 101553901283135817486237712) (lf 137999447359520) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056413) (lf 7305658338692754096160) (lf 2056413) (lf 2056413))) (node (node (lf 954862087519248530) (lf 117659824472116) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12416639127) (lf 8634040099078023069754) (lf 12416639127) (lf 12416639127)) (node (lf 66526963769417) (lf 6789032397843495747592) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277089) (lf 7305793459875714990136) (lf 3277089) (lf 3277089))) (node (node (lf 10805829783) (lf 14630649946) (lf 10805829783) (lf 10805829783)) (node (lf 13624713411) (lf 1008922873220038740) (lf 13624713411) (lf 13624713411)) (node (lf 15101264032) (lf 7453277314084833198088) (lf 15101264032) (lf 15101264032)) (lf 3424597))) (node (node (node (lf 1368199) (lf 94567328481320) (lf 1368199) (lf 1368199)) (node (lf 58826892337187) (lf 1008916274136809512) (lf 58826892337187) (lf 58826892337187)) (node (lf 8634004080183119200394) (lf 137998105296908) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407344877774) (lf 7231952420594004721684) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1695903) (lf 128650377510923) (lf 1695903) (lf 1695903)) (node (lf 91880723694654925561987088) (lf 8043600170231632674868) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698569875) (lf 1130511269750145062) (lf 14698569875) (lf 14698569875)) (node (lf 3195139) (lf 6789194542823244169252) (lf 3195139) (lf 3195139))) (node (node (lf 7896026205551422750854) (lf 116560715481146) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 66524816023605) (lf 7896161332227578953792) (lf 66524816023605) (lf 66524816023605)) (node (lf 1117012018962530504) (lf 7231799291609604079624) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3440941) (lf 891820484667686980) (lf 3440941) (lf 3440941))) (node (node (lf 123705863938193) (lf 1032304) (lf 123705863938193) (lf 123705863938193)) (node (lf 97926681079912863791333380) (lf 117655261184086) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13208400242012121219110) (lf 8781532959386884407304) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3506547) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 900805695837372444) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 123152819322976) (lf 127008023060679) (lf 127008023060679)) (node (lf 1884360) (lf 7453151215494289850380) (lf 1884360) (lf 1884360))) (node (node (lf 1269899) (lf 1053936877918584843) (lf 1269899) (lf 1269899)) (node (lf 26941055082509) (lf 119855223881768) (lf 26941055082509) (lf 26941055082509)) (node (lf 990904631520952460) (lf 1130504671606538262) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056403) (lf 7305658333195195957270) (lf 2056403) (lf 2056403))) (node (node (lf 792721505079361672) (lf 136349911810076) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12148170899) (lf 1053941277307781172) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 1130534360165761072) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326221) (lf 828753596270444582) (lf 3326221) (lf 3326221))) (node (node (lf 8043618172539877081226) (lf 128656283091016) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 102816351084699) (lf 8043744296414825070664) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101304989) (lf 720650713478463496) (lf 15101304989) (lf 15101304989)) (lf 3350935))) (node (node (node (lf 1089541) (lf 12080021515) (lf 1089541) (lf 1089541)) (node (lf 30239321546787) (lf 837764092583575592) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535120437257) (lf 1130485978969063432) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 6125057699778824273932) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7526974222789667537028) (lf 1008916274136809483) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062946280693858444) (lf 810742498443296812) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714443) (lf 1130514567479771162) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 6125057707475405668378) (lf 16712130743) (lf 16712130743))) (node (node (lf 46732801187861) (lf 16643981352) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 1053942375879884854) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108004270019068054) (lf 1130534361642156102) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3326231) (lf 891806190077001770) (lf 3326231) (lf 3326231))) (node (node (lf 990879889489084564) (lf 128657088397396) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35737953509409) (lf 1117002667207360584) (lf 35737953509409) (lf 35737953509409)) (node (lf 105785658228184424395685918) (lf 7453232278088559411208) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3342667))) (node (node (node (lf 13221601413) (lf 16644104312) (lf 13221601413) (lf 13221601413)) (node (lf 31338833174565) (lf 981886979388424232) (lf 31338833174565) (lf 31338833174565)) (node (lf 58829979607107) (lf 1130484879725854732) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324327) (lf 891789697402585100) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187979) (lf 1008923973335646294) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 981879284283686956) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 1130496975964553252) (lf 6107603027) (lf 6107603027)) (node (lf 1040505) (lf 7305739403486046912544) (lf 1040505) (lf 1040505))) (node (node (lf 1237015) (lf 128654940913716) (lf 1237015) (lf 1237015)) (node (lf 12282388631) (lf 981886980865081402) (lf 12282388631) (lf 12282388631)) (node (lf 123709622509781) (lf 630578719991365640) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162407) (lf 8781532985775163473976) (lf 3162407) (lf 3162407))) (node (node (lf 1302679) (lf 15033303136) (lf 1302679) (lf 1302679)) (node (lf 14161600707) (lf 1053958869493825620) (lf 14161600707) (lf 14161600707)) (node (lf 7181492323) (lf 8781442887394336833544) (lf 7181492323) (lf 7181492323)) (lf 3178841))) (node (node (node (lf 9740061023700435124228) (lf 117656804573224) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 90068884478223274941366282) (lf 954875276826345512) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 1130491477332590612) (lf 1679437) (lf 1679437)) (node (lf 131407076245678) (lf 8781478922788425629716) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1140957193) (lf 136347898544139) (lf 1140957193) (lf 1140957193)) (node (lf 106114751783085) (lf 837768495193604148) (lf 106114751783085) (lf 106114751783085)) (node (lf 48933972254741) (lf 137999850127398) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260675) (lf 882795692287361060) (lf 3260675) (lf 3260675))) (node (node (lf 50029725442067) (lf 128655343566906) (lf 50029725442067) (lf 50029725442067)) (node (lf 11511308769138242404404) (lf 954868682575216704) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1558297154224275530) (lf 675614717204676616) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211569) (lf 972886377069412422) (lf 3211569) (lf 3211569))) (node (node (lf 1008894837821505680) (lf 837755296490520604) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 117111478853765) (lf 1117010363386036310) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007335) (lf 8781541966586139164680) (lf 15504007335) (lf 15504007335)) (lf 3424613))))))
set_option maxRecDepth 524288 in
private def p36608 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20943a8505f8da60edc07d83bd094e41760f2905b81ba416680c8750a0af405c66d4ff7805240f41a58cdb20521b4c3508695195601b41b482dd076e0ef41e58ff702c61cd437a875120aa079407e8306a0ab06848298cc5202a069408b8c78a0a71b4c3689051813e066a80ad015034a027463c503d8da60ecc1dd82d3079524a6350869500ea01dc1b4900c805340d468886d3125200a4015807301c203bc0788ff118b60edc8248cc50786336c80a904b1a3d24a63698929209240f468f83c3076e038c18150498da607641e283b6a07b40d468880d3053233b414d8c7900ba027416189290da61b4466d90292092316c82581a1017a038c805819b06960d5c1aa8cc51956340409382092079412e035810d20520b0c04c904b03be07746a68cab198a4044827c12701ba413639087230e4a1bd437c86fd0ea21d0c39c81e7031616a40b2504b8586026436983bb076e0d541de84c71a01412602e90478226021a822c1dd1fe124a606990351a22026436980e501d60b0416e82d31a02347c14c829b19da31e402e80bd034224a41d983bd078a336c263903ea08704a40b744c784ca0434814806f03ca1d443aa87570dea1bf438087210e1a1e0c06e808505fa131c6a5504180de09143af86f50e120424814903d000a01fa81fc08718b540f6037826502c6091481dc73b102a1d9281cc1091feb058c03f8adb8e6a2b5e412870892530d5468080d3206a344436986cf01ca0b4c68f8299053633b463c805d010e316c132892904f224ea56ac1e502822b163a9888f904e1cba069c6d301a62b5456b888f0706403456283ba911f2b5456b83c31a3e034c491894b0da608cc676822704ba223c6808ac506aa0eea56bc923129634b456b823319da089c1368269111e316c68f8ac51fe92b5e69689230d421a341a0834300c208d41058d0104c6099c62d8fcf1a3d2b1649180e515892b5606986d315aa0eda069c0d315ae2b6a56ac92301ca03c4562c2dd05a6340468f826504ba316c676889b80ae021a069c6d11136226406990351a221b3c34f869501c6077c0ee81d91a9a32ac6628127158a35147e48d3f0a8614ac56a50379052207256dc6d10d9e1a7c34a81df03ba35346558cc50afa35147e48d3f0a8614ac56d50358da61b3c43bc0a110ed3fde09081271fed40ce122902f8e061d9a56bc6d70da21b3c34f869503be07740ec8d4d198a16cc2d5857d1a8a3f242a185d515ad40ae0298086a0430d5c0b7501f85a6045c1834abb8ece0374381872895731b4c368901e90ef0b6414840d38da6034c06b81c7205e33140e78cab1572408481583bb0efa0d2c1b186f51a021d7c12290250406344443b8fd8957340a466d902f198a073c65590311a5a01d40e3894b15762ae40b783631a02097c1338ced18b601847f94ab98d421a3455c8343046708cc012823aa0631b4c1ab83c507652ae636986d10d421a3455c4abb839e32ac36986d10d421a340118037025208d455ccced068e089c55d8185157140be8148cdb038e033c064894b0da61b4404f819b033e06c40d081b3004600dc0908c9118f2012405487170e321be437e877f0e6240ac11a8ced044e0502816c4531ffd40ae8148cdb038e035c06486d320420edc1de83c705ee347a814c1c70da61b440e481cb198a32ac813c09f203d409606b80d3204708241225021838e03ac6a686d30da2074c0e88cab198a407e098819ea03b0bdc80dc0dd0efa40664128720a01f1b44367811105ee1df437a872101ba12a4255900e958b331466d90152022025c36986d10d9e15f456e8ac504f6062c3a186f90e46037480bc10f1a9540560d081a3034a324463c901380b602f2808c6d10d9e12dc259900f9a7e3f246a2500d8da603bc07883baa0171b4c071900981ca0eea803c07705ba40161058252a007077c0b7500184ca248a7ffc07301193ff603b82dd041609527fdc0e502363fe61e583b69fef3fc46624ff582360c1a7f9c119010d3fc636986d1076b027c0cf43b3876a03d41d94fef81ee0eda7f6c6ad07fa168428c4fe19fc21e627f5c6ad0ac61b327f4c215042e1aa27f3c6af06320d0a7f2c6bf0d560e1c3664fe39f6200f27f0c8290f0d1fa626f85028faf208c3eb474b8fd220a43a54fdf8faa3f7641487e89fb707e42ec478990461e2205ac5a5016a07dc0e04fd985b20a32272c4df09ca0fd400e87a3104a1bca7ebc54909ba14027eac023007210127e9c20f041a0e827e8c3a10142083416c828e9f9f01cc08d80869f9b01cc22b808c9f9707640ff454187ba15027e4c0a3097a0f7423e4fc78252054a7e2c2f91f871d7c412877c87431b4c1d04fc181ce03dc0ff408980e604640444fbf8012001400084ab086e14a420981651f7b1ec47ddc8150e753ee62138fb78bfa181c3544fb586360d027d9c0ed01e600f27d8c20f04221aa27d7c079097a10927d6c33f02a513e609784f89f5712a426c4fa98232075c0ff4fa782323e9603980869f470464039845301111fbe41287ee9f4304a40aa4f9f8c921b6a7cec6250c3e1aec3664f9b80e6046c0454f9980e611540454f97823a0f241854f9589aa1eac7c9c8250f913e4616a867e8a83028c25e84748a7b150434c853c9f1f31542be8c589f1b169436d4f8b8b3a1b6a7c4c6151f093e1e27584ed00793e1610982d704b5) (ReplayFast.packedGroup 6 0x405662d80531f4909ce0bd8ced1a0208140a9809d00520a5c36a86d30d9e0b8c15c82d9052a00dc8228cc5012e4054139903f858a01bc36980dd203a1c941de86fd07661d8c1a5824482f7054c0698029052e1b4c15582af00ba344468f8099058605ec07781c703be07646a68cab19b64044036810d01ba1c9437e876320c6340481f901d204641ce1de906f86960eca81fc265207d418e0bd81c702a600a41558d1101320abc68f82c31a9a40440ef8cab00da076466d810d01ba1c9437e873903ba331409380f501de082c807c25319230d2c0b1417b82a600a41578d1f055634441618099052e1b4c64881a120a63314831817b05ba0eec1db8363077a32ac837806d039e316c084907482f732440d080d302f6403c66d9041878a07f2807c15300520abc68f906f18b60aac6888d0100de418c1618099052e1b4c814904107660ef48078d4a82f741bc62d8d0102f6336c820903c82f734b40a98029055e347c8378c5b05563444680820900de418c64880d3052e05ea56bcad70ebd05ee08481a120a63314161809903fa41cc1de86f50ed609f40bd9075a02a4072831c15300520abc68f805d01a641d4680826520c541d60a98029055e347c03b82dd0416094c1aa8d2d04de41bc62d504b839e058a648d0750696054c01482af1a3e41bc62d810900d6412c66d82ab1a220b0c06986d320f20edc0fe82dd036e340464882652046010c3af86f50e1201fa83cc1532096336c83b8cc520ea0d2c01482af1a3e41bc62d810900d60aac68882c3013202740698297077a0ea41e28d2d125209bc83980fb0dea129c3af901d2046073c6808363195541de0d99052a0e709bc084806b0e121df417b83bd03fa06dc839507582a600a41578d1f20de316c084806b2096336c1558d1105860a5c36983b3201a0eec1de83c505ba34b4680826f04120bdc3be87810dea1bf43af870d048a0d34655816f025241ce6489071808601fa837c15300ba01cc837504ba09603c4839907118b541ce0a980290556344482582dd1a020abc68f82c301321b4c82083b3077a131a820c15300520abc68f826505563444104806f021a0b0c14b834b048a41043af8cab0dea0d5c3be8d2d077e0bda838c15300ba41be0698086a0db0bdc7e18244a0d720943af504b83c2054c01482af1a3e0aac688805d01a61b4c1db83cb2096418e7d28c5a82a7054c074906a82a731e4014906920ae336c08082d3012a1b5c0a98d1120c641ac07781df03ba35346558cc503820694093806d202240a4367903301ba0b2468082530696058c39a87370dea1be43a8874303ce062c0c485ab04f628da835c02920d2415c66d82d318f20a5c36983b7077a41ac0d081a520a63312835c101205202540f287530df21c5c054803f00823f3c62d50638daa00a40a982bd1a2231e4834905719b6040481482d3012a034c0168037041641146808cc500de0b240d2905f18f200a4834905719b600dc8228cc5034a054c68886d5057a082c68082c900de00ec0809029012a1b4436780f703be11f46a68cab1a8a4044093857d20c527f6413874282a731e4014906920ae336c080902905a6025414b86d30da21b3c152829519da009401b803b0426012c6809045198a069405487150dea1d040a983b701ee077c23e8d4d19563514093857d0315054e8228ced005241a482b86a10d1a0f0c696834104be31e466d86d7198a07040d289fd065e054c64850698daa1b4c36782bb057e028416c818c81a700a436a86d30d9e037c07180e5076e0c0406982bb057e0636106829481a700a436980e301ca0edc1808d1f077a402c07380df052e1b4436780b7022a044c23c8d4b19b60f2c62d8d4520520d54035809b1a020b14132900e805340d468880d30052415c68f829b18f2045481a8d110052415c68f80d3053631e404e829919da017405e81b3198a06840c65015a02235320c6d01501a640d4688802920ae347c14d8c79013a0a64676805d017a03041618099031a41a46a2857d1a9941a623f86d10d9e3f242498d3f1a6a352c1e7843120ca3532833c8250f554196255807103a2037439087250dea1bf43e487af09aa16a4209418d9a3e0a6c63c81b71922049416180990da21b3c0c68d451f9234fc6a58071095635340e890638316418606e87430e03209c391418d9a3e0a6c63c81b71922049423f80990da21b3c6a584a920c21ef43808747031a09e44ea506181321b4c368846504f225ea82ec18b0e861d1c37c87010e461ef406e800f08c14056014901520af076436982d3202f0f1c1db50159a3e09ce0888d4a8053034c81a8d1119b640a401480e303be07746a68cab198a404480a901704e541563a388150f7909ce093806d01321b4c36886cf20660374139827516da06245ae87410b561bd4826c75103cd40ce093806d2099218e04c82c3077e043482e402999b600a436988630342415482983cb198a0edc07290149ff740cc3944ff78da63fea431d0351a2200a481e8ff706c63404164820900de0d2c66d90291a5a1b4c43180e501fa0edc1de83cb03ca046c3a88c5b0dea099c3af824490c740d468880d310c600a481e8ff706c63404164820900de0d2c66d9029125234b404c905720c2417c1698d1e90c71b5c36986cf013a027c0e0886b04f2218a830c06f04c60efc12281e50ebe)) (q (ReplayFast.packedGroup 6 0x1b40939093021209bc06e8d230e4a1bf439c816b0a5634aa849c06d094e42461638a3b18ae423e06e86850e520bec846c7030f09422e65b8cb504de021c6205087a116021c81c81cf196e09bc6205039993e09bc61f400d801a34b66408cc303a6324a640c1cf03a232a2006c34b001a32d464e8127190132360048414990301b4689820b02c61cd437a879306fa0cb411b400d9492129c0068077010e28ea006c2c70da21b3c17b901d0efa003403680710dea326c651876b1f9209fc3148ca49493025c04c8cb2947704440848c569123082c02e86a10d1a40e4234c3430461054e16e809d01a601dc01486d50da61a8434682b902a622441db83bb077a0d2c1aa83630682296c1e580fb20ee292481c8c8108d228ec696832f1a0a327c6898cb705963232696cc8718f631f41638c8d839e025c253806d024e40740888c8d1a5a34a2234ccaf210e11a2640cc81210e422414c908b996a073c64e50899966073c64d5087992e073c6574c818daa0ae41e590390d421a341a083bd210e32046578469812e11a2843ccb519c232746898c87024e34b281cc09d036e404a696c06d065e0df40b18aa30f25320604e82991966326c682806d024e320405e803f00a640e46244c818d9e06dc642832f12be2584328896488d3129c36a82b9013a1a8434f8ce1192e32bc66f806d024e320406080bd08fe06dc09d8fb3079a11a40b18ce90e6e18a437c87b908c53206036803f00a640e46224aa3904a1cd2524c2dd0da60eec1aa8d2d00a62a8a448c1530daa0b7404e80d3057201dc01480e3038e077c0ee81d9149202641658c811122094c1aa902b14c1421665b8269196932066708c97195e331c675810d0976413c04e81a1034602f402d8c80912300a416e809d01a6054c52482cb013207640ef81c701c622446668c9d1a3a12ec8418c4b00a64212827c06d209d421603b8086a10701b4022810720ab01fc80cc0dd20321c22448c02905ba027406981531492081c0ec81dd03be071c36a82b900ee0a640bd90550da60f2c1d9834b11214156086811119ad224616580990da21b3c4488cad192a3364093806d09763fe406e8cd50e4a3f2437e8cd30e722b3e295816a91230b2c04c90550efa1bd4390876b04fe42041df8891159e199406e5081993e34ac03684bb01b9415616582f705f20efc648c6851a5129260ec81dd03be071c3698d031966326c6878ccb058e025c093806d0976043406e87250dfa1ce41a783cb19220eca1a7c2dd00ee05ee1aa825282a71b5416e809d01a60ae401486d10d9e009401b803b208a0d3c69680e301ee071c0ec80c1017a11f423f81a102a6077c0bd4153806e411410180250daa0b7406982b900ee02641658a4900da054c82e8cb51a3a346409384bb0afa18a42329055031541fe40a8746a0bb09ac14c8ff92053021c62a4ff98596026436886cf096a18a456e827f0eda1be439180dd021a32b42be8cd882a733846578cc719d633a4093810d02a534b616e80770da60eec1aa8a5b010e2a8e5308ce119c609bc6224a6194c2312c1368d1294c309ac1348c4c94931b5416e80d305721b4c44c83bb06aa0d8c64f8c9d04d2325a44cc037208a00ec36886cf01ee077c23e8c9d192e324c6528ca9053218a42be8adc82f705ec64d434f804a1b5416e809d01a60ae401486d30d421a341a7835506c6093c1a0870711321e4466f8c9b1a0a296c06080bd08fe292407b83b7079606dc642832f1249296e36980e3022a3fe2524c09d00761b44367847d006e411416e80d31966073c0128077017a03ec0d081d902f522663678aab1566195c558479b99ca311421a8ce68f231b4c13c8a690cbe298a383c6cf1496293c32f8a48869f00dc822803b004a1b5416e809d01a60ae411e86d30da21b3c1d9900b07760ef406080bd01ee071c0ef81d908fe068423e83cb06d60d3c64e8c9b192a32a464b8c93194a0b1c04c810d097615f414c889920390d3e36a82b90d9e01b40bd86b30c520d3c52d46b38596026468c8ce919aa350c14c810d097640721a7c6d30da21b3c3148a4b14ca2a6455983170d660d3c3c887070f360e5c2be8ceb053234720bdcccb1a0632cc6878d0b021a0b1c04b812702a712ec2be905c81a71b4c3678a6080531b5436986cf0052054c04e817b04e60b7406982b914c3084c14a40d384e60b7403b8153013a1b4c36886cf01a629841dd80f703ba094c6a68cc5007611f46a2857d15361b8454f4a619a960d2c1398363195601b482b8cdb205234b40b187390dfa1c94069802902a60a9c68880990dae1b4c367810f1a9a175480885c901ba2a8c13d8a60a0fb0ef40f24d2d8242049c8228cc481a705ec13990751a5a01dc676815301a609b48158c5aa0f7089c5f95079a0ce1d4283ac6d3078640561aa83b284e705ec676815301a634041398261202909ce0bd8ced1a0208140378029052e1b5436982730192035c0e3902919b6415c68f82b905b20eec1db906386960ef48364fc39f860bda139c17b19da3404102806f02a6027406980290da609cc68f82d3054e344404c82c920c641d41dd83b706960f0c1228763104224a439280fb094e037283ac02902a60a9c68882c9013201bc36981df1a9a32ac80880dd0e4a1bf43b1902306960d341d983c31a59418e0a982731a3e415c66d80d3020e) (q (ReplayFast.packedGroup 6 0xeea862c6d10d9e3f2469d50c3821a042462150c18136422465980dd0e461be43a1818b217f15f4687477fa06a04446864717a06a07747f8812b190a414c0d0806f058e1b4c36783c520ee0ecc635834b009202a438a87170dea1be43af877f04960be4327865715e142f60e581cf19592d0614c8c66967f1b3c5a08b3f0cae2cf285dc6d30d421a540ec904906d20eea85cccfb0bea34da85bc8270e2d42d636986d118362dbc13c81852167406c17c50b18696408a857c6d10d9e32c465f85f51f9232f2856c5ed206f1a2c81b87fc8dbb1b7460b50ab80ba02f2854c8270ed92d1e5a38762a14f07e41e54c3180de3fe2576c6d30d9e2bb46184fc58ca2304a575ccfb18aa3fe40848fc495cf1b3c5738aeb0ca205ea852c1c9034a037405590a38e42209438a50a1813a014c05e4b658da61b3c5b4865116c928c636986d118222d9c0c08a30a13f1b5c0298055038542763da870581ba1c143954c8d8ebe1d9c37a87030e121ecc646509b8dfa426639280dca12f28ec16386d30da229246598d091a1a312425c868518222d9c0c2909181ba1c8439286f50dfa1c243d78c8d991a020a847c3cf01ba1054392908b90421eba843c7670fee1eca840c20305293fe6104824695db09e45b34ae98da61a8434a836907960eca55cc3d30a561062547cff105b229c601b829494db01bc36986cf048a408c1018d0314cf0b6414a4a0da0ee3332431c6d10d9e12d425c8d191f92345a17dc09f157105ee3678ae915da197c57a41539f9234f2006c00d20d240d416e807700521b4c350868d02a60bec6818c6b1a0a0b1c04a810302f607641db83bb06960d8c64d846910c6226c8448ff120a606c45478023006e0d0c14f823119bd226e0368a6c90c712ec68744698242049c8228cb282f7340c0818095058e0b7436983cb19960ecc1db8363038e077464d8d0f02f632ca17dc029001a054c83482dd0dae1b4c04c82cb08d20bec1e583b3076e0d2c1b181c703ba0704431829b14ce12ec84081030536226c64a8c93077e2832533ccd9198629c4506c1a51419226e03682cb0132037439286fd0e72058c44d81271985226e03686d10d9e058c0b48017024e14ac7fc8cbd1f9232fa431cc6518c231dc631810d00da12ec68942fb88d200a4006815320d20b7403b86d30d9e07641db83bb06960d8c17d8c6f18c2218c14c8c6718ea1a1444d8c3b04de2ac413c8a669137046444d508580da042413780dd0e421c9437a86fd0e121ce4814c07f192300140b1486380da0ef4165809910c631d4450c111095e423a431c1d318ed0bee367829b05f6421c64f8077207209a408c889b192d0bee14d83bd0596026403b806d10c6073c84a82fb04de228408c8ae5a1222b7e2578c569143040c14d82cb01321b3c56f80fb0042028c450862920512b7e09381cf00da129c53642fb80da040c14d83bd059602648428adf01f6129c06e87210dea1df464882fa95bf1b440fd8d290d0a34ac57a8adf0b562b92842c6cf014622843148d2490c70ef403b86a10d1a421465b8ff120a606c40118037034207d41a180870462218c671508580ee2a3c84a826f210a3104657811900ae422a84ac6cf210f292c527865114992a3e1de86a10d1a3fc482981b1004600dc0d081f50686021c1188863188a09bc49148638206012c53086b381520bdc38b88270efd11a601482cb013200340a9906905ba01dc36986a10d1a31b435981d9076e0eec1a58363193a347454784bb053a218c6708cb504163fc482981b1004611a2689c12714d92a3e64e8d1305960264350868d1a3a12ec4318cb51fe2414c0d88023006e07d41a180870462312c670826d1245218e0e9806d024e218c547505d80aa021a547c1d314df01b40b1489980aa0222431c7390dfa1c9406e81051a351ace165809905ba1b4c1e58ccd07660edc0808363038e077464e8d1d196a05ee25d81a5209d054e834903505ba01dc36b86d30da21b3c1aa90490766402c1dd8253077a03a407b81c703ba009401d82030416070423e815302f6333465a8c6d19c2340c68e8d19034a15f414e8a0e82f701b40bd86b31ff20a6414d8c668d6701b4674905d0d6505ee36b81c10da231ac66f8cb31996342c687829f034a15f4507415383be03a481a88991935003616e807702a6082c0bd815305ba00a43698a5b001a071c0ef81dd03b20f2c1d9834b10c529b684380dc9123208439c486390c60f2c04e80d3041601dc12a88910c121a7c34a854314da29bc5388a8f0a5632541df8c9e951f334c1df8d2294e333641df8d2a94df1b3c5478a930ca22a42536c6cf14da29c43288a6ea1271b3c49d893d0ca22502840c2c7193e333c65b806d024e04340b1908117031ce45a3c8210e49218e1e5809d01a6082c02e807704aa224430480870d3e1a542a18a490da61b4481c806d2126310c6208c53189a312462c83bf097214ac5a38b810302218a849c06d058e04241378cb72102049c843c7271f76058a448ca49199a32d46818c9d1a3a0b2c03681270976058c39c86fd0e4a03740878d1a801b0b7452d81530416017404e80d300ee00a436983b7077603ec1de83cb06960d8c253907711220a5c524800d04aa421c84590931a063274165806d024e021c62581630e721bf439280dd0216346a849c2c7094e01dc30480872072) (ReplayFast.packedGroup 6 0x1a7434a86cf0da61c5c3b586290e0e228404f8ff10df200dc01180f907760edc1c1823121c21bf2450d0bd1926072464a4707805240d437a87170ed618a40e382fb0e0e1e460e881c919b11c1e11e86d10d3a1a543678c41197e09947e486190e0d1dae0e38ccb0392072c65982fb19351c5e37a80cf019200a481a9031209203ac07c86f92112312413287168df30b1411e806f0da21a7434a86cf0c521be413286fd8e0e293c2f986190ca23f2457546f9838e1b443678c3f18aa073c23e8c4100723fc237ac2e301190bbe412876a811b00a4381806f058e003434e869505de043437c8a3b011a026c06e87210dea1c5437e86190f2200fc029805700b241a481a88390e0e09746338ce5090a02b241cd0df168231aa3c8c00d0d2a1a7437c86fd0c3201cc369808701c603943c8900a8dfb113c03986d3011e038c072900b076e0e1c312408d8df201cc014870300de0b1c36986d10d9e20e47e486fd089e023c04680e301ca044c02b83b718e6432c1de8095114120e6039800d00521b5c36a86d10d9e1a7434a861910722b94051847d08f2009c1eb904709492b966a090b90d0a27aa56fc0571f9920e636980f701f20eec3c8c3b7070e187237ec6d10d9e3f246a046f985de00a4381879115be00a438182ef0f22043403782c7001a20e4624809901ba0bcc39187250df21bf43b6876315ca0b1c57382f115da315431486cf13dd2bb636886cf0d3a1a5422d8fc921a218642fa8aec95cf082404c86d10d9e1a7434a827f0c5231548688fc90bea18645734ae58412026403782c70da60a5c13f862921a217d45729073049920e636986cf01420b641488295052e41a4155803704064384822903f012e31023c8c2650d9e20e43c889410cca24ea555c6d10d9e342c7e48d088f230994086806f058e1b3c06e87210e4a1bd437e87090ec601fc4a0893b000e197c12342f380de0b1c06e87250dfa1d8c39086f50efa1b4c36782091ff2408c81f85f306961e441d98ab3077a195c17e42ef8e0601bc01482c7001a1b44367869d0d2a436c17790c3188609941798cd51f92186466984b90bea221c5558aaf0cd21944665879121650bce03782c7013612d406e87210e4a1bd437e877d0ec60bcc665866981420b6436986cf05220a5414b8203207d0bce03782c70da61b3c31490231ff22acc1a5865707660ef417e42efa1b619a416386d30da21b3c0ec9049078a039407580f905b20ecc0fe834b034228ec1779069017641dc23c90c121c604246248c411f1e18a45c182f31531438e52490e2a183292465f8ca518aa049c08490c0947712bc25a84bb097243146a142ef8da60f141d9834b20920b6407c80eb00de0b1c36886cf05de116c7e4847d147600e48228a4901ba1c9437e876321d2099462490d121d708242fa824ca1d301bc811824b0bea3422177c6d3078a0ecc1a5904905b201bc16382ef18aa342c08482650132439e06e90e5968e408a3bfc8210ec50bbe0d086d3078a0ecc1a5904905b20764334806f058e026c87290770efe18a417790e3a1c6099461f8c41024e4302177c6d10d9e04246208f8f15320bbc56e50c180de0374871872304ca1be462087431f1e062a3bfcc9b08d21dfc86050e5813601bc16390e501ba1c8c39286f90dfa1db439c876321d2326c23490e6a1d3026c03782c70412408c314826504fe0a6c61d50e782c6326a872c109020630ea865d0cb19d1438e524806f01ba1c9437e87632046326c23490c11a15438612e82651889437e14f829b19bd436e03990db03b20f1408c81fd010e427c0118ff0a1b701cc03782c70da6436c04380e301ca044c1db906918ca335c1de9035012a228414d8ccaa1b71b5c011805300ae0154822906918ca07046638c7f195a069c14f825d13f519a6369807503be0d5c81883b320160eec1de80eb01f20b64334810d0206430c8158c648cd30bec52480750dae19a46598ccb02de008c0948087190a06fc62481a304ca2402869c755140f208438646698cd20bec03a86d10d9e05bc0118039010e11f46208cbf04ca18a449d466985f601d436b86d30da21b3c0b78023007204a4043847d037e19a437a87090ea2434c61e8c8b04ca18a45328a990302281a869d0931886068c0f2466980de0b1c36787210ebe037425a84b921a209947fc86610cd22aca868c6d10d9e31547e48c52a12701bc13290708e0700a400686d30e0601d40ef835720620eec07580f905b233bc0b782fb1962332436b86d10d9e00e4094847d190606fc67d81a30c52289c547c57d19fd1c0e00680932126326438181d319fd024e36986cf0126025c04c8cb119de0774547509381fa0424623807321a51c0e849800d19324324036802921b20b1c36986d10d9e037439087250e521bd437e87030ea21ce440b90db19de437466483c507660d2c86a90d119f233fc7e48cfb0c5233f4342866d0b66305286ed0c900da1b4c36886cf02c605941a583b3077a07ac67f852b0b5216b467c8c171f9218a467d50db8da61b3c05082d905220a548348025005a083466e826b208e311a86cc6d10d9e12d425c90d799f63f2467c5093a12600a286ac06d01ba2e040b550d38212040c623902b18d143260908127219143462958cfea19f0cc47f08396a19b20a43cc50cb852e0a6481a8d0aa193411465850c781ee)))) (q (q (ReplayFast.packedGroup 6 0x1a8436983cb15da07741a1819b217a071408b86a10d2a034c17d808d12520b4c1b490cb208a00dc12a80390046027c36886d303ba066c3468aed068601ec36789f312be1b7c4f8861b0c12267c4f28307044e02ec203879a81a7023486580d3196a2154620826f04ca32dc1aa8cb090ab034c65a885518fa1b3c0398055010e039484f8cc1198a1a144f743a980e601547f940d390aa31f406980732181034e04690cb188201ac88083bd07860ea482b8cb7125232b41368267020e32bc658820b06c6095445086090c0a32f466284b90da21b3c4f9885713aa21640698cb30596037439088250ea207ac2d58cc2a20b047418551038fa61e7c38f51018da60b4c87fc3b721fb038c18550fb8ee61fdc38e50f985a20c2a87bccaf21eb045c1578302a157027408b82af215543ce82b8cb490ab21544c5c6cf12ff27cc372898a8e0b1c143e946fd8d9e1b4c37e897ea1e3084c16b829490ab023442a8799870e1e62844d08913e52c6e4af89bf027e246a42ac08d027a438486586cf196e2c6c1bc832f10aa27c46578fe515be3104133826f196232d4168820b04aa182430d8237197a267c03284351971438634686a107060d0a802c2d104a53e3e07180ef20b930b633e8caa871b0b4480243178da60f0c1d9408d8d9e1b4c4bf86cf12da43c404686cf1315023618b90cb011a1b4c1c6905703b20eec16e89dd1f1e32d24eec1d920ae1a343508aed208a41dc1a18037004641a4118438da01a0f2c81e82d303ba077c65b8c93069a4014658408d862e432c3698c2d07860e341dd82dd05c20e5c04690450e0f00dc0118236811b32d41328c410e0e02321c6cc2d03ba077c66189dd071942f604f86d10da6067c0cd86d7006e008c0958231055e0712616c3890f3343bc3679088872f1c0c6784317a1e2432c34686a1062e0d041a3813d072e0f14576900d0786438485e8caf196a09740468cb105c2181412c4397871e1b3c1c4898a862f0c5c86586cf06de257a18bd0ef062e432c58d83970f3220a43c38331044e1b3c3708c2c963743bc36786e1163543be36789f293bb1b4434a86cf0d3e27cc4ea85ab0b66277487789caa1e31b3c37289f2a1df159c29f50ed8e520372871d05720d1438686f81df05f60d5c0b7812918f9437e6498aed18f5436e64f82fb196d435e1898332a19f0c4c1cb50cb8d9e24ea860c11b20b9428603786cf0da6408c1229081196542567fc86778be619da573c09f0d9e1b4c57350898dbe27c27fbc1dd07752b9e1498291006e03d47f8487383aa41da17dc1db05f51cbe39788270e1505ee439802902f6425211dccb30c5232fa0bdc2e310e60034014823b12521a7434a8ae704c609a41378cdd188e015c7e6808b02f633f2573c2e310e60034014823b125233d412e826519c631345738fcd81c604647fb4ae780ae1a7434a808b1a5205ee22786850c3205ea439c23b05c23f34439908919ea09741328ce315ce3132844c26304d209bc66e8c4715cf015c5734f8f9962098c65b4acf9f1e3102522c4cf08ba350251fcd2b04c633fa439d035159e1a5435082e10da60eec11d8fcd06d20bec5248903076e0ef436886cf149e28fc52288730cfa129c25f9013203a04446a48d410afa3302809c1850b6a330a7e6c2e10d9e181433c4acf85c208ec17186cf01ee077c0ec86810c0a2ba2481c2c3058a33ba11ec06d1a1e342423481d3159d08ee171823d0e060b848248fcd2026240c84483551962427c623826b19ba018411d509f80aa2b9a844c23d05c61c0c1708ae58d9e1b4c57283ba990712dc25990d692070b8482486d70da606fc641807706aa402c1dd825301d2009405e86f91205320e36b81bf199232c464181a31205408636981df06ae0eea809c2e30e060b8436981dd208a0eec1db803700460d541c18ae7188e08c41358cdca003044c8504fcd847a0b8c3818fcd0da2291452782e120921b5c36980f7077617541aa8a470b5633fa7e6c23d05c61c0c7e1c2e118ff1b3c33e4aed825641124a4c0e301d2404a37cc6f91292317c0d18c62929306a40d28c7c8df331fc65681a718c908f637c823d05c22b9c0119045124609744a44ae780e61b3c0438a4b81ce19f24a4c6d3128a1b444a48057213e32bc0c089028df31be411e82e1209240d436b90c31496008c8228a4915da2b9c13290e11886017403081c1187630f40d4890299cb01d40ef9020949740d45259045149208f4170904921861be45768ae704ca438411d8c4096831b3c33c423b8dae1b443698949128a060448181bf067e08ea576d00118912b9e17086cf041228ec81f4a4b847a0b843678a4b15cb03dc33e4add867e08c2525c037047a0b8482490c30df20b1403786cf0da60eec1db83bd070608c48708875203a28ee253867c8df308f41709049058a40d436b86d10da6071c064876b07760edc1a58357077a0e0c450809f1fe2066c01b802b004604ac0e28231208e43847e19024847b1bd40e3823d00e61c1c7f880231fe61bd411e8707038e3fc40958023013e1b44369819b00e61b5c37c471799aa072c652470780e6071c3838023213e1c5c81088a08e2f0f1408c81fc8e0f01cc7d388a106ae402c04346fd8626433a37cd047038908f637a86d10d9e08f456e8a4b15e209942da8c58847b1bd40e38029058a08f403790350da2) (ReplayFast.packedGroup 6 0x9943c2cd1d0b92346a262c1c7020e07ac43181dd00d61b442628265196a347409381650b5216b44ec44c5838e041c0f281a103d631bc369824906960ecc0f08863079607740358c7d012e049c57781650f021e1454788210fee34743868729058a021406e84c51a9131f66578cc3151e0594090812318fa01847d64c6f8da6218c08381dd038e03d4074806b0d9e098469887090e1a209441087350eaa1e040f581e515de32d416282f7052e0a641488cb295df06840e38127034606940b28a8f1a3a31dc64782c505ee0a5c4a44a8f8da216a42d68a9e90c709241a6834b020e071c18b8d2b10c6338c698870d10421d540f585c91a51218e0ee8cb7012e041c0e3806b05262bbc68290330592037425684b3096e43146924249820e07740e38d3310c6092465a8caf052632cc1648ff504ce32dc1e18a8e90c7071c699810700d6025c09386fd213e1cd439d81a1034a209440a8a8f0e121c9c3b28d3110c60f0c6374d3180d60984022807e98df041c0e38d3118ce31bc149826718d60b247fa4d31a15634c41338ce2a05303dc07a8c7ea033281c3c0479b8da60ef4837879a95bb4064042479b877a041c0ee81c701c603d4035879b151e32c404b86fd0e6a1cec41288150e2a1c24393902901ba43d466e804500fe09ac1368cf119ea0c0c870829715ba31a287ac10701c603a403590f500fe00fc0208c69215602f467882ab120543d60ee8cb1012e0ef408380e301ea0ba467890ab060631a414b804115b940a66418cfe951f07740e380e301ea34cc547830b1969092608381dd038e03dc07a806b0d9e09841028ff520520b343fb8cc50ece0922547c1c71a662a3c083806b012e1bf439a873b104a205438487270eca442c63688630082098403f4d33820e09941628ff4849309242f9868095bb06940544a8f820e071c07180f500d62b7404b86fd0e6a1cec41288150e121c9c3b28d3104ca09841858863838e03dc07a86cf031a082416480dd049a218c2f986811a3d1e6e1de81e103ba1b5c0e08a8f15ba025c36b81e103ba070403581c715ba1bf439a88250e121cec40a87651a620984132873910421d1409381a10f36062c2be8d1d01ea43d46754d31820e071c07b80f500d61b3c7fa807f058a0b241668007008a063412490c10be61a046884add820e07740e380f515ba3fd416282c9196a43046594add83ba03d413282611a611e6e0ee81c700d61b44367879b102a1cec37e8169197e3f2465e852b19851e6e0f0810702be1c3c56e879a9a6343dc65a4add8eca1c9c36b81e103ba070408381c701ee03d4074806b0da21b3c369804715ba3f2423c8493017634c469982910956341c16480dc95bb011400380f519d244841328adca243041c0e380f701ea01ac3678ff504920b342f9868104e51e6e36b81dd038206fc07a806b00f601fc040826504c21e6c6748adda1ea34623cdc05b01ee03d407486d10d9e3f2423c847d09261e6c05d803b21ea2b745744a8f8dae07840ee81c10342041c0e380f701d201ac36886cf1962025c09386fd0e6a1ce441288210e121d140c58a8f19f63f2423c849319f233f467b8439008e020288fc5c90a562d52378c6f103cd4476083810b19ad446e07b80f50d9e12c425a8d3d1a9a446630a868099071b443678c82a22f03dc074806b00f61b443678ce91f9211f467383cd07ae14ac3cd8412a22b17cc12a51138b92136a888c0f701ea1b3c887c6050d01420607a80e90d9e1b4c81182452102332a7fac06b20521fdc3b38245002e001c7fa502980d61c4439e9028a02312ec8084b47968e092a663cccb0526331a886c5c920b3037482c81eaa217038c07a830aa2130a5c1815107a1823182880c6d10d9e12cc25b8ca51f92328a670c6d305a63fda380c01d01ba1c0437b47738fee1dca0c6c6cf0da6338468180a1031943c61ab83168527083414950ef88fa34623d3c8210f4d1ed63cf87b4a1c30b0408b90cb87860c2a860c09d0d9e1b4c1538290a17b0b5433e50a3a146037280ac72301b93e4e06e84db1f261c82397c72f0281400e0e3905311412c7e3699014960b028466d4aef834206948558c6e85271b3c36980a1054a0a4a566d0d303c90d3e105834e94c301d4801485580d603fc05480810f33281c38c46fd824e058a346c5a918410e1e3698386871b01dc1c6438783ba0b4c1db419b813209f2046c08d01a61e640ea907721c50236046838721961e640cd8ce320ae09bc670419b870e02343cc836b0d1a1a84069809f0da21b4c0ea819b03620d1c36786fd12bd023687780d3013e023434686d10d421b3c3698a61159a08c442a879903aa066c0d8834321c20e1485e4acd806e4112530c09f0dae1b44369802300c201740ce819f03aa07121c3c0d3013e432c34686d10d421b3c369821f070e1e640ea819b1fe241dc0d88037068e430458f822315e10e1e36f90cb043e034c04f808d00f61a3436886a10d9e1b4c3cc81d503363fc483b81b1006e0d1c5308b05044643045788aef0dca0e1c56650c18daa1b3c36982bf057a2c761678294960b02343678b1f163a0e1c3728b0494c3415c53050bd8dca2e2a66dc6cf0da643c24c5c67d19b5215636786df13e51e66046898b0f32215284fc06b020e072c0f2816310b322443aa4771902a1dc242ac98b01a6027c36b868d0da2)) (q (ReplayFast.packedGroup 6 0x1ac1e68009084a10bc0404b5f834205f443181dd01262c1452481c719a6328c69181a518e242ac64f8ce6929306840ee8093160a29240e38ccb193634140d28c6b2156327c66f476d8e56037213ec1d904f90a06654857d194909f60be81dd01262c1452481c700d61b4c5ae8ae903be1e1401482cb01ba1c84392882510421d4439c827d050232a46508cd8850309f40498b0502fa2d740ee81df0f0a00a41658ae91492071c36886cf0afa0a047e48cd5209e3292140c17d03ba024c5828a49038e334c8278ca284fb07740498b05149205f457481c700d62d743c280290596037439188270eda1b4436781a1030209f41408d3c84fb06040d081dd01262c14524886302fa2ba40e3806b16ba077c3c280290596037439288210e721ebc39188270eda1b44367857d16be3f2466a8ca5034606946458c732156252414b827c96bf05fc0c081c70dae1b4c65190810b5216cc2ea8b6295d303dc07a86d10d9e31fc8088d3d22362ba2140ccd91f92068c0d28d43191e31dc3148949052e0a025aed0bf155505f60ee8093160a29240e3806b0f0a31f40be8cc51966432416580dc82fb1b440ec817d0d9e1b4c63c8b5d16c21e14014865116bd31e60ef8c7d0f0a07740498b051492071c035802918f203741658d07024e326a63cd07303b231e40938c82a0e707640ef8c7d0f0a05fc68390dc82fb05f40ef8c7d0f0a07740498b051492071c035907321de037420786d10d2a1b3c34f854321c200a2877c1df03ba024c5828a49038e1c843918825104e1d443a1818b024e325465481e70b92329a839c17d03be31f43c281dd01262c1452481c700d6061c63c80dd1a0f024c58281c701ee03a403586d10d9e00a41658c9b1a1e14ac2be90811a161cec23e8815079a0f5c3d88413086a341a63cc72510421ce439088250ea2077c0e3806b0da631e46418ca183ca41cc37e4c8383be31f404980f701ea03bc07486d10d9e32a42be8ca508fa320c1eb8ca082fb06040be81d90f0a00a40ef840f01262c1436886950d9e1a7c2a190dd21c30b2c64d8d0f0a562fac3338bf0a1bb077c431809320ea068463e81dd160a29240e3806b01ba1c84392882510421c2439c8c79034a325c840852b1a5631dc8558ceb193f09b48414c9780d6327c63090ab192e0114136807e98f3071c0358c79192a33b6295816484fb07740498b05149209f4140820719da33ac3149116a19331f43c2809303ba03dc07a80ef01d21b443678d3308fa320c1eb8cb8a18b332c0d18c84a12311fc26a508180d60592837c0e3206703d41834fad8d3e1a5420785430da21b4c5b08b590afa3e4e2958ca49a67024c58281dd19c7023411dc23b19893336314846699071c9441087af079a00ec0358435222a105263ec785097212dc6a64c7b8b923e4a63cc1d919b131be50387cc985b1b3c88c4aef80d64242574cfc91a852a3e3728c16931714ac86a4863812603dc07a86cf0cfa00323cdc72101b91e1688880928f07292465982090cb11c360d285c91409024e0ef809282a7054c6a146dd8e121e0a263cd3118cd024e04981dd038e03d4074806b0d9e1b4c6498c991952025c11f9101098e326c14a803b041a325c130902919560b3436e8659021203fc8838c9c8dbb03dc07786950d3e17cc2fa8ca3085a109c225853e8cb32aec12344c7812603dc07a86cf185a024c64c82c9195244040ee8c930da21b3c2638ca50afa18a436e44c7847e07746498097038e03dc074806b0da21b3c7e4847908fa328c23f8039004e0f341eb85f51942011c21a84150f561eb43d78825104e20843d186f70e4a0fd400e80dd09f6049408380ff18f6325463081b702a908fe07a80e90d9e1b4c1018209052a326a049c0f502be024c262823f03ba03dc36790bb195a1e14386865903ba32b404b81c701ee03d436784c7069a333c1e18ccd0212262c66684bb0cd20bcc665478581c603d41338265199e432c6664783884e10bc041470d847e024c0af80f701ea1b3c36990bb07660d2c2638659859a262a263c06b038e42043b387f70e7a1bf2262d0bb19b1092641087390df908fe049815f01ea42ec664409383ba071c07b80f501d201ac36b86d10d9e1b4c0f081070f3608fc6588cff19060924262834b062e33d48148d01012633bc14a90c1052600ec63481c119ba11f40d2826d19f615f4501409381260b2c06e87210e4a209441087510e724372262c2490f3608fc67f8c832192024c0ee8cb1020e071c07b80f500d61b3c37e909f0e76069440a8c690e4e430406e8cef059619f468042498f3608fc0f0815f01ee03d43678cf115d219f4381423f820e07740e380f701d201ac36886cf0492218c63784c50eaa1d5c41088150df61c3439c87630e4e1e0c263807f04ca090411f8cb51a3a025c09380dd003a12cc1e690ee898f041c0e3806b000600140b284c704ca090468e80dd0a5612b425990c51a31131e291810701ee03d4077806b010a10bc263818d1a3a0b247fc852b0be610ac68b44c78082001c001803f020e071c07b80f500d61b3c1628aef05fa037412381a10cb219f426344c590c6041c0e3806b03d607940d084c50e6a1cec41288150e121df43938765151e01fc01f8003000e01043c28aef838e03dc07180f501d21b3c16282f705fa037412382970cb202f433e8c78951f) (q (ReplayFast.packedGroup 6 0x1b4436785b30b56104c26a83cd08fe11ea13ec6cf0da2060c7e4817f2022074404b80930d2a1b4c34f802904fa2c145ae82dd07760edc0068c7106960d8c1de90571936150c66581270a56427c86a818116ae199c5ac427d84fa0b6413e817f0052060c051817901261b5c36786d318e20a541068a31058e0b341db8cf119ba33f41e190c120ae33d463485d503823324136870c94631b4436780a30da60a5401d847b08fe083414882970d2a3f2434e86192022074404b806b01ba1c8441287150f9228e46338493017628cc2d58a2f1462136467e85f51a7528be36786510cae2d940c08a2e84fb1b3c36881831f9205fc80881d1012e01ac6888cef059a09f4638909b16dd09f60bf8d1119de0b345ae818301461b4436780f908f211f423f83cd04f92dbe3b18739059a024c36983bb069643a411e8267193640846824a338dae1b5436786d3094a02ec5b786cf146532860358d011a7e347c69a8265008e10d4041427d84fa3432337c6830cdd31c608480ff0216343468d90c118e92dbe0c08b6d16d2193c5b74a39808202b2519ca39146e193c5194c6798ea31a46388c67087217d41308aee992f039c185418382fe15f46a2901103a2025c6a0810b03060b6468582dd05a633ec68c86dd84ca0bca0c1c57d1a82042c0bf8d452022074404b809300d61b4c64b86dd03052d8e2e48b628dbb01ac36786d30142336c14a8cfb005a00ec101820d059a33a406e8261008a1c8432c88250be61b7485c4c978afa3504085817f1a8a40440e88097012601ac3698c970307342c16580dd0e4a208439c876307760edc1a58c9f030633ea64fc06b2046099c1328d250786346264bc0ed02fe15f46a2901103a2025c049806b0d9e1b4c66d829519f6080c10682cd19d20374130872510421d8c1228c8f86960eea0bfc17f191712fc7e14c7d940e1dba0bfc2e10d9e05fc33e4187895201ac1e981868e7701ac0c3c439082905fe0c38d431a9212a4085809300d61b3c36980ed098234f41e9843907760d2c0bf8d0f0e76035c640902106c634ac67f826715d3408c5aa8c8c8e771b4c04983bb0872061c6a183d3095201ac3678c7d0696350c254810b012e01ac3d787b110422054392873b01ba0b2467f818386c61bf4140417f81261b4c1dd834b1a92042c04b806b0d9e336c14a8cff040608346758261008a020c38488250de600740c1817f15d131f620a8b558be619e24ffc06b096e426c4ff4a3b821203fc63649ff80d61ebc3b18415086a33dc68a820904ca091a0c3c2e1030d05f60be80dc92931f2426b41878d9e19f40c389ff0afa074404b80930dae1a54369869f094e130425f8d37129235041dd854305023eb4085834b024e14ac2d590d516aa0b0c2ea90571a3127fe2be81d10d9e19f404b81790dae1b3c36980ed094e12fc6a08d0b0216336c14a8cfb041a33a413086691a32430482b8c7319aa07040d289fe8e8712b4085806b0872136c2d48416830f06140c081870e8631f41708ca9012e024c36786d307760edc1a583bd213e3364262905720922c1468e8d2b1a1e0b0c51d908498fb0b843678a0918f9320e14c817a98fb15f43a181870302061404b80930da60a046a082e107760edc256834b077a427c66a90bb20ae41245828d191a4a342c63cc2c321091d0e0c0818501261b4c3a182e120420eec1b18cff16bf34ac133809305c21b4c1dd834b00d61b3c6a4810b15d228246a14ae99a92025c2548ae91a1e0b248734ae99a9212a422d809702f21b5c36a86691a3a430482b8c77094607042418a008e870b842be8185012e1b3c3a18a091293350425689488e872ba42be8181030a1d0c5ae84ad0caa3502574c185030215f425b874305c21b3c04b81850afa12dc4a48a09897e19f24a4c09300d61b4c6a082e12042042c1dd8d2506960d8c67d82c910c708241338ffb01b91e16170867c8e8701d404986d70da21b543678743014612fc23c847d07ae0b8481084a501f6045c52d4743812e05e436b86d50d9e1b4c6858d4101420b6466d82912042042c14a8cfb052e34941018267207e346486090570382128c50485d5140a133c50046558da6028436782db052a00ec36884bf08f911a616d867c84fb025c085843920c905f63928a070105024e0ec911d0126077407b80f50da21b3c0be827d197a3f246168d3284fb076413e81dd01262c1452481c700d61b4c3c2894903be00a41658ccb193611a432a818b0e8a1d0c41088270e721d4c650465581262c144a4878502fa00a41658ccb10c641d46828aab15d209f40ee8a4901c603a403586d1034243140d28c6b2156016c66f80bf008a09b423f807f0e1220943db84650caa199c60d49498f0a024c431817d15d209f40ee8b051492071c03586d10d9e037439188270e861ee483a81df005225240c58019024e328c64d8fc918f925260ee8093160a29240e3806b01ba1c8c41387b904fa218c36886cf12922d7c7e48c790032049c63ecccd194931e636786d116be3f24431894903ba024c5828a49038e01ac06e872510421ce439188270f721c84412870904fa31f464a8cd5199a05942918c7898fb1b3c3688fc9034207740498b051492071c03580dd0e4a208439c8723104e1ee439088250e1209f443181a5192e42042918c79199a349463990ab193e33a263cc0f701de) (ReplayFast.packedGroup 6 0x2fac20b865f17e1060e13e84a702a6060c263d0111a91054e255815284fb09f467e90570f2209f426386d305a6024c1db83c3012e060c0148b5f1a5109f626382d320ae05fc36b86d10d9e175413e8cc919fe17246058c070cfa3024328802884fb415c3c882d30d9e09f4333c67d0051131e82b87910cce131c01486d305a6024c1db83c3012e34a467e8b5f81260b4c36983bb069601ac16680dd0cdf1c84392882510421c243b1806b0cdd199e82b8791098e00a436982d301260edc1de905702fe025c03586d70da21b3c13e8cc90baa33fc2e48c0b180e07ac333905a8cdf099c03f8007048909f6166809700d6037439288210ec62d9c04982d30da60edc1de8b5f0cde09f46874b6781260b4c36983bb06960edc1e1905700d6333c1338245204608146634b5f812e01ac166910c968f332436b86d10d9e175467f85c91816301c32f8c04898f024c16986d307760d2c1db83c320ae05fc04b817900d61b5c3688791098e34a467e8cd704ce33dc54a82c916ce02940d281c114052a565a380dc898f415c3c886d70baa130436982d301260edc1e1817f0da2131c69e8cf919a62a5469144c7a0ae1b5c2ea817f0da2131c67f8cc90b92274a263c4390da60b4c04983b707860eec1a5905700d6131c6958cd916be099c0d2808518ee1c2443188251a1e1d7c66ac2c92045131e82b86d70baa12fc36982d301260edc1e1817f012e1b4468282c919ee131c66a8d25152b17241338a94898f0f4c0c386d305a6024c1db83bd20ae05fc04b87ab0f5a209441387090ea21ee423084831a260a4c43184c69a27332c683c5c903d5341604982d30da60eec1a5806b01ba1c9441087af0ec6340439d801b049934061698cf78d9e2d52674c8270f71339e05082cf01f511e6051847882a71b4436784ad0952054a66fc06b01ba1c8441287090106001c32c4c7196aa061a633c06b18cd2ab634e86950d9e33e468b861904ca1a145564b8181ba2e040b24c6981ba1c84392882510421c243d78c67810200242094c3782f21b4c4508c2d86c60eea5b7c6d10d9e2db6051847c94c71b3c3698b6d0cae298a556caad1562197c55a4a638da6298a5a7c2c7059a33c25a6c06b00f6340c67782650bea425a5a5c6cf0da62d345a7865f16952da603b82d101f52d9e63a88631a192d9621f84d496c70b7c6164b5d810a434c0f542f38d9e0bca5acc0e714cb03e41834a6396ca2d9a51fc799015927fe03585f504c21962179c2df221d060e36790bc82ff1b4434e86950d9e1b4c0bf81831a9a0bcc7e48d3d14ca27fc5188c810392061466c9057206234740068a3f19fe18642fa8a629463353416584b9012e024c03586d301ba1c944108739146233fc16e83bb06960d8c5abc6fd195128c616584b9012e01ac104866f0bea28c432c4a6582fe060c6a686cf0da20bcc7e48d3d0972343c13e81831a1e042463882cf1a3928c61328d1c85e7060c17989ff82163522431c2cf21810bce0bf81831a9a350c25a809702f2024c03586d304fa343c165862905e633fc16e83bb06960d8c6968d1305010bce0bf81831a9a09f468782cb012e05e436786d30cde34741328ab305e6404c532466f812e024c03586d305a6415c1dd83b719b20d2c1e181c910c634aa13ec097012601ac36786d30142336c16c903519fe0a541dd83b7052e0b34101820d06960ef46758261048a1d9c3af87f7104a1ca43be80dd05ee072468e905719b1060e0bf866f0306041c085870d0019060e0bf866f001a05fc808809703a209f40c1866f00520b2c03580dd0e4a208439c87af0e4220943e4875101261b4c1688a3113fe0eec1a5836314671bf465349ff8d9e1b447e486d70da62d745b68b63014601ac36886cf087227fc3278a3293ff10e4051806b0da21b3c4ff4a3181260b4404b81d1059601ac06e8721104a1d44369818114620edc83e870c94630b4403580dd0e4220943a886cf0da23f240498a3100d6037439088250f921c9441087af01461b4436784390d0628ce26d84d70b5211fc20983cd08f527fe39d8417079a16a4848847a8cdf19bc4ff810902160b4c68d49ff82fe060c13e866f0052028c36886cf01f211f41eb83cd05823f2480881d1012e01ac06e8721104a1c241698b5713fe17d4678839719ee33d4023843504de020a337c66f0e87041c084810b1a361c3682b8cd68cdf09f40bf802905961b3c36881831f9240440e8809700d603743908725104a20843e487630cde2d5c3868a332022025c0e88029059601ac06e872510421ebc39088250f922d642fa86830e852d6601482cb012e01ac3678cf1072e1a1467a8c3704de42d2386c7630f5e1c345194b57805233e436e8d168cdf05fc808809703a209f401482cb00d6037439288210ec61ebc39088250f921d4434a86cf0da2060c7e4869d0c321b5c3698b5916ba19bc5b48b6d0c9e2d5c5b1d05719a617545b14b57887217d48899057199119be04b81d1059601ac06e8721104a1d440c0866f16ad2d7636786d11f92024c36985ab0e1a0edc82b83bd03d6334a5acca331a7519be39088250ea2024c3378a319462415c2e48cd296af024c36983b720ae0ef40f28cc88cdf1ca43fb8817059617d43374a338596024c03586d319fa08242fa83bb06960932518c6d3076e415c1de81e919a51c3603584390146))))) (q (q (q (ReplayFast.packedGroup 6 0x4ac07d8117023a07120bfc0f319660bec64d86d10da6027c049819f02563214021808d00d612fc26081831a1e05fc22f84390a560204209818da0ce1c220bfc0f301261b4436786d3197a05fc684418381e6024c36886cf0da632fc685817f94e2067a0a9c06b013642740c340f381e604240858d1b01e6042c083870c81e7054c07986d10d9e05fc69d8fc91a8212cc6a4417f82a603cc13e4153830605fc0a982910052003426186fd031a01ac03d86d10d3a1a5436786d314be2a7c54c865f04f218a43288a9715d63f2430c46fd82a603cc124439780d609943d542499a1a0b64124429182a603cc04986d305c20eec14882c3072e0d2c04b8cfd06c60bcc65386fd1a92049c0e7898a872f054c14882c301261b4c17083bb069603cc04b806b04ca408c3b387f70e5203740e88d4885230b840a980f30493024c36983bb06960edc1de806b0d9e34340508cdb206a0a5467e829704060994162906c82a703cc0c18d1a81e7054c0c1817f0da20924006827301e61a1454d818d84de09941cb8cf481e703cc0c18249001a09cc55684c3012e01ac678818d01ba074468e418d812601ac36786d30e461c9441388210f721d8c1488d0301420b6414a83bb031a080c1a5826104890a4636786d11f9234640bf80970c5233342328c1507a2133468a8447175109260798183012e05e404986d305c20eec1a5823d04922c14179835506c613046918d2d194631e46844249830608f47e180930da60b841dd834b012e01ac2608cf91a7a099416281d10cd203748728d08847b345c2608fc281e7060c0bf86d10d3a1a54367840f01e600341398619047a1c0c67885f51f8a303a11ec6850e0503ce7e1818301e6003407980f901261b4c11e8c2d190108f625f80f3160a03e421c840f030605fc049806b0da21a5436786d30d3e0eec1a5835506c6150c11e824905860a445f5827b16a5092621c8183012e01ac06e872510421ebc39c8b5f052209246959085195109261248f92852334742958c9c847b103c6878d0b19360f4c11e852b0e7e1ed420940f3881e060c0bf869d0d2a03cc30c829103a200a438186851a391c0e36886cf1836305432f8c108523060c07984c301f205fc04b809300d61b4436980dd05221c944108763077609cc1a590eb19e21c0c3428cf504de2a6a261cb4f04e50a4636a81830d9e03e407686d302f210e40798a3105220a5410682bf0076103c04b806b01ba1c8441287090f9227fc2618439081e1b44367847b08fe124c26b8685194128c620786950d3a18645a68d1093ff33c40c68d1f040a27fa079c0f90872060c049806b0d9e1b4c07980d703a233fc68e83b7077609941de834b0f562ba468747ab81f203b436786d3052a0a44101829720d903ce07c8183012e024c03586d307760d2c0798cff1a3a099416280dd21ca28c2079c18301e609c43d5890392060b2467847ab81e6024c07c86d307760d2c1db84bf012e01ac06e872510421d8c1248c9f19f5092604b806b01ba1c9441087af16cd03ce36980f9097e03b421c8183012e01ac3678249052a00dc1068a3101e60b1467d8cdd008a09ac0418709104a1eac63840f381f203cc0c1809300d633c468c818d07a6011413080830e1220943d584130a4614ac0b88c9c94631b3c07c80ed0da610e404983b7077a09241488297097e01ac06e872510421ebc3b18a31168240742f98265030e33ea518c09301f21b4c1dd834b01da33c40c6826114d909263678d0319de0b141328b5519bd060e0c182d10492131e253815318fe131a333c15304fb12dc6a4424983060b44049827d0492060c1688b05012e024c03586d30cce0eec1a58363146231fc0148a331a1928c604b806b1a1a28c4519c2cb01ba1c94410873900d628ca518cd4b0dfb130469d46678306024c16886d307760d8c1a5905704922c140bf840f012e1b5c36886950d9e1a7c6a485d50a8634346538b5b024e14ac5f5827b21a909260c182d10126092413ed057186d092613e818305a22c1404986d307760d2c1b1824905e600a404b806b0df909260c1809305a21b4c1dd836306960edc1de905704fa2c1436782490ccd09f60c182d1160a025c049806b0da6415c1db83bb186e0ef41a5836304fa28c401482490dfb343c16580dd0e4a208439c806b16ad092604b806b04920b2c06e87210e4a209441087510e721bf45b0424980d6344c64d82490ea928c603584c11a7a328c66985c90dfa1cd642c81ea84fb060c04982d10da60eec1b183b7077a415c61b8b050e6a00a413e8a3097cf0f4c6664b5f882600641e9816b194928c65188d0e84fb10e4207817f012e01ac34a869f16be150c16580dd0e421c9441288210ea21ebc13e852b16c3341c64a427d8da21b3c13e47358872060c04982d10da60eec1b1834b076e0ef482b8c3720ea01ac5b08cd91a5632a409386fd213e1cd40d081a5104a31dc38490ab010a09b46754b618d3e060c04982d10da60eec1b18695081e150c82b86d70baa30dc582817f012e01ac36886cf16be2f9c06e8b5b04f6305c60385ad17d52d6e36886d316c22d6c2d68b5297cf12fc0c1809305a21b4c1dd836320ae30dc035872510421ce45f38ca5024e33b25f3c72510421ebc0c182d116cf1b3c6384b5f8d3e1a5420785430dae17543688ccb193617242958be684fb) (ReplayFast.packedGroup 6 0x417437c466581ee03d433e46618e4e0372329c05300e6411a263c0571f4d130e02b8fce88fb3e3c37c445f88be2cfc32f864f1689117e36886cf16622cf422e8b2a872f00b4179c025010d09ee85180ac84eb113c04542498c52353211ec5c9180d08ee11d80d2833f298c5b5417f82fe05ba0c1c07502e205fe0118ff281e701ec621810f18ad024602c80908127014c823408d85aa0c2a03dc08d01261b4c16e83bb06aa0edc58280f302fe0f2c83b906900f605ec4ee883880f702340bf809305ba1b4c1dd836300f632740e98d1c82ff03cc04680930da60b741dd834b076e0ef482b823c81e7023404986d305ba0eec1b18d2d00f5023604986d10d9e1b4c04680a301e60bec0cf803908fa03e412440f3811a028c0bf807b0192035c07980930da21b3c3698cb1196a060c65982d9076e0eec14a83bd069600ec1cb847c830705fc0798cb51962099436786d1011a3f2465e845b00f6036406480d700d6322c01490af1ff2323421c8cc0811b024c36886cf0da6060c04f819f006e299c36886d30306027c049819f004600dc17d817f01e6023413a80290f5609ec83b906902f620e4118832d05e618a414d8c7285e71b44369809f0126067c090905303422bb40bf807b0192321439180430e5d09f640a873284f701ec079808d0ed618a438b427581260bec36982e104930edc1dd90bb077a0d2c11ec6d10da6027c049819f0242414c0d082fb00f608f484f81d319b108f664a81cd1951060e0bf807b0192035c079809300d61b3c3698cb1196a09940c180a1206a0b6414a8297076e0eec1019062830709940798cbf00f6024c36786d30dfa32cc17083bb069640943b3867d0cf21fdc26085f30f6633040c38cbc82ff01ec07980930d421a5436982d320ae0edc1dd83c306d20bec65681cd198501ee03d874302fe060c179800c830701ec3a1817f01261b4c16e83bb06c60d2c1db83bd160a028c36890570306414c0cf866104fa068409084bf08be0b2c0144183812601ec3a1817f05ba415c36983bb06c60d2c58286cf0da23f24079808d00d632f45248cb3192633043338439047a0374165827b0306331211ec06b0e421c9441288210e121ce4648808082ff01ec05180930da21b3c369817f047a067c01c847d01f2129c25f84c3141908f603d817f0d9e1b447e480f300d61a7434a8cb1197a32d413282c50f5e00a430c84b90bea1e0c443866882ff1b3c3688fc9014603cc049806b0d421a5436982d3076e0eec1e1834b06d2057c17d90db196232f466082670872021438488250ebe428416482cd19661954662407b8e86131c04986d305ba0eec1b18355076e2c1403b86d100f6036c329809f20a62bb40d08665001a0f2c83b81f520d203ec11e82c302f609240bf82e5126908f606880f3011a321c6818c6d047a346c021827508722152332c6d10da6194c04f8093033e048482981a115da0eec1a583b7077a03cc04686d720ae117c0e2827b04ea25ec4a280bb0baa25d44c08a4512f9194e079808d0d9e1bf465982c304f632d482b81838cfa33046568c930dae1a54369869f0982330c2a185d5223e32f203dc4c701261b4c16e83bb06aa0edc03b806b0da2194c04f9053033e048433083cb03ea03ec253807b01ba026404d818280f7024c36982dd07760d2c03587210e4a209441087090e72058c04986d305ba0eec1b1835501e601ac03d90df193a40e483846618da21b4c04f8093033e048401b905303420b741dd836306960edc1de8b0500ee01ac82b827d08be039c253809920be03744ff8c948ca7131c04986d305ba0eec1b1835506962c140798cbf0dfa292465b8c930ca632d484284a709622d8c65e465381261b4c1db83bd01e601ac82b8cad198212a406e8721104a1d440f585c91985131e3508695098e194c17d8729070f0e1c67083c306d1194e084810701e643cc65644c781261b4435086950d9e1b4c26382c1076e0eec1de834b0ca6027c17d9053033e42ec1b481a1006e04841e182951206117a329c0d101e632fc65882c5059232d4659829310c640d46578c63052e33040228d31090628fa263c0930da21b3c369866f013e067c01b8a670dba131c079808d00d601ec3698a3100521eac25c84b521b21984329866515560994534827915d528c636e84a71f851b763378a0d05b21b7404c809b1a151b76079808d098e19bc50682d905c21eac014806b01ba1c8441287090e4618a436e8cfa941b1b44369809f0126067c090803720a6068417d806b0d9e0edc1dd90bb052a0ef41a5845f013203743908725104a20843a8873903ca058c64a466f898e03cc65a8cbf196219bc2548cc08cdf09940798cbf0136024c03586d301ba19a439286fd19662084170876321620eea263c0f3012601ac35086950da60b4c1db83bb07860d2c1b4815f05f6436c65f8cb1013619bc26380dc93ff01ac39288210e72403a4c5c4390f731a1426b42f3897e0bca3d7c6cf0da23f24079809300d612fc32a8b6f00720f5c7f88cb9196a32f46588cb3008e10d4084826501061c24412875f21290a461488caa8f57346468186291a3d1ca604981070212283451d47238da21b4c04f8093033e04ac6818c85212633ba386c60504a909f636b86d10da609f237ec0f319c5117e64d909f19950a463148c9a84fb027c829819f0056)) (q (ReplayFast.packedGroup 6 0xa3e050828e8a371ab428d458b8da2162a320c6cf0c811636368858c8b1f1b442c745898da21622213c079084d05be03a816e82eb01d40ba417780ea05da047c073011d02fe04e80be817b027405e417380ea05ca0b8c07502e1148635685208a3b1ab428e45198d5a146228fc6ad0a3d18fe367863e8c871b3c321463b8d9e18ea045c07301150d0e357834286931abc1a443418d5e0d02366c6ab0d99066604f8198832f027c0cb419d813e06722c8c6d10b2110a603c8428885701e4215442580f21092014c45b00511dc603d90d08ed71abc7da476787ba3eba3afc0571f351d1e02c8fa28e8701dc7c2473980f6316a397c07b18b11cae03d8c568e0701ec62a46f980f6314a36ec07b189d1a0603d8c4c8cd301ec625466780f631222f3c07b188d131603d8c4488fb01ec621445f80f630fa216c07b18790e1e03d8c3a862f01ec620423d80ea08f217dcacd00fd0bce0eb829380ea410a140c5cb08862d72139c5e7007909260849092847f01d40eb816e82ff01d40eb817e847b014c7f9423b8c9212720cfc6ed03d5034e04b80d281e701e421640d3831e034c14140dd8d9615e2069c7710e8d021e131808681270d347fa408784ce375a014c6a10d2a00a417d83868053415c169809b0dae1b3c36980870776402c80680e901ee071c0ef80dd0526218c81a872f03820a5c012867d005203cc1248093033e034a049c0872016403416986d3077603dc36780dd206a19f4074872f004a026c82b81c703be0a4c431829701e6092401486d1012619a2079c07b0ece30fa049c2d30da6021c1dd80f70d9e037433e802901d21cbc01286d720ae218c0e0829303be0c5c806900b00f62b3c22e873904922d2c22f80931962324c1a68cb68127060404940dd810e0374079823d062e0b4c36983bb03be1b443678b33047e014c806900b20ae2a6411d80290492303c1218b4719f9092634e869504ea186211fc07b187e31341a68c46847b037406982d30da6021c1dd81df062e1b3c140857d19fe34ac1a6896c81e7037406982d30da6021c1dd831720ae1b5c36886cf03821d0c079847d144d03ce36983bb03be1b3c140857d19fe34ac11e834d1429037682b8087062e0b4c36983bb01d2071c0ef80dd01e6014c806904684770b4c57240f385a61b4c04383bb01e640a411d40f3810e1b5c82b81c101e60b4c36983bb01ee1b3c11f86290cfa09ca11fc681199508f626281a518ed03ce16986d30776077c18b86d70daa1174140857d098a33fc6958c77069a06942518a1281bb01ec61f8c4d188e0d340794087847e24a411e811b010e0284179872e812715f422e8cff1a5633ac12f8a00810f08f434a86a1047e0da4049808701b9067e36886cf0492067c36781810ccd067e36786d3033d199e51b8a2f1469037636b90570382046c49486cf20ba037437c886a8493305c3818657181d037682b80d30f221b5c0e0811b03be24a4169809b0da21b3c82e86f9144e21a42be8cff19b2343c63b82c90202417a049c9290125021e36b9057038208f408d823f12521b540438cad1986318c2518cc10baa172424186671445021e82b823d05a608fc49480870dae070408d86d101ba15f4333886681bb03b4367867d0491021e82b8791047a046c34a86a1047e0da40ef892905a6026c07d84a7010e332466c8ccb18ca01bc164857d0c5209cc26086dd19ae334c06e848307a61cac23082918f3e1efa043c23d0d2a1a8411f836903be24a404382908cd31c0c3288668852308fc494823d02361b5c82b81c10da21b54369868120ba1be450c82790522283a340c6d70da21b5463581a51a1a128c2418a20810f0b4c08d80fb094e026c2be845d19fe343c63b806f05920404852803f010d08f611f905700f61b5c3688c41189a310c623823d0526218c62281c11876097c0d28acf140508f682b82d306961a0403d9057159e01ec62c8c430dae1b443678c570baa08f23a1c07b159e1e0a340c07b1892310462181c90d9e03cc31480ed0cfa316a11fc34b20ae0b4c04d86d3078643c41db88a101d203bc071823f0ed61b4c16983c3076e038c077874320561b4c16983c3076e038c34083028e870d2c3af83c300f61b443678acf0e851e0e03d8c4301a61b5c36886cf038230ec0d28a268ebf08fc36982d307860edc07180ef01d2415c87888a101361d7c3b5c29310c640d43978297004a021c3b3c07b1882310c5678c451876049c02581a5020202a40c587638e2a1d0641287408ebf1b4c16983c3076e038c82b90f1114203a4079830301de40ac340c6d50523130c15e40f380f6311c62482c90c5203cc62d423f8da60b4c1e183b701ee415c87888a10e4a1b443678c991926325411f8ca9050212cc34082910e872a3c5c14681a1e20f0c649828120ae325436b86d110c6070463081a5143a1b94514429181361b3c64d829105921a0465385f3021e2aec12647398dae1b5425141638246058a124c2491a1d1cce01c840a8e5f1b3c3698b1c8e531bbc0f5472580da01bc64c40f3813601bc03d86cf0da60b5462b80f30952037439288210ec63404126820304120a5462447278ae21742386c0770e191c8e16883068e43075c07d47178076102a37ec20b04691b7636e8cd7020a319236ec10f020231d234fc2db0d0119be0398057011519a63278c128ccf) (q (ReplayFast.packedGroup 6 0x19401e4cc78bc61b0c3544cc38586081c14c827e998303e40738255004a022a65cc68505f932de2998cb583b604c40bb440d897a1032657c1dd073a0b641d84cad873a1e42655c6bf070a1b32654c55f0aca1012653c2b3061b045c0604305861a03941824ca585a60eea651c5db0bd932862ed90ac993f166c28c4c9d89de162a0aec12b032d055e0ae802302ad326e16c83b8993313a428c48f58ada3252206c3dd084d100e2018027081923ce47a86e111e532562ca84e90a35324e18d83a0992313a428f4c8d86360d1a28ec4e70a39322e273851a990f0c641a24c859fc2435a316c6510c5932062cc8c7f8326162a63cc097013631943f5c4df0fd61f5c2814c7785b20eda63ac4e90b1131ce3bd82a28fdb0a2431e47c38f861fb2638c20d051d31ae04d809518d531b604d80990c5d31ae267848a8c5f17743174c6589be160a631c2d9073a3fda630c06f0f66422c81790990026091a62dc09d022a03ea62cc3d5088a10923a9c1e50ea602a262bc05f017d315619f8061046d314e85b87ac989f042c07f81091ca1206e20a818d010505ae036852b10363ef40b54c4d95461c52625c1a9015131262f0863a988f167c0e24c45808e10d420a8c43831a0202620c5930b3a066401180be987f014c05f4c3d826208fa61dc1db0262065a33ec0e701ca28c42f0867c986f02a43a981e6985b046c60bc0591f3130560ed816e9827101c20584510b2a146a608c4ef0b261622607c12b03aa06c40cb4c0b846608d418e834293170b24104898a9813041402684870159301e02b8457011509ce2f482728c2300e4096812f01e6182e30586110d5130161f083df0d512f9e3da841295af2b5c1234b8385a604741e3830296d716a40f34b6786320d025b2c44d01152d8e223842696c312b43cd4b5f85a60c1a5aec03102dd2d6e03a81df01f52d5e020843f090e02045aac79901552d4e67280231f492d3e551904c969b077c16983c306ae0ec2141c2c904120264037909921da1dfc3b9828296970b54183472180ea1c825a3c2b10db52d061e38b3f823a2c7259ec2cb21312cce2bd818e95d32ba41814b3185a6432a595c3c706152c76169830a95db0e9c07d4aeb856219043528211068608da574c2b30db52b960aa815d025a0d0256dc5e10c812b3e2b084e71fd92b361e784129577148c0b84ab9808601fa3a9d0b70ea52ab64a2840885f701040d282fa95570d343df4a9f815205043988718953731bc26a4a97a1a6079a509ca1310712a56020807e951f121c0554a718d960e3a536c03b046d299e2e581e694c7111c212433b867608da52fc1652076093252dc6cb0c4929261ea8404948b00ec2034a378f361db438487b5146d28fe221808494773ec411a4a398d9615da51bc0830012104a51ac6ab0db521662e2852703ce21640b24a338a5605aa4a4c79b129128c6170867e945f13fc0a1466d8fee19b2141c245050628a61a583930761289e1e583b094470e4c0c44a21940e020a50ec4c107aa109a3c3c6ff0f0d2866196834b071528561e7841494271d943cb837c941f0f542238408941b1f2426a4a03940e02124ffc3d50811277632382ba931702a487d827e92eb1c4484682f785f21bbc17b48678152219c38c496d856a1b6a4a2c3db07b21aa215ac05d056a126c060493583a21e6a494c07f15b61efa481c2b50db5228602a8fa48d670b1412e810300960a7c359466f889e19ba443d02f0e2201fa434d0870829219e503807e850301ac14046b3812a1aca13dc09504f51966037865889cb01bc54a44e389c61392431c0791f712156088898a82a712c40a9482980e23232413c1cb210520960858b64904712b488948218136333240fc09b17cd207603890ea903712cc55c4819812a21520b1c1cb02c509d603c8274902f072c840473b89561cea40ac0951471204e0728a5a810701ac041407f80d601fa040c06b0101021603580848313025c0c4424580de0912056c095015902c604a80b084ff026413f418b812e062a0c7c097031d105603884148153025405444638136118a209c071082510660388418882f01c420b424d80de0932123c06f048d092e037824a82d701b40b5416580da05920b3c06d02cd05a6036816888c3026c230446581361192055c095015502be04a80ae8507026414144678136119a3ffc07520b91fee41187fe8df7208437d47e390421f8a3cac8210f291cc641087308f3720943cd46f3904a1bca3dbc82510251e8641287b68f1f1e843c7477b8f421dea3a7c7a10e9d1f6e3fd87da8f8b1fec3e2474d8ff61d32406c81b10191f0e40d87c29003206c40046ff90521bfa404c8291011201e41488068f3f1e7c40c47f98f3e1fe23f3c79f0fcd1f4e3cf87d28f531e7c3d447f78fee205a3fac8150fe91f9640a87e48f2f20543cb4757902a1d5a37bc8270ded1e9641387a48ebb209c3ae468b903e1a2a37fc81d0d15007637f801c8df71bec00e46f78dee0072379c6f300390bee083806b05f520e60378cd48f7f049c036904a8f5f01dc80247ab8d7a3faa3c8c0a11fb111d605184748187027406140c1813a03021a2c6af06890d1e35783468f0701dc7c4425380ee094a23bc0a308ed11ee051847a8c7b1b3c31e425b80ee096a12bc07704ad095603b825484b301dc12c429581420a52146c0a10519) (ReplayFast.packedGroup 6 0x22e422084431ee63ac428b852711a921fe41888df19e210bc039887f117210ec21b85250866235428b8df290ff33c403b8075005a346c21c8f311d6a31542958f0504c221fa46fc0ef01c206e40ff48318056007c2cf859b02a91ace03d8d671a72358c359883111be174407780e120ba346a46fccf1085e1744422483180f201cc67880751bf237ec6bc85c30a4e174446f46b39a7233c403c80751d0622f435984431d623d442938d648d6701e445e8075005a3dfc7a98eb3095a09941628c551e0617443598eeb0b9220c44134e8399e201dc03a843b08723cc475a8e831ea93a160848265058a1e6c5c08709000a01fa741c52b1acb099443f4d6380f2358c6b28e8508863a0a6b2c43b08723a2a6b1c07900e635946b14d6780f633c403c807500e636747438de31aea359c6f44e8799e201e403a8e871ec63a8c753c52710913a1e678807508763a9c701c52b109134e603c90951a7210ec21c8f6c9a733d8c2218f609a5f34e421f8d2e9b3b0f0c8434d1b99e201d40398d9d1c0635f42e4852b11bd2106678807900ea01cc6cc8dfb1a3635e429388de80f710bc0788e87205a21047bb8f81087210d421d8f7d00f63db47cb85d89efb426c7be407b9d0e21047bb807b1f01398e10486589a8f08a419c883b9a9a17c203dc43b086a10e403d842f005e007c0168d471ef23db47aa86db18aa3c142038649093620ec7314c31859230c27c0cf77108201e47c184431f013dde4208f7690770a7c41d509b805e007c28b90978b3a101284ac07900e6378c6f484371bcd424e3bf8246a04309748105091839607aa821c02f003e1ab42044f77a08640fa420c8411d0e10bc039802f003e3ddc7028431210637d2843c0f101c20c2a641cc830ccd421601487029ef738042428d5e9eef01cc42080791bf921064208435087e01e47c048419eee3a1a375c6eb10813b9e77284391dcd3dde217802f003e3ddc21c90831ef53dde03c802f003e3ddc841c5150811420654b8d30a0fb098477e46b381de038403c81ff040206840db83bd0d663982797cc5521023c0a45ec07900ee3cbc45e8f2c9e073c0c2218f009d0f01e483e8e86a1030984440507da0fa10e4746507d80e635a26b3c529109135966b384371ac941de3d8908b1f7642640088164a0eb1704816507390be1b7c43050718b42322a836c1cb1d7141967b09063886a3d6a75dc2af046938ce7198ebb034e38ea719c1a9034638ca82fc82d0f3541761e28200a0af0f4c2304d23839e348a829c82b1701413e8268de29037006c003881aa09b10e421f8f56a097165c69b504998a602aa80cc02f003e1022622c3cf188922f603c807700e610dc2218dbc917322f42a38551117122f645e854911bd213e80c82f8908b213c422854d1091411e3d283f4a08701e403a80731c1235fc2948dfca07f01d403c903b8a7a212281ccd3f21ad3bde13282611ded40c61328836a05b216c376884ea05701e40398de304c23bea812c457011d408e7d2802504a5319e38787b10872319a810c2c50cb1404e4148246843b1a8c353821c9fe7076c29981708ec704140e881a70afa2a3c3b18ff2a02316640e2500f879e10cc209500d840a402e16682469443135451087cc9f87014c7e1500580b240b27fdc4c1084d3fe616b82a9060d3fde1eb84749fe704940d3818a9fd70b1c08190989fc33fa41294fd98afa063a7e7c06d03a643b27e2c3e50d513f0e089808a9f7312fc31983e508ed245e4ad8917027e26ea7dac07704aa00cc07d474b8e9606aa7d7c6d30db53eb62738fa38d8a1aa27cdc0551ffd3e661f885dd0bd51e2e2cf85d48cf30b8433c4335844e0cd43c5878d10021f6c2f686870a0517be34384fd0bdd14ee362853a9f270c7c0a583468aff16ac2bf473380461cca56dc0a301422b6a7c7cdb91e3210d478d4f899e123c743148f2495af2b5c0414f178c523c5a7c2c2250be10bee0e482fa9ceb00cc1294e738ace34b2345c68b1cdf1f6c2804e518b4a128a6ebc56b0a313536400878a86670c441994d4b8b36157c6454d4981d603a41dd4d4588ba15fa6a1c5031a830ccc69fc78f0fb92d760748b5c9a7b17ec3544d3b8bba17b269bc6af0db534d610486f29a6701040408799102934b635e86cc9a570b5c1098254950f0b446924a75950e29fc1f78a749a5343341ca421b8432086c3544d25841609525b1c3d516c5348e0938b809a3f11dc5b685971939347604d84b30f35346e2e285cb1c09346613082050455345e1af816e9a2b045c15380c09a2707741ce81969a230474687c1d901f5343673d843f1ced342e260842a9a130b3c1834d07859e0a94682c20d05190ec60ec83b0972300e46638f8702a92e365c78b910dc21b945c64b9198721bbc5c84b8f8dce1b7c3758b8e99e301d46784c7f89de31fa681c5dd0bdd34060328aac99ff120c2408e1a99f333e41c74cfd8dde30d267dce731cea18a47374c439886104a67cc1d90402159c0fe8cf78b3e1742678c0790a7933be08a8e2099db010424180aa99d715f42304ce380c20562670c61504b506260e7812703110ec616983b099bb042c2548b80945f01445174cdb81420b6407d4cd99f92150466bc6450c79335609181271c19334e09b83b4999f0f5402f849b08152e060368b8098fb31f40cd4ccd8536332e104819a9993)))) (q (q (ReplayFast.packedGroup 6 0xc260f680731bd50bde0f68073005e01ec03a8d75024603c46f5406983da01cc6f3802f095601ec03a8d750246365441581cb021e41d4034889105ee0592034c07300ea35d40e580771b7201a401587552132079c16481a1034636246e542f78a5637aa0f6c1ed00fa20da0f6c02f087201ec0398681085e01e403b801f005a07b469c90651a4e3c7c69882491dfa3d1c80c8511168e08d20f6c709154600bc21c807b00ea3a9409180f11edd058e7b88f6b0c523cea078c1d301bb14ac0b2402f80f2037401780f1209a3d82078c07b00ea01e40178ea30246037403b8f1b008610bc00f802d1ec2042c07887090e5a34c41848efa81e300bc06e807500f23a8c217816303da3d84085902d1eca074c25685cf1a4201cc37c82f71e860f1c07886da85ef01e403b8f1b00d20994162905e83db01d403c802f1d463d8c6788ea71ec900be0b180dd00f20bbc420802f1ea6110c7a8402f908210bc0f6904300f60374021807900e61be417b8123078222f4124870b111e2354070802f003e02fc20281a110650fae64a840487830bdc0918109008610bc03c88bd04921c2c85b888f07820fac72f84431cc10fae017801f07d611fc20343eb80f200b405580ad034e359414b829b1d8232b477a43c1803e00b4184d019046e13ec196814485ef01e403a8eb308863ac20f6c163078a037403c81ed0d961bac42f40f181e20384017801f0612192420342ef81e23e5a0f6c1ed088611047b941ed9eea10fc7bf416381ba01ec03c807702c63b7c76b81ed1dba0bbc1e082b305ee0abc769826101c2007c05f807919a201cc37c86db10f6167c44084cb1dd10bde1e082b300f2334403986f90db6126417b43c181e2038418342ef80f2010c71d80ff05de0f0438c80a9052e03c407083c306050f06177807900ea3a640918043085e1cc40a184fb20320bde772843f1dd10bbe03c8e3b00ea3a640918043034238cc01580ef032e0e4c07880e100f20f0c6898edb221201dc03c8ed704120b2407f8095085e01a4017801f03361dbc3b986fb0e3a205423f83eb080e3b920f6c07b00f2058c03b8ed701ba03bc0158249058a1c2417781ed03420bdc71d8e331a26065c76d839319990bde03d80dd02c601e40f681a100ee3b5c1248711211a0b14132810901c2007c05e829705ed07b603c80751d32048c03b8ed704921c2c4478043028613ec7748079085e00bc00f843f08123b9a0b1c07b01ba01e403b8075020e31040b1896d03963a7c750907504921c3c3ab83c103d925b606e807b00f201dc03a896d1e5a3ac47a88c51049125b606e807b020e010c217807900ee01d421f907503ce1d5450387311432092474f896d1e4d286603c80751e9a3a844b6d019024620ce27d814282c7310406e810700f6010c03c80730df204f4070807700ea20cc63e907502c6348478d8ea3205a41340e58a970b3e311c4b6902a82c731f483a80dd0886310403d8107008610bc0348a5b0246072c1e181e70eaa1cc444881411432058a52dc07900ea296a63ec0791b3a3d82419cc41106531460e581070e1e1d5c83a81e69883037403d810701de038403c80770056007c0d081a9034631047968e5f1d9e02f40cb82970726314485582a71e023cfc6988205059231f2628c02b01de065c1c9807900ee3cb47a88c5104921c241778d1319963cfa52dca5b1d65310603d81a101ba10fc6208443035201e42178cbb1caa296c7304cbb81ba32ec070801f017e02f432480ef005606642cb807900e61be42498d2f0db532ee070801f017e02f432480ef005606642cb807900e61be4217849d20861b6a628c07900560b141648d131e6d31060d181a100f201cc37c80e1003e32ec7198ecd11aa02fa417c2cd05923d0206ec07900e601ec6f180dd105e36648168df90b8201cc03c80751af2072c091816511221d5462886f901de038400f810f03ce06840d481a31ab6362c05f80bd18823e7a51cc1a9020202aa417cd6300e601e403a8d790246365c07881f91bf237f451c882f1b7601cc03c80751af2074c25680771b7a03c407782c5022243541a583b8947301e40398a391bf601d46bc8dfd03a637e425681231b2e07e407880e10abe366c6c580971bde3e5c6ea811121aa0d2c67c4def80e601e403b8dbd01e20b146ddcf971ba9366e03980791bf2068403b8dbd085e03c403481b31ab602540248105203237bc5478f970e2a3754162879a9b2f03bc0709040947301e403a8545207521162d18c8a81bb01cc03c80751af20374422487f805e007c2cd909681bb01cc03c80dd0a46378c43f856d20e521fe2178a388ec701443b148459bfa149c6fd40dd80e601e46f1852300e601e4217884501ba37ea418cd971b3610c46cc407b80f6210443f883100f201cc6f18de10862379a6c4cd131b11359e2188d7a9a3736f46dd84311b812a5e54b807e90ff21fc68d843f106201e48324d65853e02b268dcd1b106201ec217807914b63d5a6b1c0ef01c2417268dc439106201e443f906498ab16ec3fc873e91bf1b2c83948d58932126c36d48b98e0a1362418c83110ff01ec420c6cb085e1892418c07b00f201cc41885151ac239e421c8e7a906310bc80c46b38e7e1fe42df407b8d6601ec6788079005a34e46b1883111be21fc42088bd11723dfc77585c91e5d22e6217807900ea) (ReplayFast.packedGroup 6 0x1862479c0f7077123c62d68be891df23bc37086df17c123be5f186e717c923ae47588ed8dc21b8c5ea48eb97c61bb45eb48e991d223ac37086df184d23ae4748c290dce30aa474c6e30dda1ba461c48e7806e00e414a80f916d9234e07a80f711a52396013823691c713c401e48dd8b3a28d2282c50511b71f6c40148d9897e0b6c469c29500762db23f5c1db026206622bfc7eb0afd23462ee889e919f34346b048cd8ca2197c5da48cb8ca2197c5ed48c9827e24822bfc4df0afd231627986a89187137c6328fdf0a01230609f8908917f04444a448b5916a2dfc3708b7a916b1b943778be291672c0c3778b0e91630fc47eb48af8c32186c21248ad83aa03ea455cc210dc2307a454c13f1229229610982d70529228e2a88547132d22760ea81fe912f042c510489580ca304a449c101186d21660e688588503042c140482b896e20aa445c10b18cd221608c808e8127099c0494883812a3faa43fc111197121f608381e682d7074c0b546118982184242ac4af10a9054e085815290eb012c6b2486f84ce3bda432c2d12045215e0e88fd890a71ab47d6483f808a346241ec105151d20ce1698d10904701246254821820a2d5a40fc10f1045207625a8820903312c440f481585962072409c041103120462cd8dd6854716641514351842a0d42407c06514b5202e254887e8ff7012451c47c785aa3e5a3e0c1d702e11e260988ff28ef70b7c67047798b3231fa3bbc13118291dd608d8b528e9f046c13a468781fe205232ac117102506b604b86cf0da2026c65f8fc9197a02646598b0519621954662869d0d2a06b22f7c5ff1065123679f8f3d086a373a150c2a101820094013828f01f211da245c5f519950a8e0c9858c85430394073828f007611da0d5c1ab10b906b62fa861911e506ae41f81ab0542026c04a85ef0b8206b4246848b099a1a1c377874e835b06b432387c70ef61bbc04a809911260a8c45741ad835a215a343c3f310a506ae0d585ef8dda21420d5c83f0db206ac2e842a384520a8a0d5c1ad0eea06ac4298545035a0a8404d809507e612343e087fb0fae141c28086870bde227c114883d0c8e222a0d5c6d9012e025404c88db0c8e225c46c822905461de43a685d503c207e40d588648eeb06b4150809b012a15ac2b687750eee191c40584cd07de122c3e087fb0f11202e37388c48f1317c411488a48eef1b9c47747758dce23e23a7c6d9115a22a4455856b0ba118b60fc878a835b026c04c81ad18da18b20d6c2a10136025440787c50916133424683e90dde1b9c63588110e9e1b6404b8775118a23bc45888e907e623742b585210bb204f40fc81ad10dd1dd604d8095101e1f1424584cd091a31ac40587fb0eea174447285dd113e220a3bac77511ca22fc1f9856f11ad1dd62b8856d11820fcc45a42a18eee025404c88cd0c92191444e88ed11d61dd415082f111091dd604d80990eea2024316c62d11e11dde04a80990eee1e24468864511ee228c636822918e620423c4c64911a11dde3bb88750c8e21f23bbc789012a026411482a30eea202463687770bb623cc37388950c3622cc32288c28eef026404a82290546349c3bb489591f219144694875912a191443a48a58dce229244fc2270bd91e263c4889f0c8e191444a489f8f12227a463c6d91a5d227e43a887d8c92233c63685dd10161fec2f6822710f921d644f8c6d0bba202c3fd85ed044e21d23c4c0970136025404c822905461ddc3ba87890ff63f7440485ed0be231b4343868907e2160c19b86e70dda04f4463864511f2236c47188f511cd231e46488c7119623d44694d2f8a321a643664d278ff617b229dc53b05e515862b085189a430b4412c4c6998d2000c00a8c4286a30d4412b4cf98416095a443c34d1975092e1a682670246010c67c8a6f01ae0324443824a99f3010c133873d1f7640bc387824b019601fa678c709010133461e28cf8999b12fc16d86370cf5332e40d90129977081412f824498fb01840ad4c5187e6340a620c59b0a352ede36286c308512ece5d98bb70c9e2ee25d9c6570ca22eca61fc3a1054a3f42539c3f307e229ca433c04110cd2d1e0898c3e952f01547d04a5b854a2866106823492db13a42c548df820a12bc13d48bd8d522514440c5e5007921fe1e8848108c11d4e06b80cb034a0a74025875290f7180c7fd486781fe219a42fc1390b0e0ed2424c11920492106083807e906f010c084807e90671a5c347869d0d463fa416882548e03025c09381cf0e0120ae04b80710a4a074484e900e8e3b046c8124069811e3ffc0738027084900be2fa900a803f01d400f8069005e1c7421d84391d691c7603a80731afa10dc6bd46f98b42147a375c4311c090f060d980be80d301a400fc8df003d0c2626f850085ef081481042ef869632ba0f6c1010ea501ee04a809b1c9101a6217902d005e01a421c843b086a3de443f801f0bb201ec1778f5480f701dc8188f3080d301a40178529207d01a6017807319e2380c704404f8ada189200fc02f00f601d4039801f005a07b46ba81231bce12ac18481d30a560f046e880690092013c6ab8ebb1b4d01a603981ed085e01ec03a8d751bce00bc2188de1061214ac17b8737111e01a480c807300ea35d4091813d01de038427d8143034207fc6a58848878301cc03a8d7500ee36e4162811120a5)) (q (ReplayFast.packedGroup 6 0x273a4c4c3530d5122ce4c488b2939f0c9401e49bf85be09524d1c9950aa6266a4c8c06f1d09263e1a4834706320e3a4c4c26b04ba36e24bfc14f069125a636284f3064a1aa249fc0bb1ca1228e66e89d30b6627222a6c8a30a9923be4ec85a913a122ce785886f1ba1219e0388c689077258c49f898e86f70dec492480d8b3e28d2402c12d025e1aa23c3c37513211de63658f5a874b0e9457646ff8b3e1b6a348c9c5134a15244e8468b936e152c4e3464b938a1b844e045dd8bba1bbc37289f68bbb2634370899088d711ac4e145558aaa26d22c6c9a10acb1b844d2446b934615244e7402d993600b42a28cf6866320ec19843ad9d5e35dc21c8eac86db167c7ed43298fa6135a190c6c70c490c2614f886685431a1445c41f781ca038c1dc402d805a192a0dfc3d5085100b664d802d0ad6013a0c9c6e70dbe27da016cc9b0c5a00b2019c4df09ba2fb2016cb8f005a00cc0c98b8d11de422464d87790b3e07e42c685650bb1064e3e1832106361a9c64082a1160e064c2ee81bf1a822bcc4c741bf97de13745684193979a2b4c5ee8b2f16fa2f4c2708b20816b089c52140338066326c19081f68067326c2cf8329006602d40fc81bf075a05e40c989bf13aa137c5a18af0816b25fc019c32900660e6c0df403399360c8418d869b061e0db43c3803309be02d434583090d2211ac3728af48613137c114830907e211ac5de86e516e502d62b88c2a80671bfc0198805016a1a42402c229101a0fc468188050f1e25a45478988901b2eac3728b708dff00cc37f46b98dde2682345c4df0bba20345898b0b15f61ae4345480d8dde2f6c58046ff8bba2c4457b8b0909ba1ae481b8f9886db0c8418d878715922de42ee88b306da2ddc59284e10dfd1e1e3538c808a03440c26c402d805a14043e18b8c8b1b163426f8bdb0f0d1f0e3168c9a8f0f2efc3708bba8b1b163460e43098f860c22348cacb17c62b1a325ccf7193518be2cf85d28a03326c2b38cf6854333f45c541f78b3e159c73985d303ee3342016c02d0c961e1c15089f1136218bc1f98ae117de137428087d910022a7462842a1993600b43258b8d03f2167c369819307420704150858f0d2220323c3c02d0c96270a37fc6b90dfd00b6016872793f21b844fa458d8dc23062016cc9b0b3e1e1c016858d03f20eb40df81790e4e2bc44df84df1687267c1f885010faa3f742c085b30dc22ff2578c59f03f20eb45ef8af11772137c1f885010fb220047c28ab28e4f326c016858d03f2167c1d687270dc2270426f8b42837f326c0fc859f18e606fa5a1cbdb13411c9e64d859f03f20eb44e284df17b6269237fc5dd0dfd16364bf802d193622d426f803308d616343728bdb16e516365ed8bbc88d71bbc3708bdb16e900ce2cf8726805b00cc01682a2875b15c42ec42a393ae1b844ec402d874a0e9c016403385460eb41d7802d00650a8e64d859f0da628d42c68033806602d637286ef183500ce5c486e1170900b60198c9b0326304c05a802d01f611ac151458d8f0e326c2cf81930b1a31ac0f881be95e70cb43778af2966b1abc4064a9d844a2a72325cc9b0b3e1b4c3258a34964317745904af3986a2bcc5ff8c2f168617746884b218d7234345474b07960e1bbc5904ad1966a34445c34ac995a21bbc564436d8dde2cb41b68bca96f32de43778bd09a83137c2708bcc9103178c4404d39982a00f245ec6c1117925261f9894918a1349e88184d4985f2c845478b4291b7236c18448ab91561b8c3768c2e9937349c64d4b5384522d4a5cbc3f307e22e5a697c3f11341349e3768d198dc627da3e1c8db1a0512263e1848898cb19843fa85ba8f0f00dc632436d84520c4427086b90f0e0db237fc22906221bfc3fe8d3a9a231ae4686c3110f0d1a2e1f8868a99c30ca46094b5396a62b0266ec5ab0b5a271a315c5dd0c5516362cc8193063631ac0ec858d092e0702662c2251249193e08c81c48bbf177c35b864f0bef090c2fb4cbf804a00dc0ac48c391421162406c64b0db518be22e83f30612230c3ec8179101a18bc1d04cbd980a03ca65cc3f3061232ce46d85f0996304f42a285029937277c37089e298e70c6c1c48c7298ff0c4426f8d42837f06fc0e0805b02b115362a6899498db31b44cd44f189e21aa263cc88f0f5931ce7e8834098db15244e4454d8a9a26d2635cc9b074127861068c3686f3154c2aa899a86ef0ddc1bc892a8aa327844d18551138524fe1ba893e8067027c0198c1298cf177c327862a98cb06446094327864e0ca401e4c4b813e02740e14c398136337261bc2cf051d30ae1c586cc98531b8437189de984f13042124c1f80b602f2478c5ab11e1291e1148a46970f2b845c38a8f1669305636185e50d512fce351869917e52f561908bd502560e82609c3a105b20a3a5f9c24f0c312fa62d98bf297cb1654274806500c2147a5f1c4df17b52f8626e8bdb87e23e64737880297af1b4c7c64bd586420e841d78198976b38745bfc52b1c49219608d886496f705bc2a1462f84e218ba5abcd410a0d25264a4880296a7089c52745eb87e617aa19ccd4d06712c3e1908b058d860da2581c5870d510db6188836d06612a3e188836d04520cc252dc3e31f89291e1138a4694731b8c5154a2180ba02fa4a4c7db0a0d23e61ee84bd08ed23de09f8c788a7714ec29e48f58d76) (q (ReplayFast.packedGroup 6 0x1e443138399182535de335847f0c4e11da56bc00300262b5a69ec449011532166a68e148eeb00541638685022212ac038876d0fa6136c2e38e24847f1dd4707823f134704c4434ce0d102b0744712477583921ddc706475f9dbe10bc6168e1b089e38746bb85f5079e21a404c82cd0bea205425c875f0eea38623afc34b02fe383c6168e1b079e01bc12f8e110ebe10bc7108415021e422c48ad09904570734712419b840e0a64115819b190a433a2abc6011a791546223887a816702cc0e243798aa2268c1bc85571371154e48789150aa6247a7a1c3411fce3d0603081549127069402585c911253cfe298852d0d5117e62ed85f89e7b23244e2453f8d8a14fa744cf3d1d1212147104f3d890e120470f4f37839614a40b44f318956172c21b84da9e5f01942054d3381fe34ca0adc05b02b53c163e58ce908c53ab61a5881496d70f5c7564931839e3eec83f875702ca2dac0c54925924a24c409f89009e07042c22184db18de0202780cd2b150e0af277dcb8109423bde00c84129deb07741d048c99192259249bc9371256078c4804197826e065a775c4ff08662652774c9a50dc6266a772c36f12593b7e08d808e8dcb24ac37289409897053c2d18c4a9dbb15ac6204adb8c8e2b6a247c0a7091d3b6e0d38e369daf164c2c74dc79b6a18a46e34ed3834a079a649c0a1013e324a195c03b00720caa767c4f50b113b3615e8ec1822e02fa75dc76b1622018466e4b178b9207340f54ae389860f2a55ec12303a60592550c1a11d4d294e5298b17044a2af2536c06514da1022523ca4715c6088c5504a8da0f62a3275ad0670fbd06360c68c1c9d67258437089648f47419c3d14eaf89563e5460e4ead8926102a753c105183a120c8244ea382162ef2750c16f006e096a60dc13f140923be0288c1a9147228c47789e29aeb04446ba4e9f8c8e178431e4cdd85120a2c11a46b78b4233722fbc6b70bed3a6630c8e8706ba1aa2743c2dd1fc13a16356836903be2a3c4298170948b009452240c380b6030a741c31d068139d608c81fe87c713bc1f1498f931e0e42737c06b1cdd131636a82b9098939be03680711af1399e0e781c91ad907a62e481e89ccb01ac08482c30cc1398636c81c09cab1ab436885950db539462c9859f0331351636c82ba8183014c06044e189c23512581c6d316060e82724c12b025e162a719c5a30a3d158627385609c5f06a40d18e2e9c63082c1b18e0985ba094a245c4b90915380e07f80829bf70b6c14a4bcd8b42148257cce131cca06947334ac39c36384c70e84b9040a0f3c2198bcc956f2adc57c822315852ade1138225156d37be73a80fa9b3301146cc4de9808a02026ecc035080d375e09381649ba3049c0c54dbd84360a326ddc1cb03c9369e109870c9b3b086c3c84d9b9ff21b6a6ccc26b00fd365e29485589b2b01040404d8b8a52265a6b2c0231ac9362601c80230c8a101a6bec099012e38c26bbc4af0972397a6bac2c7203621fa6b2c039080d1cd60e5873514dd358e04c82c3053240723d4c7a90e3d355e323880c94cf043c5334d4d84260b5c1294d43823643e2590c1311641056602a81589a8312f41ee80f29a5308cc37e8d2386320e0c03083429a23318420a8d0d802a006c32c4d03897619c267ec12902e533de16f825899c704fc199484f8212213c041471780ca1c5c11c4b738d5e2dca66ec6cf0c8a28d2668c3831fcd32661c18b6699071b448254c8180ca2c22639c1d5032d1ee608887b898d7076480b417d80d605f2634c60916c508c61188b110f21314602181250346041c623c18b16f20202621c34d04ce20e261ac1d30a4e2c02617c4b7201d30ae2558529201d307625883d3082521f62e281cd10f928ce0e98a3298370f3c2198c1989fe0fd2234c63708d125b62ca896c97ff04240414bfd8e1e02025f7c5e10fd92fb631b847683cb041c0f290d301012f8e29588168fdb191c3f649bf8c2a26fa445c4ab111521fe163887e91b318dc46c4875820621d2411c10110452f7e2c98c9c97bb165464c4bd382521f025c8c03b17212bae1528aea97a3041c84044a180da41da24fc4a10db2127a5e6c5f510d200ba5dfc1cb16012ef621f804701011d963b2870f00fe001c1234817911610e47dd8817003200146214bbb812e348a5c7c30105fe03ea5c5c0631faa05525c4c055011516060c08580970f018c2024b85863e0d0a5bec2bf057a0bfc14a4a4b81ca292a060c11301812de64fe870a96ef07e4623495183aa0ed241dc1c5038204ac67144f180c605621bdc6c509e10dde41d895106ee0dea5bac9410dc624da5b9c319198d22f627388bc82f719a40bd83869613028c5844b7189ba2e7a5a1c6d115e7273c5a144c58cd22bcc2624b4389de3e8a597c2cf05192c9602c8ffe9643076c0b8417ba06a05ec14d8666907b013441e4b1186360d0a585c1dd07692c261eb803c960f0594008879a9603048c0b24af79a521f5257ac2d905292bce367887719052bc6314827e87c70f8c23a4aed86d2077c0b84ae19bd23d241328f2095a70b7412a495186ee2542568c52b1a452b2e18c8fa2959337647a784351ea12b1e36189cf0d512a76021808091670f544ea486f9166369c4378eee951f0da4521c1350d5127d607280e3076d231636288c493e3052401e49d5863a0c7c01e49cf8646) (ReplayFast.packedGroup 6 0x1f470543af83b2383a03ecd4f00fa041c1d78e272042082c708804500fe1c2455181c703ba2cac66a8164875f353c083807d038e4074413903100060014022889b1c220b1c1658e17075e3852818c07d020e209c494902b83ba3832811c0451c213cde07180f5204501f607180f500fa408c80b902b1e6e01f2816c73f0f6a105a815c0f504a600940718fa500f93cde79b85f30c0a18247138e1d1f47038c60b8e1b0696388425c83cf086210543d881dd1f7633545198e249e6f038c07a8fa285af059c7078457182e3f6c7118e1b1c3a388479b8fbd185501f607a8d4f00fa349412c8e1104da0d5470c407d80fa05a60ef8e0a80fb181471386091c3a12e46a7816900fa38920b4cd4f01c603d4129820b1c2209ac70b830b1a9e09b470c826b0786385a03ece1d0a56389c2f981c7069605a439f87b5201e106403e80150032226c16382cb1c2e38541d582d6a04303d438645bf8a4a30bc2df87f50f61403e2958416904f0d2c6a68e150596026407a825304163844012825901c63e946a788270972182470e4f97887238827aac2a5060d350e1a58252875f0e341d78d069977042c0be4bb596fe382a595c6050a4600ec5da8b17898203ca579c2cb1c4e0b0c70b86051ff12b0e1688a8704b23e647084721823a1c82432c10b162d217e25483d108c521261ee80a300f2317c62e864d0d0a385c30485ef1a5634846a08af319b11f1e0b38e0f021e103c217845708aa388c70d8ac30b960f3c1e48f310d0a385c6a183bd0f8e382c615907921211f1e1de81671c1e172c08784ab0f8e17cc20a87b10eae219480c81ea8f8f0d8c69043c989561f34845825d9eaa403a0bfc5ef06ca317c62e835d0d5230b470d83cf0336059c70789150862387c20a87b11f76217c6a141678f8e38741e48e2703363e5c65d8e130232212460b8e231c36403c3d9902f1656385c16281671c1605fc1a5825c96570b845954cbb9f4e009416e82550c12181470e83c91c4d1f1e227888484bb408410282451976097470c87c71c2d40862638e1094bf00440098a5e917f1a1445f501d8976389280dc08b1a9d40660e5901786c6382a521c1331485404e10382c904c2091a805cff31c413fe67108ff30236353c710811d1c1e3fe470980e5202638748058254a0270474707811b1a9e388407e8b7f102d402e07e811b1a9e388408e8e0f1ff2384c10a82170076072c0738c5f18ba109c0798f3f085e148c7118de90b961c243878aa30eae05a4848834b077a07da7fcc099059209844138ff3895a38920bbc5230a5605da61ec1d303a207347058e0d187a383a306c2dd18be317401b81370c1a1aa446286c104b5183601b82dd0c1a09523a1caa30e860d2c1b181691c151d0e302874298f712b463d4feb8c4e0a527f0c0571c22097476f8e16960f1f343e48891160d3f7e227808e9fb7113c3048cc1084d3f6601080a301be387c0458e21089e245470e407380e6046c07d4f9984da098470c835b1c2533264a28cc89b3301dc62f8c5d1b3201fc708803f0416011c01e89451c3524567a8810f00e212a404d8fd91c2e369c7cc89149fb338946168cff021e12a42e484d50f9a422c60e85250e3a388a7ccc4a907a6422c20a85f3021e01c404d8da71c4a07342e4879b0f92207c7cc868501ca039c33f8e269faf11545924da785820b0c16282c71c2a384c6d38e269ea310c470d80591ea13a8612e8205058a12ac038811101ce12fc7128e1f01363a8470781cd0b921e6c3e48f990862305c70d4fd5877e07aa7ccc4ab09aa305c67f4ea1813612ac0388f831f321ecc845902f213209140e981d10696382c61e8e0c995f3e0c0388e17022209ac02280830e12419c8358caf1c260b141028f4f048a389c1a584bf1c4a387c68e8c1d03a607442918e0b196a3832657cf831c2e0444135804501061c4c3e98711211a1c248338caf0be60a6471384bf1c4a387c60e852b1c160d8c75042999c2e09ac08882c70d0a34ac17c82991c2932be2538111030e387c25f8e270d0a1dd63ba84da82ef05dc7054701895e389a1cbc39701ce113c01d8609084d066e25b8e2482cf3f5470982c5023201c44248c171c46386c1e781671c32131c7d38e11007e081412e8e210956044461587010f5a1ecc70690a90eba40bc122834b03360f146578e1482cf0b14131834d1c4230ac3d887b31f7640bc0b3801704893f561e48e2702320b7c3028fa3872e09521e4c3c91f46385a7e2c39307750f2661688491c4604642618e1107920b4459543c9881e384c561825f1c320f2459f4fa38232305c70d8f97097221240478e23085e403c710908b0d0a04443e68fa29f5b03e41e391049f47136c2e18e249f3330747cbc52316fe382c7c6c1d70305022601180889f0b042c0414f83887210dc2188d4f1c461d1c70d4f818532097417c4775887212e439d84170eea16bc71242d785ae43f242fc34b07560f1c1d18e0f10be072c66a8a6e9eff0f4c1e88e1d1c363df622480909cc702647314f7786963dd670a8f73995e38327b8c25d1ecb38447108f638bea12e408886851e9e353c56f84c71c46383c79884370f9a422c20b8f558a4a38927a9c5f50972422c3bf8415003600ba7a8c42f1ffd3d3e08882cd04ca3d3621c848a9e930b14037865921da42cc10182090fee0a5c70a866b195a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34401c803101ba113c7138615084d08e671080d70cc603441b18e0b069604841aa8a6f1f761c3c5888365064a00dc11c89bf1c4d08e60b580d1004600dc16582c71c2a385c1448af10472408a331c0d1058218d601b825282d70344160803704a6034406a8e2705963854452839d1c1a00e4018802b00460c9c1c9812106960d8c705813b09ee05ac70e8fc91c4a387c42b874511221efa0b5c039006200ac01180d101aa389c1658e15114a0c9c1ce8363027613dc1d182c71c2e0b040b58e1f192e2db20b5c039006200ac01180d101aa389c1658e15114a0c9c1ce8363027613cc27b8e0b069638340908e250afa14ac0b5866317d5081621c8f511a9d035606882c1006e1c32068c0cb0582048401c8023005600c403e8e13059a0b141648e271c2e385406880731a9e03541c98327073a38341028c3f1c2219ec712863509ee2db470f8d3116f2215a31acc5f18ba155a102ce251c260b2470a82cd1c4e18dc70f862701aa0e747068393058a385c03e8031058203440398d4f005620cc7078e2101b6035c09080390b9215f442b87450e92281c14887f908ce16ec00483d30a463874613842f06b5035670982c51c2e01f401882c101a200ac07d82c91c2a00dc3c8830118ed03467098e21059238541628e17059a389c06582c1024200dc03e8c5f18ba389406883bb18d60edc14a834b064a383c1de83c30c6a172454783670e6a382a068c2cd1c4e12fc70f84c11c3a0f4c712802b1c420b2470a82c51c2e036c06a80d1024200e4011803107260c9c1ce8e0d0afa215c3a287490522119c40586271c3630fc70882050df601146168d4e847f0d5c11f4bb3885e170c25682d70fa61fe426a847f0a82111c2bd8e1b083e16ea5d6c40d1a9e170c25682d7088e386c5de841f0e121c4c3f787d30b7620942bd847f0a8128c66668e14883f01e421785c305ae074c0e881cd1c163834707809f02622ef438987d3166612f44198e171752107c25e80470b8612b478186851462389a5d4c07d02e116d603584ad05ae40c210bc1711c1508565dd8c5f18ba389410a82171e7e388c2e18e27042638541658099095e0b5c01d80250b6a109c634842f089e386c6a7806b0e0a33642778fe90a72382c0e990308e0b12bc70f8e89166618a41e88f048b6b389c70a82cb01320b5c07384bd083a387c32186292036170c257806b08862eb46088bb317722ea426d85b50e092eee01d80f31a822c5c21484a71c3e389c7128bbb1c26084c70a86290896113c2238e231a9e386c67f85c307a23c144124bbb9c4a129c5dd4bf3839a31ea5ddc42f0896113c2238e231a9e386c67f85c307a2011c41288970f9609846748e1108c608343148e14967f0c8c5f98c1495e30b5c62f8c5d177a386c4a28081085e10e42218e1d1c4617bc3048f3f0851238651f8e22905709945ff45bf84da38421e4c5c9039a3874255842f1056115c71185bf0792195c40f482b8b9207340f08e1d079e12ac21782d700fa10543d8908b0fea1f3440f84571c46175c29285bf0b7619742bd8af1105602644708e0d1c2a14f41ce902684bb1fe43da8e1b167e3874255825c967f10bc2e582d71c4a12b40e6881f09aa1a1423f8e270a82180c2bd8d410a4616ea599c2d71c3e3a2425484d495df130403e82d500e600843a74ac38a4615ec2dd435b820e0202126c4b900e20b2c04c824d039a383c54d8b3e849b10e416b84b900e20b2c04c86610f361db47dd87090f6a09341ad85f51c262a1c6908e11069601140418ac31c1614ac77b8a3286b7026416584b9049a01c416b90ed205e1db43da843900fa2bbc80784171c16148c5618e131d5a05d2126c07105ae43b4817876d0f6a10e403e85f315de1cec80784170036382c291817102ea0d2c7cc824d1c221c1c709835b1fcd2bc616b807102ce30b47078e1b039a10c48474a9b877a0b5c1e38e0f039a416c43244a185962bc21d7c4a10825037603e82c1058e01cc70b407d80fa353c1d7842f1e6d01f61d7842f1c420b5c06e8e1d00fa384c07b8443087e388c70d8b6318b2180c29185331c4a389c7058b33059a2eec81543af9c423fcc1d74827977a386a1d7ce21038e076470781df03ba382c66a8e250b920ebc711852702ca1cfc3e987e7103e1b9c2ad43af875e209c54d50258dde207a54dc1d91c1e388416b80dd1c3a01f470980f7204a389c3018b631c3640dc1648e15199a38945de8e890b922a6a81dc7d309a940de07b80dd1c3a4094713860316c6386c71082d700fa384c03781c7206342645038bbca04b388416b80dd1c3a01f4709806f038e03dc1669099140e2ef40408e1b007e00141ea8447084a283c203852320e22e042998e0a85af042c08782d682d32d8c70d40dd81ba05a2810c081001210527d1c431159903765bf80dc875f0ebc6a740dd9c42076470784ab021e205c6a780dd1c460ebe071902481bb0ebc71081c7021e172c06e873f11221f4c3aa87291e612cce25b8b331c393cde071808e966712ec2598e271c3e0f7443d4827812e40aa10dc21b05290e5e14a8b6d07262cca086c10d02120b5e70781671a9d03760e381df03ba382c66a80dd1c4901f60ef807d1e6e0d2c4138e271c16038c07a83971c3a3e8c2f98255004a00ec16b808a872f03d41cb8b2b8c120952413d02101c600947d2807d875e) (ReplayFast.packedGroup 6 0x353a015c02b1c4a01bc70584a703a6388416b812101a212f470f809b113500ae7108e2505ae00e401584270be61094279852300de382c068812118be31740e984ad21aa025c52f8e0d1c2604dc06e402b82d23eec387825d1a9e08e4709802b1c2e38840868bbd18d2386a015c03700560b440b5423984ba353c0b48fbb0e1e1cf4817842f01a2080411c8e17019a00aa12ec1690e7e1f4c2178167089211347078e211c36388c2e58b3304ba385c0158aef0e0108e622388271c4107de0fb80828403099441581f7800e09120b4c06f1c1605a40bfc1d31c4905a60378e0b024229ba015c2d300de382c0688121007200ac018807d18be317407d807301fa04746a78e0f039629bc44d8fbb012e000c3878e0d010204dc09c816882d74074713861504a9034e25e8e250afa387a037c0d300de0b8471340d58402383a037c0d300de0b4c70b406f81a601bc16e8e1280df034c072802300de09947b88d4f04ea3872037c10d1346034c07c81311c1a025c01c8e25097601bc6a780d51c3a05ac2f9844f084d05ae06a8e1d021a039417b866f1c21035608685f505ee3d92037c9a300de04c4706809701a2426484590ed205e01f406a8e1d0bea00bc272801b06961064291817481ab268c0988e0d012e034406980f9026a04cc01c8c5f18ba03540b4c42f10c5035666f817d0be6011c0b440d38262383440a8031005601f406980fb0472383c67780d51c4e1c8470b8685095e07dc07e816b1c2604c4706809702fe3d2211cc0d51c4e40740988e0d039205fc11c8e1f01aa389c0fb8031005601f406980fb01fa05ac709806f012e03440908039006e1984876907f0fee0ca473186711c2a189c1cb417f82fe387406981311c1a025c06880390be6109c5b1844f1c4a386c71085b51a9d0ca60988e0d0392025c0688031005601f406980fb01fa05ac709806f0eda1f4c0bf8e1d01aa389c01c83290be6195c213842f1c4a207c710432982d6384c03781311c1a025c0688031005601f406980fb01fa198483f817f1c3a08e470f81f7026a04cc090803918be31742728e63069638541dd8393031e15ec5b686390d5214e430380f282ff08e470f80d51c4e07dc018802b00fa034c07d80fd02d6384c03781311c1a025c09a80d1024200e42fa84b90652383c0e4866121da1394630865920fe1fdc712817f0696006c31384190ce216cc7e2818e865303f40b38cef1f06122c6a7423981aa389c25a8031005601f406980fb01fa05ac709806f0262383404b80d1024208e40b683bb1c4a0e4c0e8906110ad08e61948e1d01aa389c25a81f7006200ac03e80d301f603f40b58e13026238340688121007203cc2f9823886530354713816b1c2617d40fb8031005601f406980fb01fa05ac70981311c1a034409084b104733894037809703a21394330834b20fe0eec1c9885683ef00c401580d302d6384c0988e0d012e04d409980d10072317c62e81f71c3a218c223844f1c3638846a782651c2e20cc70781c90b6a38920fbc031005601f406980fb02d6384c06a8e271ee2385c0398d4f04ce38641ab83c303ed035606981350266317c62e85570cfd034e0b58e1300de04c4706809702660344253813b01aa08e40698e1d0652389c25f8e211c4a387c0e8857d040a347433087c90fea171c26d83a18dc216f2194ce151ee2385c3af8d4f04ce38641d08b4c81a708e40b58e130276035470a8209094e039c03781311c1a025c0688121097a13047128e1f1c4e07442be86290eda034c1488393103a3dfc6a7826704ca38645a68e16847305ac709813b01aa38540988e0d026a0ca470e84bd098238942c88e1f1c4e07442be862904722a62194c16b1c2604ec06a8e15094e01bc0988e0d012e0344090807d0652389c25f8e251c3e074433090ed20fe40bc42b88390726323a194c4a7026238340688e250bea074473140d58262383440a84a701ce05ac709806f0262383404b80d10046198487690990eda41fc817908b052203547138467097a38747128e210bea0ca400d83cf005e386c7b88e17185a0c2c54d8d4e8653129c07384150e760ca2233c1311c1a025c06884a702d6384c037866120fe048401b8e1f04720a541c988571c490ca66a7842f011508e670f84a7012e0344037876d0522189c11c857d1c4908e625380390046119c23283d307a211fc70e8e1b088e101a06ac4a7024200dc26084bf1c3a389470f857d10ae0f4c06a417f96da11dc2cb858a82d70d8c31a413b85ae388206ec60f0c2e1aa206ac46707263faa068c0d101aa389a068c0d1058200dc12982cb1c2a0b1c70b80dd1c3a034406d80d701960b04090803706960d8c70582550be604ec6a7817f1c4104ee6228a6f1c363eec407870f1c42384421c8de881bb05ac0688c5f18ba037470f82390276389a11cc039006e1dec30a8633064a08e209dc2c101a200dc1298e2101ba387c25e816b0596385431c80d101b6035c06581210072008c62f8c5d06960c941b18365118a1aa4705842509ee29bc21785410e7e212423f832881bb05ac06882c1006e116c331832506c6037409d8e27059638543c886471892095209dc0390c2a2c5c279860d027508e64628b1681bb0e4c331834b01a2035c09083631c1608e46a78a6f0e6e27f406e84c11c4e389416588571c2a19ee1ce8e0c81bb)) (q (ReplayFast.packedGroup 6 0x3bea00ac0731c2e369c0348e0b1c4212ac0b38e0f03960b5c0fb8e2308ae00541d7821588622c9470d41f78956072c21b85290456005477d417780e6385c6d38e2105ae059c70780691c16072c03684af0d0a085470e81771c463cc42948b0682ef387471081f71c263dc40bb422b886e105210ac64d00e6385c6d381671c1e01a470581cb089e08ac10a8e1306a2026404d80971c2a387c7068767081a148c2f98a5f0696318a1a8ce251c420b5c25780691c1601b40398e171b4e059c70781cb0eda1fe422786850b9222e423f83511c3e1d9c561854086a338845928cfe842b113c7108c5f18ba18247ed8cc106a208541f0842b06f6095a115ce21095e01cc70b8da705ae059c70780691c16072c0368e19077e38942e4822b0eb21d44846879b10fe026400882631c2a1cd4709834b1a9901ce0b38e0f1fb2046c0398e2706a6023a039ce2102ce383c03e8aef00e6387448a8e1e86a730b470d8e2102ce383c22783c91c4901a60348e20845704347ea406982ce383c115835300d238921a9c1671c1e387c48a83531c3901a60348e17185a386c0b38e0f1fb212e41c8807d00e6389c272844f0a661d3c1ee8e230bae3f6c21e8a771fc2384a272c0691c2e30b470d811b02ce383c1e4808e80e712fc16a80728723004c5d4435380d2385c08d8fde80d312e46d381671c1e004c03e8c5f18ba0e4470e80691c320efc70782d7002601f40b885331c4a175c2568851109a4162034c44f011e01a40b78fff01ce14dc1a9802710c50e461c88fd71c3512e60b38e0f091717247124391895601c46d382d7002601f421883cf0722115c56f81711c22148c209848b2116386484c826910f10e4621881671c1e245470f84ab00e2369c16b8e230b96122c70c83bf072207ac70987550ea2098c7a9879b1a22389c04c85f31461122e0098ce48723369c0b38e0f1c460f3c21884ab00e20b5c1df8391082a382c7188e1104d21f1c713860519ee34ac80c8d631c2910560e58529075d0e460b38e0f077e0dac171839104d2384402bc0571ffd0e461e58a6a840b12ac2188a1483ef115c0b38e0f122a387c255871d011e40147ff81f71c2e03940738e1b004a009c3d9908b058e1a1421882550fee1f343dc85f31aed05de70e8685058e059c70784ab05ae05dc7098f630bea384480687690efe1e7c3c0866b10fe0be47c08627077a0efc14b8e1510ee38641cc86cb068e0e420bbc45702ee1e0484581f78956023c8028fff01ca386c0128431079e09542f9841482ef059c707887f077a0efc70c835514e104e670e80e71c2604e4708848b1c4e3d3c6a787c7011d04e6162807105ae129c073801300fa3d8c71384bf1c3e389404d83d3040a04e4876879b213240bc384908b082605dc292834b1c4607dc6038d4e8273004c03e81cd03a6383c70581670272353c60e87b30f6a40bc389827503ed122e16282e3097e387c712820501360b5c25380f900fa3a846a78045195e05f40e68e0e88cf389c25f8e1f1c4a08141e9809b00e20b5c253801300fa084c70a82c308ce4264845841302ee14ac80b4467987a074c80b4397872e130420cc21516550e5e194807d1f690ca66908a871c2234ac70a8ff9202d0bde02280fd06b6020c707826b023a385a16fc265021a280a13ac34b02dd09761ea810d09b61a142a88e2684b71c4c2068d410a462ecc712423982e205bc29785351311085e70a8d131c19066e291852b042d05ae009807d02dd05a61ea855082770b7c3028fb48273004c03e8aba81bb0b4406e8e1d04aa17cc3028e27203a04ec62240dd85a22caa037c1cd1a39004e0098e1d033601bc71240d18b821352037c03702d2384c16e8d4302d2384c16e806f1c16074c0098e1d0a5603747068139026e0344090803718be3174519873f0f6a04ec86a80990136005470a8e1f08320e742f988a504b618e41b286a882d305a40098e1d02d6389c2fa806f1c16074c29580d1024204ec52f90d482d305a470b82d300de382c03e834b069a097470c416b82d2385c16a816b01ba383401c80370132026c70a82391c3d05ae09d816a82d301bc70581d30026387429580d1024204340b48e27170200dc04c809b1c2a387c13a82958c6e37ea0b4c10d00de382c0e980131c3a14ac06885f51ee205a213ac0dd0cf508e625f8637052a06545b6416b80de382c06881d3002638742958121170105a66308d0d083103760378e0b012e004c70e80d1027638842558ad11c4900ae0c38e1e802701bc705817f00de382c015816b1c260d3470c81691a9e402c06e85f30696034403e82390026385c12ec3c30771004e0378e0b02d2353c80580dd0be603440908039021a099400984c10eca3eec0b28523084a10bc56b8cde80270344086900b01ba17cc0b48d4f04ca398c70a802b0696389c12e8f490026025c1de8f7284bb389c3428e20802704347a482fd0026424c3c0423985a60b6470b8e15021a0994731416b8c1203720b4c44f00463ffa06ece211c4a0b5c01c80dd084e01bc70581d3095a05a42278d4e82d300e406e8427085e03cc291806f1c160344090816517023eec0018bfc81bb01bc70580d10242129c25e8e251c3e38840e9809b05ae2e0471082d700de382c03684a71c4a074c06884bd1c3e026c3cd87090072148c29384291c4611142268e1b177a) (q (ReplayFast.packedGroup 6 0x387421c8084805f0e440178e1d0a66388c00a8d4f011a110c710408d872200bc70e8e250a66388c00a8d4f1c2e00ac7098265002e03f416f87cd1c4212b42e184d509b6097467f86851c36387c71381390c06096a017c3910a4600bc3849067011a385c0158e13058a00546a7826520d6004c03e8e210956104c00d82750489023600a8f971a9d00be009807d02de385c0158e130722148c1a58e25058a00546a78265002e12dc01781cd1c1e33bc7c18083040200245f38768805f005c07e80151a9e01ac7108439146e000c041402b80fa004c1b1816e802f004c03e80171c4a074c7058171002e023470e802b1c4a074c705842301a500ae0468e1d002a353c015802f1c26099400b81771c1601f403c8cdb1c2a04ec086870920d620e40b0893282ef04ec1c8410d827638840468e1d002a353c015802f1c2609940868139010a386c217816787aa109209dce21011a387403c80151a9e00ac0178e1304ca043403e8cdb1c2a04ec2f98c3120d61c240b3853311c1059e05080168277005c05080d38a463884805808d1c3a00bc709802b021a00546a785331c46389422185c3175a0b7c70f87cd09aa097467f401782763854805808d1c3a01e4015802f1c260b1400a8d4f021a01ac03e80172132026c70f84bd19b5005e09d8e15011a387403c807d19b61dfc00a8d4f00d600ac086900b005e384c162808d1c3a12f470f809b202a27f41328e251a3a1df471084c11c4e1a1417e83bd01f204ec70a807d077231dc1a58393073a0914706801701a6063a09dce212016023470e802b005e384c16280151a9e0994086806b00fa026473190990be6281c09c8e1b07aa04ec2068ffb084e387c71380f90c5235d41de8282827700546a7802b005e384c21782de8273011c21f8f8481ab180c68540a182fe382a046ce21081e00ac0178e13058a00546a78265021a01f47a78139087212ac71380d51c2a028416d80fb00ea382c0bf882d011903560178e13002a353c01582651e9e389c207813905c203540bf8e0b16b6027c43440d5805e384c04c84ab002a353c21c802b058a0994086808d80d62b72017c2dd005d01ce18c83850685019e032833b199100be710802b002a353c0178e1d00ce17cc3028e27058e1a14039808d04d609bc708834f1c31023608680151a9e020c01f8009008a1cec70887b30416423411a829705f101ce34284ab002a353c21c810d0e121c4c83387d30ee9019e0178e1d00560b8c00a8d4f00fa3494708804504d6020c388908d053209542338fb4805f182420c860900fa13047da402b9c2e00ac710802f1c260b443048396805f00546a7802f04ce38645988e16805f385c015807900ce01f40398e11005e385461887612152023406a81671c3d03560398e11005e385470b806718621d84854808d005601e403e845b05a603ec44485fd0c06190c71386291119023610482c90132388470b802b002a353c03580f9094e12f42608e251c3e389c2508a9b221100be0178e1680e7388470b802b00f2019c00a8d4f00fa01cc384906b2026403470a8e270982339a039c0151a9e0b5c698402b80563874033807d1c4205dc70f808d1c2a02845b48e1300e600546a781870f6a1c4c21c82d7078638641338084811b38740338e21011a04ec06a8e12827702341388e1d00ce00546a78e2102ee387c0c387ad19d200ac03e80770bde0b446f7813b16d2190c1d18e27013e0b2c31488191c1a054c0c288a6811b05dc70f8e1d1c42023487c8e12811b019c00a8d4f030e1eb48548209011a389c25082d3221105de7108b1d005601f40518b691c26387403381771c4e03542348e1481ab12ac00a8d4f08720b5c16480d5199505de00a8d4f059a07dc06ac267033500be1678f548057387407c802f0616299403380151a9e0ef406a8e13078e383c71081771c4e00ac71287b10eae21920bbc0151a9e0b340fb82611c220a940bb8e1483ef00546a782d71e9900ae00a8d4f097e00ac71040d594ca1b6478086051c4e129c00a8d4f1c420b5c712824d1c2a35341b183c71c162f8c707402f81f200bc18380f9002a353c06a830b05623844136819b8786386206acc5f18ba1b6a017c0671c3a00546a78e2105ae10e401784bf1c3e061c3da8713010900be2538e1d002a353c0338e2105ae10e4414881b18be3174713802f1c2638941268d9b1c29020e21c8f8480e70b3c185406780ce023471380731c2617d470e85f30c3e10bc0398e1300ce023471382cd0896111c7108e1b010601f403c8ce71c2a388c06a816781460b4c07d40d59c4201f438285c10b960352041c4bd1c4a387c04d816680cf2d7c0398e130be638840fb80831c3a019c70a8099059238940b3c4471c36112c71180151a9e107c2da4067888e01e400a801300fa0a946738067083610745dd8fb2810707dc21780731c26388416b85f3002a353c009807d0bea12ac7138e2502ce385466682a51c3e3844130804501061c24833819b1839059e71280151a9e01ac0b341f78be6187a0b3c09905922a6a039ce210be634ac70a81671c4e01cc70e80151a9e05de1268e2482cf2d2c78086470cf101ce16883971c4101a67f48254802b05dc71380151c3a113c43d80271ffd00560348e0b16fe059c70780691c16388416b80731c2e369c0fb8e2308ae12ac0e58015042a) (ReplayFast.packedGroup 6 0x8e6012803702a908c653a821707da29e2115c0631559085e5398a7481b324644de813f12b903362ac87df0fc6419c3aa841301b203340f34215896e171429284131d6a1562109c44110fa434c1ad420b94ce2b145174201896633aa0fbc27918cd067e09788e28337191c51a418f86322dcc69c4185825606620bfc12b02ef07540cc416b822a04ee02d80be811b04ec4fc808d0b36158c5fa86ed180102362d089b30b360234474856f134905861a18ea5063e05ca046c52313e616542cd89e30996276445189e907de023209dc6c70b3623a208fc037004608d2086c3e508f503863bc8f7881bb100437c40db9a463262069cc990ed627d2067c1d51ce902ce04a82c3053642ca046c45d0912138203bc0770119028609f90390a0d024e32382890c8101f61178151068d019e324893e805f0d041a4812d00b606ec05f85a102a900ae1708d0e802f01545b24015895a0414241857d03161d2483f82910e36118400480aa8027043c5b0400788da19146244005800e0d2c0178e130056382c002801700260e347088af31909004e00a80cf0141001e00a80cf002e047c0178e13000a00ac705801701c2037c00a8d4f0026317c62e8329000e385457982cb1c22389c1c6820b0c260d740494007805e384c003802b1c1600546a780cf002e03f4009807d0426019c7068929007e0114708834f054a08c2033c39d1a2632b41da8599016500be00a8d4f019e383c00280d700260b141648e171c4238540178e0d073a344c68381a11c22122c5e8402f8056382c0178e19069a00141648e15002e0b1470b8007002a353c07e8929008e011470d880f1c2100be0158e0b002a353c067801701fa00bc7088d310e161d740228005058a385c1e182c91c2a001c009807d060a0a5c41f832d07160d2c4948e0d073a344c80883b4805f00141628e1707860b240338e14800f001400a8d4f000e384c16282c904c2099c70b8e151c2238641e18066800f001406d80151a9e00bc1aa80070b7e3862067c00501b6005c00a8d4f023a385c1628e13019e00bc13580071c21033e0028017023a385c1618e15058e389c1628e1301ae00ac70580cf1c3a034c3848b7f0e85034e00b8cef002a353c08e8e17019e387421c80fd0109033e00282c31c2a0b1c71382c51c26035c00b80fd01ce037c00a8d4f0026317c62e86150f060d741b28cbd0a4636643a187088143047c00b4005a0160012003c01701ca082c12a86c301c2037c00a8d4f0026317c62e835506ba3864664826f1c36037470b4005802e038406f80151a9e004c62f8c5d000e384c002802f06aa0d741b28e1904de09b470b8e110416024e04680dd1c3500be0158e0b002e03f407280151a9e09648038e1104d6385c08e86091c42383c70e8bb5102d001605080071c2600bc0158e0b002e03f400a8d4f00d641540028045113638441a580d2805f004c03e8c5f18ba026404d80971c2a387c7068213073a32b445283b50c8e161436d4007805e00ac705801701fa024c70b80cf077a001c384870f0e2204343ab908d1c1e0bf40e5819e800f00bc00b80fd002a353c03f80a10006001a086d06b154600ac7058017002a353c00983c503ea38646218aab042d033e017802b1c16033c0bf8006814300ac05040078126385c017802b1c16005c07e80e7002a353c035879b213241544c887090efe001c2918085048e10bc20885f308563872067c02b1c16005c07e80151a9e026404b80cf1c2a38341778ff4812700bc0158e0b002e03f400a8d4f023a383c0e580931fea38641a583c3021a026404b8f74821b00ac7058017023a383c0e58e2101fa039c00a8d4f00d61e6c82a8709000a011c0428a3f1702386c21c8e230a46316470e402f8056382c00b80fd01ce00546a7806b04ca09841338e171c22386408e83c31c42383c0e5802f0f364264384908b177a043470d8009000a226c5c082430a461cec70e83d514c500be0158e0b002e047470781cb0132025c7bb802e821b005c07e80e701c2037c00a8d4f0026317c62e8bbd0102386c221843900ca388c70e8a0f0d962d8c62c83d5071e273c45e40d38416005c0728252811b082c664402f802e38840158e0b01fa00546a7809900223854537880f1f76386c3878bbc805700ac709816b002a353c017826706ae3862033c2a5060900be0158e1302d60d2c033906b1072385404683bd01a60e4400b802f023a383c1ab839d1c322c440de83771ce624da069c9f5002d02360158e1300ce41ac0b5834b107238541c886c5002e00bc08e8e0f1c42039400a8d4f18be31744958301011a2cbc6de82030a5e091471180d7050102361d1816a80cf005c017839118be31740338e1306521b040468e230a5e3fa43d7806706c6384a046c391002e00546a7802f00ce384c19486c10e12388407e80e101be004c62f8c5d08860bdc5de8e111c360e3410583611991019e3ef87c90e12005c017811d1c1e38841c8852301fa00546a7808d04c2099c7088e1900ce388c22185cb06b62ef42ac803f1c3613ec4078e15141e0b2470e84ab047e219a033c017005e04747078e21072203f407380e101be00546a7801300fa317c62e85330a5e14d436582391c3a3ec471284390956019c2e484d51c3611fc599861d07ca178423b408d802e38841c880fd002a353c51f8e230a66)))) (q (q (ReplayFast.packedGroup 6 0x78c4cd42738c3a09ca378c95103891a4e1ce90508cf718740a689f08ce3290c0b8423184623562337c4351e51198e65381c48cb30f3c1fa46458c8a195e2ce8d368c6718cc1a346539d863c347228f111e1e1d8c78a46419b8a097c6d8463d8c8e18f20d7c641068d029e40180a70e9a06ba320c6a7188118e62ca8c908c6b12ac20946338d4e147a30ec85b0dc22182064c0c90101185e0a78e330d4e0d0a30ac2631b49184e30f860f8d761b32306cc3b074632d21cfc6a9073e36f216cc2d904350d4e35688050a1e0d4a2fbc4830d0d17d65238a5284772d1c800859d0475171e3148f44813f027c45645998b3213622dfd02d02c901be2e4806e8b6b21ac436865110e116b67718e5b034a3b2a1dbc0e919260eda2d0c4a9090613542ccd103015916062b585218b3614821c9c0970725158e36886a909eb13dc27a803c8ac312bc34284da88d7126462b43c9812612fc3f643b1876207240e78e96876341b474841cb9cce36040e58d6a850f191c2f482870c790e3e25f8bec84fb106c6298c088493025c49a41ef8a4e0d3a037c4a9021e01bc506419783ba0e6c0cb41bd97d230820b0c5ab0b522e920a3c38f14ae08941138ac0821309745e440ef8dc2285a03cc91d027e258203ac4af117d007e1a1831f003e3f9c530401f9cf6007c0a38f471fce0d2403c829705563ce43298de702120b0c8038f1f049209944ba401f869239ec72c804900ea3a94091801f16220cb4077829706860c7c6398ec9034e051c7a38103153d051e03a8b11079103be03a8b1101de0f247a340ef962203bc106879081df396473d8075003e2c441968f3901de069c7648c73026e0d0a077c29b020639ec0248ea502462a7a03cc01f00ba051c05e40759cf63a94770801f16220cb47f38349068601d472c809d00ba051c85580bf1e8e03bc76481a30ca6379c2b0890080eb072c0918049035204040a08ad50e621d54378406780ce06f200fc01f06860c7c1a48b1102c201d403c4161837a07142cc8b0a80f32c447f383b2803f01e400f407582c201d41e5416180ba0abc6054147962203940718117022a3f9c51340ef832e11bc077859708d627520a2cfbd069d007e6f381451fce1ddc00f41459cf6379c02183491fce0684588832d1d4a048c03a814104fa1c3c8038f1f04920ec47a3407586860c7c7f381ef02de01d47524079898e0d2203ac34900ea131c6f340759cf6048c1a48fe703420cb4021814104fa1c3c1e38580803f3f9c5888b5d00ea39ec7648125012e010c0358343063e0d2410781a1065a0504396801f01fa03fc0848e591e8e017415787231a0e00f478f8f39079a34d200fce7b065a010c0d08ec9024a050413e870f1fce2d740af83430692020400f80791eda05147ad84351ec214cc0b04145841e019411a40798882158c0328f5a80cf40441d7401f869210bc117801f1ffe379a00fc01f06860d241178fe716222d744ea83cd063e10bc196822d028a13ec73d804300f23d8421a8f5b1612100c7b4847f00ce30ec76481470b4239ea03cc5631eda010c00f89d5079a0c7c196853300f232dc1ee87c11eb63b247b48ee107da16860928f6f034608040a0827d0f79158e21d84411ec201e47ad4145828a39ea0a3c16f03ae3b820a2c42f1ffe379c0218563028e05140d08123024a3a9461d8ec88ac70a5c2178fff1bce010c398827d0e321c3c2b18ee10b42396407f80a90342069c6398ec88b4310bc7ff8de7055e16067a38561106d158e13e870f0e621c6414b842f1ffe379c0218107104601fc72c82af1e8e158613290071e3d155e04c82c32131155601c8b6e8aa312fc7fb454f97a617622a6c23f0c3114e64e7803d0bd2214a29ac0211bb114be17083b684ab089c12a451b95fe286c09f8b5089e7019450744e581fe2a52270c9b7027e256225cc483097113162738c9e897312a413d44a38bfa2d8a250c9c3123e04fc4b142c58d4a0b12245c98d127a0dd44b042cd8f1e0b3219bcd3f066d086e34d86930d421a9c10d4489849a163a237c13703390d460e4835088db07246284213808e084a235c46f1d9d11a636984c488cf026473244238962415a20fc48110bd0c2e2cd830a883b1b3c0cd441b89563e8a20cc649190505ee834817a882b1b3c6ab43e581fe36521f0c0411c050f261698c6a8787149461743c18b2a31d20b5c1b702d505fe0d8817e877f02546be43af83b6409a1cbc03517210e4e25b8ad0864b0c9454743918d7622ba1c7c32d16a50e2e3578aca85df0bbc2354323864630521bdcb9f175616b45d3437798aa2c021b2c76709450d8608a8c5686bb04541e0435380c23f8a1a8c1011da50d3e0e78dd68677017c1eb8493080d0b6e16d863718e10b768278f6084b30b7412c4331889621ea195c5a30ac10ca63658ee0861715b428d42fd8c923eba17cc5db0bed0bde36884e917ca28ea177c2ef0a9e1552177c9950a96265a16fc54d18da26e216bc5a10a310b460319082859f0cac60242cd86260cda162c36905ba01a214cc38516cd0a461c483410d361b32141c5b30b010a063228bd684f312ac26b4275809a0fd43d480aa84bb2e5c5cd83ef1785096e0e581e684ab0c4c198407980f222ca126c589033908c66f984831be1085e10b82311505091e4b3837113090916020804b009a36a211fcc050849) (ReplayFast.packedGroup 6 0xb4c1e390ab06d61abc80385ff06c60d2c66888531a520eac018812102562014152830101f60efc1c387390cce11f4801845f094e0b2c080889a85931234417866f119a0b241c087970ec920be6e08d7b1b1a37e443c8e048f5b40a481e47639cde23140e588b3110e1eb41188431009a20bc46f8dfe8ca7221c4608263010f021c6ef86291b911866357832d1d321d9c3b1861904de099c3298cfa8ec722cc44387ad042e22f4131808719f6361c3b18ddc8503100c14084991a89238e8038c0b1a92009c438802b0721238645788cd84ce19be337843f08723c9a337c66f1e59232e0218041000923166ac8d5f0862356a460ca7b0dc229f245fcf071e2e3c3a45ecd5304c63552443cdc71b7d210608381ea81970e043c9879720d61c3c420807f09ca032c71a8e29110e38da459cdcd1bee18a46f848b1915a0eb2457c3810f2e1c3c03f84e50216397c21a8e5c915b10fc440c4351d611a461c087970e1e2104272869090f704040f546198c321c3c3cb838090ef018c032834890cb011c72147bd8abe0f2a3d6ce071c0218a46e746919c7a10e471d46659ada364c5558d808c33313c2728ab90009058e17781630c490b7616e887720c6379a06ec51507f603721d3cf9b00ae0d220b1c3a702c508fe1c486bb072e292c33281ff07960bdc11f8ca4874f15b4309416387121abc7ce83890c3e1aec4408681072e0bdc11f8162872f1abc1d3423f8d5e326466880db06320eac1cb87ad06d208b4286814b0efe3ecc21285ff1d31058e1c4815d0d021aec357855f10e20f2c4b68785194a03a42f186190ece08fc16c88a302c518ce3768b3a874f324c18d8b110bc6219217bc3890cf2197c3b583a705ee18ca33ccc9906320eac3de465f8abe21822f1c6a50bc617942b2c79f06850bbe2b2854505de32ac148838902e61b3434d86bb0d220d0c33c806102aa00e42148f9b0cbe23347558d8b1ecd197e32f887b1bd9197e32888cb0cbe15245fd487f99a2214c36188048acb22b42b2887e915b21fc452c889114a13745ed88a78dc227a2452c6e113a12236370897291131b844e2487f90fe2682440cf9b15be0d2243fc9c1139a13745ed89e690f7110421d8f5f037e3d9a30cc6af0c323a641c686a7068121e6164839290ef41342188de090e303e4863486d9d92069472c486b95122a9c5f08a9090d30d041a180611f41219e1f88cb31161219628686a8909b21341a446138712184a3b0c76113dd21861e5906f19491d8637089f28eb317fc5694581998e1d843ac43f99bca37b43148dca835f16041fc822d035d037606e83428a97243c2a5891090bf1d0c1a0464f811e3f0c7cd864e90b723044c3407980f2270206ec6a701b9209e2c98826805b16940164561822215820f4c10f03d120ae625882a8c8b1b3c322469383ba1a4a16cc39905b1215e03590548167040c059418f8d5e063a429c3191e851ab6093893080eb0b1c03a42f78d5a0bda009c1cd002500560e8801490a340d46ce41e9839a07a2426c06315c905ce67e8b8502e521264bb854b12f1153634c854c87ff1b0435283ff0e8520fe352869b0d4e0f9c50486189073018c205481187e20fbc4d343b787f22042075c0eb076d0ffe210861881bb0c743cf80dd0e850fe61ff83f90f3e1c8c76e44eb89d61e7a263c4c715c520de0fc859f16ee04ac0e048338cca2dea2d6c96f06e624f2186c2af06190f161e285d6890b3c3c6db8f0d090a34ca22ec8a30b5a3dac486891308ba246a0dec8f1037920b657c8e2f1db63ae20cac19519c118ce3b5831b0c6505760cb81dd02ba0d0a415c14f0c2e0d0c1ff83f90e8520a61a08349029a1d0a33dc67b0e860d0a413c1f30ba9208e030803c903b0d041a1811f1e811da618e87689037055c73547ed8fda0ae219bc13f16ad0c4e189833690330af415c81170275205e402815489eb13d42c448159282203e370893c8a5f077429747ed94420aea3e3c5930db5165601d858f804e08d20dec1bd180513a664c80db046912262748595091204ac2c747bd9a521ee63d6836882f742140bd451f80aa147a3d9c6ad0e461d621cbc027072d1eb618c835702e204a41a1479f82a21e7a3d4c3d5184d1e0615c8781057514e636785388f3f052c01e4791864a2bb219bc4dd027e0cdc281455f83b240240ff44c58abe13122d5c37b0b5616cc5d047838b3a0a0233ac6730cea03ea386c70d18911e0602e82368e97301443146338c3a3f422c1c74b0b0518ae3fe88090c5513b628f863309da13ac117822d00791dfe30285fb1d091df60eb81748de31bc43bdc77b09061204729477b9eb2121c72b423184623dec24084871ab91bc672c8f69090a3d6a0e1c6f103850ed61da81c08ef3053c588477583be150a2a6c6a30d4e15323b4c239068d18760cc8185023e32321a9c61d06a5027e30e809e8ac718742b144f58c3a13d229cc61d0a71067e30e819e8ec31874440418f8c3a063a3afc61d19911d7630e8c808057187401547598c3a2b1a3a7c61d171d1d3630e8b088e9318745a143a58c3a0e923a1c61d13a91cf630e89ce864f187419343978c3a0e5a39ac61d18b503ee30e80fa807b187401e47238c3a3e1a388c13f12a50a063248d36805b0bf4140802c8e1b1d9c30c4705895a1352380c64914691bee6558cb100e509ce13986a883c7)) (q (ReplayFast.packedGroup 6 0x7cc11a8814847f1b844a0423584be12146e08d531b6a35c46c28dbf0762364c122810500da1d4c25c41f3878e0ef40f9893b046a180c1c882fb0cf108d616a837a83e70f1c14b81f3084a00d43a781c7002b121400a41f3919a0dea017c341063a1dac5be802f05b20ae2017c3410692054435083011d8200bc3808624811b023430f418f8dc229ea046c109011a063c117822d014608c41eb8723009e327a0c7c08d021208b411780a304620f5c0c78109045a08bc051823107ae1c8c11a857903e6072c36a81d90db2092a11acbdd05ae11e47e083ca84631d0c2b2418f85fe08b411780a30e461d9c0c78cd10c720d0c37c87af107e11ea0c7c2b10d5e3e7422d85790a2628d472a87710dba1cac21882ad0e5d0236084808d009e07ea046c1fb011a08d4118864902121b541178d65045a14d4391818f200e101c1ea85e30af208fc47a4253899613444d74231845a0424357823102960f2c35090e3068602741b083fb0f3d08d60468109046a1b5436c83cb03b2092c12988c70c49094e0278108849708bc11686af03fe037c2f184ed0e460cf428c86a90d7615e211ac08d045a042435782350b36052c1e58faf21c6195457a849d0fd908d60468231845a07cc0fdc60f0c4907ce084857903961aec3298fc103b21cd415d90e3072e2bd20a5c59b0db5023615881090c4a1aec366808d0a2a14442e38342811b42ac08482b10c4a1aec366856d1caa0bfc15285f3045a052c1299085146a0e5c289808d078e07ca0b1c1630ec107ce1a1846f02e6127c22e88a303e607ec1188267101d08c624f82311b1e367c6b481a3121907ee4168dc51e56208472541f39e663a34702824b1d6d052e35d86cd1caa0bfc66885ab17aa052c289850d0bde2cac302819d146a0f9c18b90e308fa0e1c39c879f034a16d20bec3810f2e1c3c1be88af09ca08d20aec6e11795043665d817d01fe3962084c7630c4a057464c81090d9e1abc1c4829106821dac1a486c90aea1a9c3528ae50042009c30f82c903f607cc33a810c859305740848389109a187c1a48ae500b600fc01382910aea19141a086a50d4e1b243b586c70ed2326436783bd0d5e0cb40e58e0905a6043430186730776209c23a858d05ba0e0c470837b0462097c49742819e3610e478f40158c820a0412f8dad1ade360c6c88d51002a36ba140cda11b26354c6c288931b81005609381a5002905760ae81090d9e1abc312861f0712178435d8b1100c2205a120cdf50dd637f211ac047069a38b20aec6250d5e0e247ce815d0712042430f85750b9e07ec20e828082bb057431281cb87120f2a0aec6250d5e0e247ce83890c3204242ba815d046a21820aec6450b8215141c4815d0d8e341c855821f0d9e0ef4357832d0c8e1b6c30f84030b2617cc2f08e9f05de18143018ca5038e195c73783bf07060b741fc88c5106204040e581eb05920e041bf8751069a09040098d7e8c53018c20445c78d4228d21bec26714260df43cb870f09ca393421f8e4e87f30e0c1fc834d1161072e0e587930f2a2a8c3aa887b0cc90fe61c182670c52284c07f81071c710a767778e47053a3c22043c08704c609941fc4087810e3cd42e38f4a810f099c043476595c21d9413182671bb51d966e1826f1e251d8e1d3866f871218921c1c66f1a350bbe1c182ee846b334406d82390469042608487608d2300e40138154864319444f4410986420422329c0e501ea07fa17dc653069a3a5474782fb1c5519e67688ebf05f638fa329c37d14261e5c720870f09c918a6466837d0f2e1c3c31483ad1d462202314c7970e1e1e543aa8793154642443df8ee71d463af230cc173063221a22fdc2a513c116ae1d583190d861ee2084c1090c49163e08e903303fd0bbe357887e82130bbc1b583a70212187a246c26f04da099c776448584da099c7688e3f1de63bc475f81a510410e466d68db30c52368a1bdcdab1b5e10c46d442d5919a1a44020804510c9042608482ef05aa0dac3b58b670ec50b56177836b06922b940138b6706821a9434d86a10d4e1dac357810d9d0e0432156c5ab06f605845d7410985de0dac357861f0d761b342ba82d5079607ec0f98281045e04242fd860505c20ab4588807307750ab65e9815521762012140c6bb0cf22074352831b067a238a084c3bd05de0dac30f86bb05aa123436685750796173c357810916220d0c0ae86a70d421a9416c878312060a0430c4109845e0dac35d848d0d9a15d41e585cf0a8a0cf45e9815506d200e408486d30d3a04364388390821308bc0aa8039081239241b5848d052e1abc69b88050f06240c15685fd021a0424460865304ce09bc2428e448213229443588cd04620424459448d8d5e401c2ff800d19a2201442942d585de187c24682d506d6163c52583068b1f0f1c30285fb0d7608bc2c7831b06321d8e43887848b1f1abc1a1886902aa0da43d68804891b1aec1b582d306c6163c246858c8caf195c37089a08caf2e745d88b9919722eaa2c7c307103a039c352831d0b1e0e42246c36b0d761b342ba8545043e0ac424683430d4234dc32b8593114a27044d789e71972275a246c2a5045e0ac414b86bb06c60f1c855836b0d5e0cf40aa8869007204ac204848d0ece17f48428804891b0dac35d86cd0aea151447a869d1a6e195c2c9847b0ec62334452886a86c7) (q (ReplayFast.packedGroup 6 0x1e2006c6c306321abc4298869025e2c1412886050c1217fc74c86d321fe003217dc70718f907de55781f714d10bde17b8e9303a63b2a17bc1cf03a23aa2177c03b11c90b5e3c1881c85ab26b44dd83ed13390086408802085931b0c3bf42c58c3a414215ecae7073d0aee0878bf285730a3c15986fe856f024c1e48474856b089c55f42a1858e0a82158c6e700f10ab63a684f4855304142d042a581f23fba0fbc1f715650a4e351869d05890a3e0fc859f106e0ed2140c4510ba109ce082859884e300545c6425783a60dda129c1930e4d0936367827284972bd440c4245881a3fec31f42318c5634ea02ec05d0619052e12b8cf91d0501f603e8341045a08c2041c01f0295011602280828483016c0aa40f581ea0a3c77a423987e614142f5422f9dea0ee210bc40d143a18ea0fdc6910c51071e0a881c683eb03e447941ed81ca039c33f41e3804e00ec0518a5b0ac61b3c23c41d99d9a0ae20e3c723076d05f636887c681d3078c4c240dd8d1a303206dc4c1097a190a065c6e313d902e63718b38811b1b844b740158ec61f0c00a4087905208b4117867a807f25ac376896e804326544c983f3133900563378021002a39cc31240218cde005401086950d421a041a18341007e18943d5823910d20da4569860506c6003201fc66f00421a841a1834100c21b4c00a87bd071a421431287ab10e215540aa40218cde005435786250d7a1eac0108cd101b60c6411c881710d21d641b440218c3e19bc00a86250d7a1eac01086af011a00fc1a18341045608e4117808702f900fe0108625002a19bc04684190c9234b42a287ab061e0c6c01f822f10ee02e41a482bd027a09c424f845b0196260c4e289d915ee1fa2065c0cb12fa25dc2bf897a81971b8c4dc899b072a1e743eb85070fd20fc4601403f802a1af435381fb0d4a02343d586af102e00fc01a8409010d00fe18d831f0d4e1af43a183ff084220cc1a4847115d600fa046c7ab103a0c6c32f4087813a028c24f402f810e22fc7c4826f110d008633780150d5e008464c8cd101b60c6436286250f56205c43483690bfe3ff2010c66f0c4a00bc010861f002a34b4357819b08420c6c2af831b03962184652822f01d21d0a010c0150cde34b429987ab0ed60d24572802710e2109c3048021007f157c0e54021878e0054337876b10e21eac1a48ae5004202343a781c7052e016c01f884d1a5a0ef419681dd0196230406e814b06523a946f3886d1b750376242814b0481032e2a280cb01ba007c1948e5910da07b206ec485003e0902065c6c7042e03746f980cb01c102362c78860805f189400a866f1a5a151435e87ab0d5e091410f90070496072c32981d903fe07d41dd8b11027a01845c5881702aa19f408f861f17de00bc4cf8995133a25244c9402f85ba0e0c017808d069a249a125d007002a1af43d5824b05fe0ac411784030c3e28d42d384ef0a8613bc3bb8b5d10d216443a18473107d092e00a86bd0f56047c40e86a70eea2dea122c6250cde00541a483410d4e1af43ba82930a8509066d7825f1b81023604682dc846b26ac37489b083eb0bcc5c2816e833f0734397419b8bfa3cfa0bec6c102aa067c40b81290bfa150a0a7c2431231042601c840881bb037426584d11509037655284cd1501005600a817d033604241c480dd0aea16940a741c3914e279a06ecc4b01ba185a084c0150c5a04220a7c1f90ba9042600a819b071205f42ba85a3029e185c4bf87790686359452286a1021234dc11a81f5056a0f040e142358b460e240a783430d4234dc30b88770cc6072a0cdc01502fa15dc2bc81f90b4617520bec6130c49052e4d08993099e266a00ac66f074e0052084c87701460f5c118401f84a6277c26689aa802b007c00a862502120d240a88341063a1a9434d86a70ed6326436786af052207ec28a8513083a28d430f81630462052c3b3860310a2190a0a5c6a50d4e0f9c31888f4803f08d400a86cf0212007c312861f0c1e052c288819a803f189411a801f0212005430f814b8d9e1aec30783970ada197a00fc109046a05cc00a86cf0c4e0ef435782970c8e08b4117814b0c4a187c36386b7146a178456d86bb0c1e0e5c72a90070a1208c4354851308de1c3430183e711b2007c4ee81cb022a1fb200fd0ab02fa007c16e82ad1eba3c8c6f58f3b1cb63b2c73e80470216069c4c5417d865a3ba40be88a3048108d600a81090c4a334436786af1fca1afc289850d1f62107427441fb8d5e3a1a027c2811b7100be1d688ad03f5005600a8109005e013c11a86af1f3908d62cd851519a20d0c0b186a101ba2cd2027c109005e013c64f86990d9a1892027c109009e00ba0fdcd671af107ce032840682fb0e0c466817c82c7324c6a4402f8c3e00bc0fd408d8706098c4668dd5159210c46e9402f821215e400a86bb05ed005630f8109011a00540278162802b04240468349068200bc32481630af200540e5816b05b20ada0b1c2910c4900560468341063a326408487af05fe0d240a88515002a028c3b3883f04610056084808d005e1b643b583410d4e3e4c1268349091214540a886491d820c7464c87af02e60a5c1e38163194a071c496801508b9058e0468341021200bc3b58c990d4e21c41e386d91f2609341a485790d8e145415481510c923b0418e87af02e60a5c1de832d02c6) (ReplayFast.packedGroup 6 0x1f243fc84d508fe121c2418f191e3a15042bd85bb0a46149c0cdcc591e41003e78f8f23095a03f407380e501be003c76a81190e4236e4785806b05a209240cd8ec485b305a4792419b826236e40208f0b00f63c7c07e83e50e161c4c85b87d303360e02168c07b1e3e03f43e484d5033715842438f25026f05a478c40b39b7201040358f0b1e3e12b403d80fd01ca120c15484d5112e0a5c14d87c9037a3c241248d05073a3b12007c0951e3e3c8c256807b01ca02cc29181370f42004c0358001001e36e408d8f0b03363c7424182a908c60a5c14f829b0c4e3bbc6388f08833701ac6dc844f0ecd04de03d8f1f01fa1c243e484d5090e120c78c8f1d0ece11246ca8db881673c8c0e680951e3e12b403d80fd026e1e6c63287c90af6135423f8483016504de0f0807b00d636e422788b7117614cc2eb407b9e3e039c6798cf5085e01ec7908443087a10dc6dc8f191e36046c089811907aa05a47858e471daa109479286850b96148c1638f23026e0734431819b0a6e01b474e41379e3e01ec790843d1e32110c6dc8059086e3c6c1ea813683373c7c256809501fa22e4632847f090615ec059c5411e3901ee1cd842f1e3e039c059816901aa180c78c853306fa103474e8f230236044c08c8f1d0ef601ec0368f0b1c8e3b541ca87150f42004c20f82c30c4e1a7c78440b3873610bc78f80fd01ce33cc67a8f251e460e7c78c8b6307aa316425185f30336181c29185330a5a3a7403681d305a202cc7858117023a391c76a85c905b239b4031813685b306a45a78bbe826f038c07280df026d02ce07180e501be02cc723805f026f0c9c39e83ba81673c7c7928685058e0b8c79181d300da12bc07e80e719e633d404a8fcf0fee19ac31382d91e123e240598d1f026e06f2168cf1f095e03f408d811302323c2c7238ed5058e025485182d0873f3c8c78f84af01fa10fc6dc811b022604647858e471daa1a1424383950b9214021cdc42f1e3e013c78d8431164a3c621cbc3d7080d0b4602c839509063c741eb82d0872b21d456f8eee87232864784438d85b63c221c4cc1d070f1494791438387ca36e21c0c0ad01560a6c0d08d131e110dfe0e68f2285a3101c168847f0ff639b21becdb91e3e013c21f8b631e310dee255810b09aa1f348458a072041086e193821a86ef12fc015419f833e11f21bac6d311a63fc21b5c00d12e105b6273816d0a7d08be18d822e86c726cc4fb84cf13c50d3628a84f08693026459e4247848e00544a98ee5001a259a194c59f1075091e35c800d048e29aa18fc689113d0c4e5d186e117490c3621c83059196020212fc6e312d507060b8874902dd04de3548fb1026e1d72083c107010905660e281c1025605620dec25f10dd037606e81bd17f10bfe2438f9504090b360818556857312a4240882484f310c413c42b58736334a147caa320ce14ac25b8ef701e10a0e02380811d46041c76c426d96223f4c11b40dd837a0372134c6e1139909763708a92844b03e464b414f829e241a084c023021107de34c834883873c6c25b8f22831f022c60b851e829b1b442cb8700801b00340e141498dc22aa2019ca2d00662c620a3ca4f03ee2ad205dcc291e7900ce09f8bd8801b064c39386bf06d6326c3668571001a00542ee400d856a326c1b586bf0d9a15c4019800d0b2615b42a28e730746051c20e862d0c9602ec4ab89530652257a05dc2270175051e1b58c9b0d7e1b342b883a3006615b4739862d0c96151418780bb12ae219c4a940bb84d21b8418689d080670dac35f8c9b0d9a15c401980150dc900ce05d8c9b06d61afc3668571001a164c2b68e73083a00cc46081470dc22a4c1948ab2828f2a441948ab08177326c1b586bf0d9a15c42b68e7300660c3c17f818f10ce1b84548403386c62a22006c36b0d7e326c366856d0ae21514739861f102a00cc05d8fe7027a00345b38415043e051c0a687d9100205220a6c5070df61fa41f88b70829334ec2f883f1133d051e00a88b48177326c40a803306d61afc366856d0ae2151473986ab028e052424583a3029a0eac853828f05721c7405d840304ba1b720a6c14d00f2140c3ea8fdd04d2089458a4269844e0c4a112cb1316462bf41418a108293326c40a8149028d053626f84dd138d05261b586bf0d9a15c42a286e1134a1b841b58e7304d2089c4b2414799360dac35f86cd0ada192a019c36b0d7e1b342b68e7300660dac18c814880670dac019831f056900ce119836b0d7e1b342b685711ce6055c019834d09160c14136822505e239a40a3895512ae219c388414786ea216a019c36b0d7e1b342b8856d0a8a39cc1d18147029a01e44e080330a061f644008d2f0be1051e44486e113b223240a387e904d21f745a482cd1619003635f86cd0ae200542b6800c8293052440e42b589161b8415a431f87460c7a1b1c6e115150c4e4e689810626247215ac9410f0e25920a6c14d056a29320a6c225045229520a4c31916ce3f9c0a681490dfa2bb21a6c94706ea250a136c90906ea2412134c3f110ce17c446d8bf084bf097c24686151b41097e134825f04da36da187c30f1246089c4a140cb8196276a1a4c6a30d4e1e420b6c16d0a710ca626e854917b50c7e85383ab203e0a3a187c22919890c364338b490626287a17fca7d1516219c54942518f461962097cf3d0dc2))))) (q (q (q (ReplayFast.packedGroup 6 0x38c0c381e38266345a0e0c75b03cd061e78f8f23022a3b542e481171e16044c6dc807b01fa039c74e825b0eaa1d443ad8a07051e1f4c1418f1b0ac23c645b186031e4906162298f9a82a711b4762413780da1a9434d86a701ca33cc14b829b057a3c2208dd0051e4102de2548f1c80eb0614762406f8a46106a036cf1f01ce33cc67a8f2300da170c790801b1e36112c03780d5085615347db406f889614c4296874a8037038c07280e71e3e3c8c2e48ed50e6a391c08c8db90082047478585c31e4201ec0378f1d00ea11fc267848700363c6479283d7058e02dc42781bd08a207ca05bcf1f090e3c647858297053e0a6c7778f0900ca286203ac06f1e3a038c07280e71e3e172476a87351c8e025408c8db900d6047478584ad00f602dc14b829f05363bbc78482db18e23c9431382c70d0a01d442a85b10cda1f4205bc0e301ca039c78f85c91daa1cd472381191b720104035811d1e16170c79084ad00f603f434387190e3e422c50387d307c2135c175827b0b5e106c20b8f190be6114430f406f9e3e172476a811d1e16038c07280e70e6a391c08c8db9095a01ec1e9848300de17dc38c871521161e8460e85a908c101be78f848300f603f40728297053e0a6c7778f0918e2189c23187bb0f42281c3e483e105e2135a036cf1f1e4612b403d806d1e3601bc723811b1daa046408e8db91e1601040228f1d090602cc15482e5112d011608c8db90082047478580b71e3e12b403d80fd0036135444b87cb037a42dc343829705360e3200dc11d1e16046404a80711e3e12b403d80fd01ce038c06f8cf308fe121c0b78fb91e323c241eb8ff7058611dc313801b0ede42a43b98a07202a3f3c02281d11d3a019476281310381006e14d82c307ae01c413f8cc30406006c777875d09ee04dc16681d103a63b140988e9c826f422c20985230a5622545e98e9c823702540388f1f095a01ec07e81cd0236004c84c87c9027213546dc847f0906121c78e8f1900b211541cb411b816e3c7c256807b026e36e408d8f0b05863c240a987cd0f96422c67490b7030e3c741e98483183a0804230852b1d8a15ec74e839d075d061e78f80fd01ca18dc0b788751dde08346388295052e0e7419380ae82df11fc243838f07ae3c620a9c07b1e3e03f40738cf309aa11fc24181e31e3904de0e68f1f095a01ec07e80e702721f343f984d509b611fc24184871e3a3c647fb857b074102de78f84ad00f603f479280b71e16046c6dc81371e3a120c0b784d4826f3c9405b8f0b023636e408e8ed500e201ec78f813702a6207c0b7c1390f99054e05b8f0b023a3b540e6811b1b723c7c256807b01fa039c32d865d05fe3c6409c87cd0fe613542de847f0af63fda09cc07b140e0f9209bcdb91daa025478f807b00261c241f240b7812a01c478f84ad00f603f407380e319e633d417182c70d0a158415d87cd0f961f2476a8a07216e1e6c1248119008a074c7628db901663a740208f1d02620e0423f848702de2c8478c836707c63ec43ae406f80da3c6c0388f2300f63c7c08b81151e163b5405b8f1d013601bc79282c70d0a0aea037cf1d07a6045476a81171e16044c6dc80711e3e3c8c03d864d00de04dc78c406f895a011c15c8481112e1f343e5806f04d61e9c67482c307ee08c420f41379e3a045476a81cd022e3c2c0898db91e3e04e478482c3026e054a09cc05f1e3a045c0898db91e3e04e402282ab143101166dc81bd008a3bba09ccf1f0e12419c09b8186816f045476a81cd022e3c2c0388f1f095a01ec07e80b70e121c4c50390670fa6155c09c84d50ac23c241e6847f071e3c9205bc1151daa073408b8f0b00e23c7c256807b01fa039c67980b709aa158423f8f2503c63c242ab81ed211604e20f1cfb9071e333430081e283db045476a81131b7201ec004835a827301ec78f81171e16158479281131b721cec09bc5f303d902de08a8ed5022636e478f807b01fa1f348458003022e3c2c0898db91e3e039c16382c31e4a3c2431b80b708ee0f3433b873a816f045c78582c31e120b1c79281131b7202dc78f406d9e3e3c8c16881371e3a0f7416c8e470226045c6dc8f0b058e0b0c0368f251e121f341c78a07016f02dc24982db1e3206f409c42d980f60b6438c871f140e1f4c0368f0b02360e0a16ccf2305a204dc78e83dd01be0b646dc811b02323c2c76a82c705863c94784838f0c6e11fc7e488750ff6165c7778e6d1c92083441142d9826e3c741be8f0b023a0b621bec3dd00f60b1c161806d1e4a3c243e6838f140e11fc1f082e50d0d0b6609b8f1d01ae3c7c256807b01fa039c6798cf51daa0b64384870f0e261fbc3ab87d309aa136c23f84870a823c642bd85bb0b7a148c32e8d4118b23c943058f210b0e21f4193c1a51d890b6603d83e4826f3c7c256807b05b21f343e58a070f4e33a485b81371e16045c08d83831c8d04de78f82c705863c9478483271c8e04dc405883d0af615f40d086931d890c9e0898db91e4a01ec78f81691e32011c240813907a2107c1fb826b04610b6603d8f1f01fa135424184811c8e3c6408b8f0b058e0b62168cf23001e391c0898117022a3c2c0368db91daa3c7c03d80fd000701ac3e687c9140e004c001808080db01ec78f85611e4a180c0f6400f9e3e3c8c256807b01fa039c04a800f1d3a01b40e9879b0eda) (ReplayFast.packedGroup 6 0x40968f1902d62e246dc80471daa15d42918f1f1d461c248338aa308363c6c2998e9d069e046676281b1113903a6384906703862b32023c16f008e046400a80e912150466023804d02ad011e000816b171236e40968f1903423c7c023805b9042391a023c1190342000402d81b503763b1404b81c91342022c087800119e633d46dc806b008e3a8c0f287090e1e0ef43ab81e709921e6c16082ed15d23c2a0b7c16b025a3c6408c8f1e82d73c8402683791a5a3c8402682de825b05ac026812d05be3c820b5c12d009a15d2096c16b030a36e478f812d1e3610e40b78ed51e4617244cd416f825a3c6c2918439095605bc031804d031e05543da81b70e260f94723416b8a4604b478d8f21030e36e421d816b08fe3c7c255810b031e422c3e6811d09a9063e0968f1b009a104c1e6862882d704b478d843b009a00045c383d71e3a038c60e8e470f6205ac62b87571daa068443e8f22830f018c000808a82df0134084412d80c601344ff41158a4e3c8a026c04d022a3c8478f8001025a10f42218f191b72143c28b818e825b04547908f1f009a03f679185c31335013608a8f211e3e01340b78f1917ba04b478d838701f904b62278db91d461c4c3e9811d05723c746a085410c0611fc79284af104903f608a816f1e3210bc7908f1f09f604b478d844f1b7203f4751412d82de3c6421781151e423c7c27d841b025a1ec20b7c04d085e04547908f1f09f60ff422a84471b723c6c09c8e4702d63b542e58387139104e61c383e501fb04b4387404d885e04547908f1f09f6000429180fd1e3601341958c170271013608a80fd1e362b3c291842f1e423c7c27d80010276391c0268f1908aa04e66dc888b025b1f942ac811d8b863c8a026c41b009a121c12840fd959e10bc78f84fb0002113c2238db91e322f7419580471d46150409d870b1e3a1bc43d280fc822b3c7c27d80010a2a3c6408e811508fe04b409bc8a11b7104b608c80471d461c2c3d2865908963c6a08ec11d08fe044a08ecf1f0a2a3c6408c84fb0002266c5c48db9008e3a8c384870b15461e9432c83f51e3600641e88f1d0ece269429185331e4616c40b28e9c82330004218843f1e36005c6dc41159e3e044c2b782350a2a3c6400084871c8e05ac02d813b1daa06840da8ec5022a3e946dc41158392043c751870f0eae17340f3410d9d4612041e8810c8227020c78f410da08e1c2a083c8a31e4503f61e883f481c710ec07140e5842a3c8a071c18d07c9037e1d48ed481af2d1c7cf90008187014c03640af8002305a056cd3d1b7102a66dc804100c6148c67a83d907b60f5c1ea838b1e3a3c6c0278aa11f8d01ee0fb8fb680eb1f0474e406d80023e92025c48704e901160008c171e322c84291878908ae2b7c38e8f1b1f863bbc7858e47053e09f200dcf21001f115c04780018002391c0898db900d6045c7858f2300363b540e68f1f0b92003c256806d00f603f4071804b1e12011415581bd020e1c2438787130eae1f4c15a81eb103e3b141768248809701ac0e685c9095a026416184670aae0aec3ab8a0703d60bd4083404580da039410c839905190006791801b1daa3c7c2e484ad00f603f404a804509aa1f2c3e487cf216e1d5c03a81e901560004025804100263bbc6dc84c31e160b9c0574075815239b400d8ed5001e038c0d081a500e9011678f8487008a3c62054cf1f1e46006c76a85c9095a01ec07e8049035207b478c80451a4e02aa022c00f1e3e039c23f84831fee3c7200dcf2300da039c07180e50e6a04747238f0b003639b4022874501520a5c14d81371e123b140e88219051a069c0928a228153011438c80e301ca039c39a8e47023236e4020800f1e3e03f460485f7015a3c6478e847f1fed011607180e501ce1cd47238119027236e200dc00f1e4601b40bf8ec503a2006c022820f067a08da022c0e301ca039c39a8e47012a04646dc8041023a3c2c78f8f23095a01ec07e81bd1dde0f84086829f0e160b1c16190b71e4a3c242fb80ad02de3c7200dc11d1e16038c07280e70e6a391c08c8db900f63c7c0308063037a3bbc78c83e1053e1e64604400f80da1a9c78f857b001e006c762858b0db2165c0228e47034a069c76a8e6d0232047478580a900c2018c0de8eef057e3c6414f8487148102a6036857b001e006c76280451c8e069c736896d03421a9434d8cf319ea205a022c06d0d4e15ec00d858b0b2e1b644b685911d8a003c0d080df022a3b540d18e6d025a016c061815b067a0c6c3a1831d08e6092a00dc00f0342065c036400f9e3e3c8c256806d00f603f40c38e4703823b5408c811d1b723c2c00785c300363c8478d804501663a740548dd101ae3b12054c04100d602543a2907f140e1c6c33083e105ca02a206bc11d1e1604646dc807b026e204a059c1330a661f02022c01b1e363c8c78f85c31e4201b40e881d31d8a3a741af8cb6801f070476a811d0232061c7238f230336035c00780b31e36011478e419b81fa3c7c03d8f23095a061c72381c11daa04646dc811d1e16078c0f68f1900da16ec291819b1d3a04cc3e041e380821fcc3f887f5140e42dc3e783e101520bc426d41c1830e391c78f8f23095a01b403d80fd01c617240e681e31d3a07b478c819b0b761fe40e0419b9e46039c291852b0a4e066c78d41ed890e349c41e418780da)) (q (ReplayFast.packedGroup 6 0x2a5c6dc802f0482391a02ac59b098a153a026cf1f00aa36e4042812b1d8a013478d80091e3233cc67a80b71d4612bc3848f2515461844291834e810b002478c80df1e420004042842f08822e246dc40859e46021476280df1e42011c2e080010a4e07bc39f8fbb0fce1c3c2ac84fb026e005c023800119ea0f947238c1f020204ea042c00901be005c072817f181e2f7404240e581be175c023408582ae0554030876a809b002478c80df1e42011c2e08433009a13ec0428e9d1b2e1f7c071c28f1e450216023804d0012037c26284fb1e320f3c790843317a6039476a404d802e011c0008cf5010a01347238c1f01c63a7409481018f06056a071c00101be3c840048f190866103c29480e311860c4a071c0df02be103c29e40858002005c09d8e47009b3c7c06f8f2100123c642198017008e170400084ab031e041405b84d51b721f343ff908b18563a72004c0df1e42005c02385c10002018c004846b0a2e16742c98e4701c63c6c08080851e3a154478f8f230bae070c79281050a4a05fc7d08ec505ee3a741c98127009a16fc3e4865b09b504060718f1b01be3c8421b8f1e81c7011c004859d0a2e0f542238b86810b000409b8017000200242358e4701be0214790400980123c7a042c38701c500260048f1b01be3c8400b8001086e02143e68a0702023c7409c8e4707ca04da09cc493027502160048f1b010a04e406f8f21086e12ac03180470b8201546dc810b09aa11fc2054139802e1a42080c0df1e4210dc8458388810b13ec78d80df1e4210dc00b80470b82000404281011b7204e43e68a070fc60f942ae8e470d8e04ec1fe86248273037c790843702da04e472341019e36037c7908437070e02b622a8312810b143c06f80470a76175a004c063000202b478f80091c8e0404031802f08fe120c78e874d088e2912017c0df1e42110c1f287130fa603fc02385c102d61352004c0df1e42005c0008c1f0276124c23f8f1f1e3a12a40b28db90216110c0b687cd0f96281c6748de901020214777800921560aac2318169005d059606f8047089222642ec410181be3c840008121025204ac74e8ec5039e04047238447022a059439f87d302da02446dc416d802e3c7c000813b01be3c8402385c10216110c0544101888e04a474e812b1d8a073c09080df1e42011c2e0811502ca22447dd87550e1e0d4476a88991b720f942218f1e81bf037c080816d1e32018c28a89fe82db3c7c00088a11b7202dc0b5c4ad1e45040622580df8002011c4508db90b8233d478d80df1e3e013c255810b016e3c6428a810108fe0dec26a85f30f9a281c1f28e470936167451a8620820302dc78c810b002e011c2e0800118ae2e1c72383d707ca3c7438984832075037e78d8f1f000222846dc84ab02d602de00b80470b82063c7518c6f104902a623f8493016e135200bc0171c8e06dc3c58046802f011c00b878a808303fc1f2816f0e1d005e06f8db90082005c78c80630342011c0d881f103f23b140808e9d05e62f4c5ef8f1f015204b408c847f090632a478e80a308f605b441c412d9e3e36e4221804f0a663c82080c127039e36e407f806b012a3c7c0968aa30202059425584a90a463c6c78e84470ecd04b678f8db9008203fc38a870919da02ac1f28f1d08fe10bc221804f07ae3c8465487668203073c55187410f361efc0c482c11451037e06f8047002e3c640c2859f03c2176200bc01701fe040406f8db8802f068402385c1000204b47908187002e2e2478f8f1b085e12ac0f641878342065c6dc412d834200040968e9d030e065e4108f1e830f1ffc6dc416f8eae0dfc0f3412d822a0684096871b107a3c7a096c1a1008e17047dd8757069e096c76281b11da904661f280ff16a9016e16080fa808f011c791404da0ce2a8c209801902c9011e02d8f19025a3c8478f80470002061c0d081191d3a1ffc6dc804d1daa05bc2928144809b000402681191d3a1ffc0c3812d1e423c7c2e1805b1e32018c6798cf5036e06c40dc82f317a6391c7628c9d0152274c20586db0afa124478e416f90fa1d5c445814482333c7c0968f2100b63c64023816f023236e20b7c12d1e42149c0af8f1f0b86016c78c816f008d061e78f812d1e42170c02d8f1900c6011c0268fa11d3a149c08c8db902df112429e89c8823310bc08c8145888e3c6a08cc10b03a63efc1478cf08007073408787cd0f9e000c503875707ca02146f488411c8e0ba477790ab1e15016e0968f211e3e011c21780011e46170c256805b1daa046474e87ff1b723a8c109871303421f4c0c788248233073408784ad0b86149c08c85bb0af60514762812703de216439f81a10fa6063c26a4145825605140ee8198828b06840da81ed1c8d046608787f50ff21f3c3ad84d502de096a02dc00102323c8c0968f211e3e016c74e8527008e07bc0a28fbb1e361c3c751844f1b71016e00081d70ffe016a036cc4d069d016e6dc805b03fd015602a806c82df06840c7412d9e3e0004096816f026d05160a2841a82df05bc78c8ed5021e011c2178ea30e261f4c0c3818f1e461724382418f800211fc243813b1c8d061e0b78f191d461c3c3ab8ed5021e06844108e47036a3b140e481e70b923c8a0b7c451008d04b678f8047025a05ae2288f18825b04b41d48db8825b00047e5805b834206dc02d4047809a) (q (ReplayFast.packedGroup 6 0x125478c8bcd09fe174451240af80da391c22d8f1f00ce3c842e184ad001239b40d08b4708fe124c78c84ff087a02bc26a87cd0fc6064c2ae40af9e3e3c840368e470342116c0338b4709263c6421e80091cda014423f90010b8612b40bc80c7018a043c0888ed51e1602bc15390ab1d3a3c247778527040e095c271858280cf36e408580668183014c060803d05c20a1a05bc5c5001239b41e683d707ba3c6478d84ff08661494066406d80da024476a406d88b602dc0368f22816f02dc06e8f19097a3c840048e6d1e3e006424381a1034e3b140578e9d1e4604142568527020103760008f7c816f3c8478d8f1f086e02da02ccf21001239b400081d70116008c02c81711e32147477540b79e363c840048e6d1e3e00640d081a71d8a02bc74e8f230b8614a425581d3051e02dc3ef86df0ab502be0ea8fa9026239442e84091801239b40d4801880db36e407f80679e423c7405180091cda36e4021806b00023c7c22185c3095a020478187090e1e1c4c8338aa30f6e1f943e98c3509aa3a7423f807f00da3c6427f83c30ab23c6c29188f90a823504313857b192a17cc30180671e4a03ec1608d030b6e005c46b879a80ff3c7425f86831e4901b67908f1f0b8636e422184ad001239b402180810e261f4c26a847f1fee15ec64a84031b723c8478f8443001239b402180810e121fbc2e184ad1e06111c78d85250dc216e2033c0091cda075c0ed81531da9010627f8994803f0634040401980823c2c0368db90032019c03280091cda007c0928ec502463a7403f8813052e0a6c1c8407f825a2c82020c06d001239b400f81231d3a0064020829700fe10bc027812d07aa2d64212407f80da010414b8db91e3e3c8c0aa80e480cf01b408d807f008336e40048e6d003e048c74e81251d8a048400c80a5102610bc027812d07aa109465a87c1044a0e8c033860c803f006478f80091cda012400f8f210082012c0368db902320f94409847f0e160a5c4478143028213ec196871700ff0a5c05280010236342414e406f87ae0fac2a0406d815e0062025c43700da3c6a020c01f1e42006478f8105001239b402480011e3a120c05587190e62050c0208db9009610bc048404b8032002473680491e3e3c8478e8483008236e408280ab0e3e1f4c254800109aa151c7538f7d1e3501062218118803f006478f8105001239b4024801f1b72010478e848319da046438c842f009e281c398889107aa01fc0a181411e4613ec09d801709e610942b98eef0236089c5ac80dd029a100a020c01f1b72006478f8105001239b402480a5022a056c78d804f061a0464384870b08fe2a8c447814309f6010476a8f2301e23a7439987c080833c7c2e68040803f401400ccf1f001239b402480a51e32208441e8db90e32422c3988019085e10c421e8f1b1e42057c02587670286127c27d8017003d006678f8f19107a1c64398908b104236e40048e6d00920594790801909f613f4025814100de3c6c226815f002e15d2037c83d0e321e9c8458715090e025403883cf083608141fb86f30d6a088418a8ca0809700247368123024a3a747628789164201bc78d4019907a1c6439881050092012c00c814282cb20f438c8731020a13fc51780190095057e08280091cda012422685331e463a7409d81230e6e42dc447883d0156050c78c847f09f60164524415b888a1d9a09dc0091cda148c2998abd1d39046e6dc8eef1e1606f418441138226124c0008c570012211402f8b6a8227124c02f83d719521144089411588a2148c0048e6d022a01b42998f231d3a074c5808fbb0e1e0f948028db8822b3c7c08a811b1b71045608a8f2302aa04ec76a4155801239b40d485c9008104ee08a8f23014600041bb8f1b095601c479280091cda012408280810e261f4c5038b411e16158444185b1134904e67dd813781e23c8a08dc0010121045678d84370236013a036c42f00023c8c08a809100d9045621783d7097a1d9c08a85410af6161478f8523001239b400084ad026e3a7412b84d30b92132c0808ed51c8e06cc62b4137885e0024299812d191601642024115885e1d9c29184bd000211fc2498f1f1c8e041425681011d3a02440964101812a002473680010246074c5c08b0105821cdc04f90b70ff63b52036cdb9085e1d9c29180091cda010c762810108fe124c78f812d1c8e041474e81a700da02aa080c54112da100a06fc1d11e4502de091852b0d6603c2042c3c318f228ba00bc001002e3df478f801707aa111c3b38f1d010a10942538db90216002473680430b8233cc67a84f301be3eac3e687cb140e42dc03f81bd020202dc7234101801239b413987fb052e03965c18ed481bf005c78f83d5088e309c792842501f200046798cf50d0a3c2c05b84030b3a0d943248306816f0f5402f8ccf1f161012042c47f0906101402f8e46805f0f5422384251e4603dc0df8f1f1b7233cc67a8f2108860c4c293802f1d390156226808e802f005c78c85c11e3e003c6dc80471e3a01362258766808f3a8c63782b8802f002473680171d3a3c6479084ff022a26d200bc01703ae060c0eb8f191e3e17046798cf51b723a8c38987d305723c746a0802f8c0e17f433840178c5e3b5478c8f21001239b427f80091cda2c8448781a31d890026023801701be002478c804d1d3a04a478f818f00aa) (ReplayFast.packedGroup 6 0x75c6798cf502ea07dc025404d80163b540018f1d001239b4021810b008e020478c87130fa6135423f848306c2391a025c00918823c840058ed503ae000c736800103fa05d459083a31fca33447628ed70942152c34581811091012600d852300163b5400981d700063c740048e6d00021f040298023026a04cc0ff8ec506863c8c2c88fa70afa013c4cc89130ad6138200dc52300163b5400980031e3a002473681a1003636e4021806d00a63b147918f1f009e07442be810b188d006e291800b1daa3e34009cf1b1d3a012c00d8013001239b474e812300063c7478d83d3096201c40058ed50136013460e80550e6e33a485b842308c615ec3138f230afa3b1402d81a10366391c02480ab020602c437b8f0b052e080c13b8c371e11016e0058ed503aa10bc044819880ab3c6c74e80091cda048c09b404d801239b409181390f61006e74e8f1b00063c740048e6d1b72010c026804f00363072026ce9d1e36012e2958f2280273a740098f1e80371ec43da8fbb0e260324580401388fe000c78e800b1daa120c2408e471e32017c1b0835d03423b140e780091cda048c0018f1d00261cdc4fe818b0afa3c8a009c0091cda048c09b8f1a8017000479181cd1e3e024408785c91c8e013478c800b08fe315c0d081e70eaa006c0488e47009a3c64005847f00be012c1ea840680170244723804b002601ac00540139e463c7c2e4810f00063c7425981cd0136015400988b90ea21ca202ac04d1e32015474e805b003605a479282c700de3c2a00dc04b0122391c78d801b1f86013a00dc0031e3a0f4c503908b1e3e043c0048e6d0c6a006c54e8db880b70244723804d1e32017c04e8f231e3e172408781cd00063c740048e6d00021d543e681e703d63eac0d081a305da02f42358ec51e160a9c15781310fd60ab410e858880ab3c8c78f85c9021e073402a8f0b00ce01bc792805b11221d54394405b801239b4091804d1e32012c02d8f2280df0244723804d1e32017c6798cf505963c2446a8d1480cf00247368123009a3c647918f1f0b92043c0018f1d0966073426c87cd0f9e22443ab8bbf14de30d407881eb0a460d2c7908f1b077a07d462c4055801239b4091804d1e32012c7918f1f0b92043c0018f1d0966073404d82a11e4a015426c87cd1122016e5df80f10a461ea478d4055801239b4091804d1e323c8c78f85c9021e073417681eb02d21d5478d889101e1013602580911c8e3c8c78f85c900063c74023800a80973c8c78f85c9021e000c78e84b3001239b4217804b1e36013478c805107a2120402384d51b721f3422687a718323c82026c145009710bc0488e471e463c7c2e4810f039a000c78e800107a6013478c84511e42149431a87b121161d5c3e6804b14cd01360018f1d07a63c8c78f85c9021e12cc240804709aa36e43e6801b211618d200dcf230a4a006a025c1a10152315a005cfc31b71000e0268ed50006024472340038006125c24a8cf319ea1b6a001c04d1daa3c7c087804b1e323c8c0e685c90016079c0f581a1168e36e421f80032049002e0258f190eaa281c7518db9001e002a026c00b1e3e019c026804b1e32016c6dc8ea30e261f4c3849067140e042c035806700aa391c102806f1d3a1f0402981d700463b1404b80df0956012c78c80a30002426416080fb097e3c941a4865b058e3c2413c8f0b08fe3452037c06700da012c78c805b1b723a8c3848aa3026d01b60048e6d0242048c03a406780963c6403387091d46016c6dc40678a46012c78c800b20ce2a8c20d8f1b02763c8a02dc0550186391a02ac04b1e320024736805b0a46019c02a8f1b1e3e00640828487083612ac21881a1034e422c76287cd01a2033a02ac06700020154005406780b6148c05280950016002473680011b7203fc00c81a71d8a019c25e83dd0a66027c7918e9d0582048c0e98b8109760cc479240679b72148c0258f1900123c6c7c780e90609016e0048e6d00b63b140d3801880b7002c0298e9d1e460024736812300963c6478f805b009b013478d405b886212ac078852b0e7e1ed4566404b80160024736804b1c8e04540ad8f1b1e3e006408281a9034e3b5476287471b72013c182870900a6038c74e405382621f02025c00b08a20cea005c00900da391c03380530096002c78c8493089201ba005c07f0342019c0058ec51e4607440048e6d024a01b47238f21145e1cb45518c351d3a3c7c105805a80ff012c0368e4700ce014c791800b1d8a3c840048e6d000202fc2498bcd1e3e3c6421e85c309fe01fc2ac855d0a46149c36380171d3a154c7d481a31da901fe0048e6d024a1f843ef888f154628bc61a81a300fd012e0368e4700ce014c7918f21001239b40008f1b0a4a012c05f847f09263c7c78c841b0f4623ba025cf231e423c6c2928067001239b40058ec5024a01b472381a1010a3c640898f1f009602b2033cf2308b6019c78f407f9d3a016e11e8ed4802308a405a400b9e463c7c0368e471e42116c0048e6d0b86019c05780c503663b540e680b7021e079c3aa875b11221f4c61a8e9d03b604c40058f190926012c40f807f0146000407d80c108ed002e08785c3039a079c3ad87d30eaa1cc43a880a308b600247368001087a28bc40f800b002201fc02d8012818b02bc0368e4708b63c7c0338f210b8600247368b470926)))) (q (q (ReplayFast.packedGroup 6 0x3acc00c83730e4e1774035c0150083003c2b88c9a803300641b586e700810066006801901122d14035800f0ae202e2044c08b011100660068091001a0234123800f0ae20062048c6ef0dc22c9a046c089085e022e00a808b001a1b84035408b801a25ca044ceb3010b0dbc006897306de003404640818d960b7203fc56d001d01ee365800e80e3221476f83ca80db126c73081c502560d32025c06d00961b7c47e406d8dce012e02588430dde2172025cc9b00da003c2b8856d002a01fc0fc859f002e01c404d8099082a01ec36986d1035a199c38188e7009501fe64d806d001e15c400a807f1d66003c2b880150a8a1aac0d5817d106a23dc425407f993601b4007856d108d01c6038807b83562032038c099035a2b9c333406d91fe1b8447d4031806200e403e811e80cf13ac34884f880ab3acc86b805480c33394340405f8d023f340454053870a09c2007cc9b078a003a023c5e10c06150431d402d844e01b200cc6ed12d5003e03f86cd0d621a5c3078d2d1fca003c0388291003200b40b984c7047e25cc10f89e919461ff440380470bbe0be402f89f30c9a18f2016c019001e3f94029863300e21b3434d83430522006410f860f1fca01fc3588d2d005a072c1d48bd313d2328c3fe8807008e2052016c0710d9a1a6c1a1829100c2005450c85950032087c307800f00fe1a5c69686ab16b23e440798067098620744f48ca30ffa201c404802d1e5e1162016ccd7005a051c2ef89f280cf183c6968071002a0a442ca8b5901e61b340298019043e01fc34c8fed1056131c4f48ca308b2200c1f4894f124226cc1b187c5091d014e03880150d9a1a641b6869b103a166c1408c9e808f052c121876500a617e44e8852900cd0066370800f93ce01c4148821f1fca058c00a8d1900fe176c00786cd0d32277c1b6891d00f627042cd80191fda174c4a689af03c2011a03dcd1913be01c403f85db0102003c27d84dd047201ec4d7407180e23aca040cd2d139901c603880811fca25ba040c0711fca2232038cfe50c1e01c403fc60f13da183c37089ea80f71b3434d869506da0b5a007c07b001e1b3434d813d0686183c06c836d019501ee09e86cd0d32003c307830b00f630943768c3280f704f43668699001e183c18586e10dc6308a03ac15d179d003e366869b027a0d0c759800f0c1e3f94038c81504860dbc12c8000803704fc488400f80e23f9403d800f003604fc077401b80ea01c47f2801a80f70db40388fe504bd01d63668699027a3f94185825f00e1003e7f286cd0d3604f41a1800f00e33f944b9406f8ca23d7a036c22315b101ae4b783711319019e033826304ce35ca033cd7104de3a6a02fcd071d7617ea02dd07d1bcd000e159800280b30fb42c6405593061b844c0405382960002027c6ed13710136408891680971b441ba40498d2e0122003c673000d01263478292808f029c2f640459f862c9425240439cf61b2c7454041801a16b2017c0370329007e55b8a51147a08a452c4009861e002200dc6e1165900662b581af02a2071c01d822d10bd005e7e18158802704fc515400f8dc22bea005c447037d00264a5895b044624e2001cb5f0795000600080130006111c78c400380163c84000842f001239b40078db90086000c78e84ff021a3c7a005c0010896004a000c00f1b72000478c800b087e3c7a005cf230016000478c800f1b72004c00b813b1f761c3c7518f1e802f002c0008f19001239b4790851d0081002e78f80031e3a000478c800f1b7210fc75180470e121e8440581611e45000600780130002148c017801307aa00042918425184e06fc0058ed519e633d40368017016601ec3be40179e46003c6dc8f1f02163c9425385f3001239b402180031e3a026c74e81d30032005c78582c710ae226c0de834b10e2318c032826c8033074c0078db902163c9403580031e3a026c0048e6d1e123e241a482cb140e3f3c80a8a9d0fee33a4681866b0b661334232401780163eb476a4001801239b40078db900d6004c0058ed500063c7400081691e4a12d478f810b0032005c2998f231d3a04ec09181d30e6e224461c8349216e0b041638f091e160f1c1818297054e17dc7234017802e3c7c0078db91e42110c07e4019802e3c7c0078db90626110c790857500060f040834017802605a41ea800f000633cc67a801b003206fc00b8425005e001c30385fd0802142c07680f90d52272c10d8f888033002c76a8003001239b46088d4b003e391c00c81a1034e04240bb8ec4803f00246a5801300be27fa00dcf1f0012006c18989a9099a273200dcd4b0805003e00980dd0026113c0048e6d1e32000c78e8f1f0902003c79084ff087a006c5c98fc3093d006e78c80031e3a3c7c0078f21087a00242408bcd0a4204745ca40138736007c0058ed5034200647238f1f0026006c08580448037000c78e801b1e3630743da8713003e002c76a81a10032391c00980091cda2a74022c23d1b71007e00d80131e36002c76a80031e3a00247368f1f008a3ea46dc804f0086042c00f40459e3e006c0058ed500263c6c0018f1d001239b46798cf50b8201240258e47003204142418eaf034e10bc762804500b1012e5a380d7093208ea024cf1f00063c7478d84b11b72013c026401b80163b5400981d70002006c0ff80490036148c0058ed50026) (ReplayFast.packedGroup 6 0xcda009c1490013001c02d8051002e002401986e3000601140288013137100261298051002e000c00a861b000e011402d86e10a360024027401784a6005c30d8019000e016c028801f00421c1c5368c7d1cee012c0388d608043001c02d80511035007e1298007001e151402d80511dfa0bec021401784a6186c00380450446089c00b801f115600d44a5802b1359007e1298019000e003c2a2805b00a2008200bc045044e001c02d8051000600cc00b813f11d9005e0038045044e014402d8003147200ca00ac007008a016c0288015044e005c0018033003e04fc51c401f80a223b200bc045002a089c02886ed1376094c02282270746006430d800700b6014400b801f166e00ac2018b2902ae016473b401784a6006402282270da6186c007854500b60c441998c7f16ae1e3402c87db0a06137400b85f500762f1a00bc253008a089c7398047005a1c045e240158dda005c129802f0032186c003805b00a2055c735823314da015c00a860317de39fc19089e4802f00bc00c80450672094c01780190c36001c022800f0a8a016c02888d1006e17c44dc802902ae39ac119802b002e2f02017c00700b60144001802e8073000c003804500a2306c4dc402182ae010a004c0310011001e00381f90041001e01c83cb000e017401e8021803a008201ec05b00a20ca2010c253000e0104007854500a200f4201802101c100f60038041010500e6020800700a2100c316804107960074032800705a600e402980631656205401e800080cb01040384053808a014404180211eb63a041978efe80830104129400784a6010464d82530b4a016c029800711b900ae2ce802a808b016c759402b84a6016c02881570e020114015404d9ac2013473c406380b6014465f405b80d6094a017c6ed005d00ae028802b0859014e00e864f0d0101460288252806f0c7c01b405180fe326a01ec08300b500e601c803d1bc201347ab403d80be012c6f14015802a39da01dc03b00a100e67ad8de700a63d82010c02105a900566b080531cf1000e001802304a5000e0318015000604ba015c0150056249400786cb0071000e09e825303f22ddc2cf80230c9e007403d8681079600f408b800280c701fc129405f88621632029c4350b19013621c858c809710fc2c6404988221632023c593054500e600c8680806f021419a402987de163200bcadb0bc20bbc15b828917de0f2432380290f02083c300801680530c041d2401781260a240254007801e163436c86d500fe07e401b8017000d008e2b8800e801b15a4007400980320952003c0630d9617542c9859d0dae1b643c586c90ace15b42178009001a005400383b2801b10bc06a8767001a10a40238022801b055c15180390052067400688cf009a3d747ac857d1d8d00262b3842f0ece17542c9859d0dae1b643c5856d001210a46138425189203b407c80f70d9617f43048053161e008c00a831b103a2c44117805f050a019a011c157003a233c79e8b1b009a01bc03c40098baa167436b86d90f1615b4024831b0732009c365801d05de008c0ec800880c7007404040458c920112014c029059d0186014806880bf00a47db4053805219c2028c02905f9012e0148b02809300a4602403d80521b6a01dc597054500de01486ff03f201b201ac4cd0b1900c61f8858c805f26e44548eb280570ac425040298d56094a012c2610001008e0ab8ef9009a39aa00ec0191029001e029801d000e003404682dc803b187c3618b25003a001c18c80150d5e003401180530d02321c03181290456143c07585808047014c03286c3164a0c64357800d0d02251468082c900622cfc011803c803b014c00e4023802a03aa00ec319002a007458280eb06821b0c0068b250d020c6435780771a020c64018401d801a2c94340801501d6188c02483190d5e1afc1b4894515a63ff44148025068a32ac28a8816800f008c00e8b25000e0f545db8319002a1abc014802b01d61d7c01e8063068d00ae00380150056001c00a82a507aa001c59280290d5e128c4b44029802a003434082a5005100ae15281668047007400383d5002a008c2f282a5084d008e01b8b2507aa2edc18c86af001a008c015853700c21aa2015c16701ee05c2011c023000e0054152402387aa2edc18c8427049e0da41c28252800f00bc00385e900760a2c06d4007805e324c36983d5176e0054357802b0046362401a821712d21ecc0b38007149100d66c4802307aa1784122810919ba3e4a017c3d5176e0c6400a8035009600ac07a8c13005e0644162404b87aa324c3698bb704e20a64039821106a613ca01dc6d307aa0c643578427084a0c8c127853700a62c1201ac3d504e2324c18c838500e6021c03e81fa8057324c36983190d5e00f43af887700c60a644c7401d8116009c18c80150d5e00347ff801d00be0224602401d80960f7c1ee83cd004e00e401a803b06321abc1ac835506ae301412686d30e4a1b7422f85e7208a42144fa82a515ea0c5c334866708d2073c0938209067e1bd4216802b00a211f4861872f003a068c3564029881e1b3c5b78771163e00a40bd83570cd2117c0488317039e1e1437a40918da621cc297819f0de9022e029808b011b023c02b80d28117187c0068681176e0c643578fb70bfa18241928b0503be14dc0b840898d7e181c3114019810a)) (q (ReplayFast.packedGroup 4 0x2e0058e77009639ea002c05111d5000e028800500ea094c006800300b60074003805102ae003c2a280151029000e02d8051000e000c05d400584a6001c0228017001a006c1298045002e0034011801100b60074028800702ae003c00c829708ae112c2288e7b1ac239e473b827d000a007c7358227151a1bb45fb401f80b60074003805102ae00247fe90ab00020994738401984a6005c006801100b60074003805102ae0114119802d1cd5005e00b826913a1005e129801100b60144003800f0ace02ec129800f00b60074003805102ae151400ac04304a6001c02d805102ae007400780090026358464486bd0096013473b852d16c613cc07c8e6b00c20092009cb25011e3ffc73b8e7b01ce009c02f84271cf1004649e8253001e09742b38b74801300244f382530022016c0288007001201e40ab893d0032186c0228227006239ac5368e76802301444e080098dda094c00380450012005430d80390026016c0288157003a39ec01a80110062005c6a389fb140a00ac500401184a6186c0048039000e016c0288157003a39ec01a801314fe004401589b88023016c00e800700a2055c0228233002239aa00bc253008a003c2a2803101421b84534401584a6004c004861b000e0114007854500a20e8c3708a0b151629740188311003a) (q (ReplayFast.packedGroup 2 0x16c0288001005e01e2000c81504a6000c00284dd00b600740048007008a003c2a2800b0a061f743c7805507460964000814f19c600fa005c2530006148c02d801d000e01440ab8009001e151401180131ac2002c0268042800b094c001852300b60074003805102ae00244de80050046004c0248d611cf2) (ReplayFast.packedGroup 0 0xbba094c00786cb000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36608 : (runProg 6 (evenMask 217) (s36608,get4 s36608 0) p36608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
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
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h94 h95 h104 h111 h114 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36608 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3780,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z809 u76 76),(R Z4910 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1756,(R (R Z5815 u120 120) u127 127),Z1756,Z1756⟩,⟨(R u116 Z2644 116),(R Z6869 u104 104),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R Z163 u12 12),(R Z4162 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1047,(R Z5141 u84 84),Z1047,Z1047⟩,⟨Z1925,Z6116,Z1925,Z1925⟩,⟨(R Z2877 u127 127),(R Z7147 u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,Z5340,Z1222,Z1222⟩,⟨(R (R Z2157 u46 46) u58 58),Z6448,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3324,(R Z7547 u104 104),Z3324,Z3324⟩⟩,⟨⟨Z609,(R (R (R Z4823 u12 12) u76 76) u120 120),Z609,Z609⟩,⟨(R Z1420 u12 12),Z5617,(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6764,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3547,(R (R Z7824 u104 104) u111 111),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z873,Z5004,Z873,Z873⟩,⟨Z1805,(R (R Z5842 u114 114) u127 127),Z1805,Z1805⟩,⟨(R u116 (R (R Z2716 u84 84) u114 114) 116),(R Z6896 u104 104),(R u116 (R (R Z2716 u84 84) u114 114) 116),(R u116 (R (R Z2716 u84 84) u114 114) 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4240,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5172 u84 84) u114 114),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1973 u104 104),Z6204,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2960 121),Z7241,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z387,(R (R (R Z4750 u12 12) u76 76) u127 127),Z387,Z387⟩,⟨(R u121 Z1274 121),(R Z5415 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2188,Z6542,Z2188,Z2188⟩,⟨Z3382,Z7593,Z3382,Z3382⟩⟩,⟨⟨Z652,(R (R (R Z4846 u12 12) u76 76) u120 120),Z652,Z652⟩,⟨(R Z1498 u94 94),Z5673,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2391 126),Z6793,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3998 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z922,(R Z5062 u84 84),Z922,Z922⟩,⟨Z1833,Z5968,Z1833,Z1833⟩,⟨Z2770,Z6947,Z2770,Z2770⟩⟩,⟨⟨Z296,(R Z4491 u114 114),Z296,Z296⟩,⟨Z1129,(R Z5207 u127 127),Z1129,Z1129⟩,⟨(R u71 Z2022 71),(R Z6276 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3058 121),Z7313,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1336 u94 94),(R Z5505 u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2240 u111 111),(R Z6656 u104 104),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3441,Z7672,Z3441,Z3441⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4865 u12 12) u76 76) u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u64 Z1626 64),Z5713,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2454,(R Z6813 u104 104),Z2454,Z2454⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4046 u12 12) u76 76) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z973,(R Z5108 u84 84),Z973,Z973⟩,⟨Z1893,Z6036,Z1893,Z1893⟩,⟨Z2837,Z7018,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z319 71),Z4595,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5290,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u57 Z2095 57),Z6360,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7448 u104 104),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z512,(R (R (R Z4796 u12 12) u76 76) u120 120),Z512,Z512⟩,⟨Z1381,(R Z5565 u127 127),Z1381,Z1381⟩,⟨Z2270,Z6738,Z2270,Z2270⟩,⟨Z3500,(R Z7749 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z758,(R (R Z4887 u12 12) u76 76),Z758,Z758⟩,⟨(R u65 Z1701 65),(R Z5786 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2544 121),Z6840,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3801,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R (R Z4918 u84 84) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1762 u114 114),(R Z5820 u120 120),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u116 Z2649 116),(R Z6878 u111 111),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4172 u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1058,(R (R Z5154 u84 84) u120 120),Z1058,Z1058⟩,⟨(R (R Z1945 u46 46) u54 54),Z6132,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),(R Z7158 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4738 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1232 u120 120),Z5355,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2163,Z6468,Z2163,Z2163⟩,⟨Z3351,Z7568,Z3351,Z3351⟩⟩,⟨⟨Z620,(R (R Z4830 u12 12) u76 76),Z620,Z620⟩,⟨Z1433,(R Z5631 u127 127),Z1433,Z1433⟩,⟨(R Z2342 u111 111),Z6769,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3881,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z882,(R Z5035 u127 127),Z882,Z882⟩,⟨Z1815,(R (R Z5851 u120 120) u127 127),Z1815,Z1815⟩,⟨Z2735,Z6902,Z2735,Z2735⟩⟩,⟨⟨Z268,Z4423,Z268,Z268⟩,⟨Z1106,(R (R (R Z5182 u84 84) u114 114) u127 127),Z1106,Z1106⟩,⟨(R u7 Z1981 7),(R Z6224 u111 111),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2964 121),(R Z7254 u111 111),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R Z5458 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,(R Z6552 u104 104),Z2198,Z2198⟩,⟨Z3388,(R Z7607 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z663,(R (R Z4850 u12 12) u76 76),Z663,Z663⟩,⟨(R u95 Z1584 95),Z5683,(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨Z2402,Z6798,Z2402,Z2402⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4014 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z941,(R Z5068 u84 84),Z941,Z941⟩,⟨Z1848,Z5984,Z1848,Z1848⟩,⟨(R u126 Z2818 126),Z6965,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4523,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),Z5237,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2038,Z6300,Z2038,Z2038⟩,⟨(R u116 Z3105 116),(R Z7357 u104 104),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z472,(R (R Z4776 u12 12) u76 76),Z472,Z472⟩,⟨(R Z1340 u94 94),(R Z5531 u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2244,(R (R Z6680 u104 104) u111 111),Z2244,Z2244⟩,⟨Z3449,Z7693,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4869 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1649,(R (R Z5740 u114 114) u120 120),Z1649,Z1649⟩,⟨Z2463,Z6818,Z2463,Z2463⟩,Z3689⟩⟩,⟨⟨⟨Z88,Z4105,Z88,Z88⟩,⟨Z981,(R (R Z5114 u84 84) u127 127),Z981,Z981⟩,⟨Z1898,Z6052,Z1898,Z1898⟩,⟨Z2842,Z7084,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z324 71),Z4667,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1187,(R Z5304 u120 120),Z1187,Z1187⟩,⟨(R u121 Z2115 121),Z6380,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7469 u104 104),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4805 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1391,(R Z5580 u127 127),Z1391,Z1391⟩,⟨Z2276,(R Z6745 u111 111),Z2276,Z2276⟩,⟨Z3506,(R Z7754 u104 104),Z3506,Z3506⟩⟩,⟨⟨Z782,(R (R (R (R Z4893 u12 12) u76 76) u114 114) u127 127),Z782,Z782⟩,⟨Z1712,(R Z5790 u114 114),Z1712,Z1712⟩,⟨(R u121 Z2551 121),Z6844,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3809,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z847 65),(R Z4949 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1773,(R Z5829 u120 120),Z1773,Z1773⟩,⟨Z2656,Z6887,Z2656,Z2656⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4201,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1073,(R (R Z5162 u84 84) u120 120),Z1073,Z1073⟩,⟨Z1956,Z6168,Z1956,Z1956⟩,⟨(R u121 Z2952 121),Z7175,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4742 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1239 57),Z5382,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2173,Z6492,Z2173,Z2173⟩,⟨Z3357,(R Z7583 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z631,(R (R (R Z4837 u12 12) u76 76) u127 127),Z631,Z631⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5652 u127 127),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R Z2347 u111 111),Z6779,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3947,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z911 u84 84),(R Z5048 u120 120),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1819,(R Z5863 u120 120),Z1819,Z1819⟩,⟨Z2748,Z6920,Z2748,Z2748⟩⟩,⟨⟨Z272,Z4463,Z272,Z272⟩,⟨Z1115,(R (R Z5187 u84 84) u120 120),Z1115,Z1115⟩,⟨(R u7 Z1990 7),Z6244,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,(R Z7273 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5483,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2223,Z6604,Z2223,Z2223⟩,⟨Z3415,(R Z7623 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z679,(R (R Z4857 u12 12) u76 76),Z679,Z679⟩,⟨(R u95 Z1600 95),(R (R Z5697 u114 114) u127 127),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨Z2411,(R Z6803 u111 111),Z2411,Z2411⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4023 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z961,(R Z5073 u84 84),Z961,Z961⟩,⟨(R u116 Z1858 116),Z6002,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2827,(R Z6987 u104 104),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z309 7),(R Z4543 u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1161 71),(R Z5274 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2047,Z6322,Z2047,Z2047⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7398,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z486,(R (R Z4786 u12 12) u76 76),Z486,Z486⟩,⟨Z1369,(R Z5550 u127 127),Z1369,Z1369⟩,⟨Z2253,Z6717,Z2253,Z2253⟩,⟨Z3469,(R Z7713 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4875 u12 12) u76 76) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),(R Z5765 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z6829,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,Z3694⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4120 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R (R Z5126 u84 84) u127 127),Z1023,Z1023⟩,⟨Z1903,Z6076,Z1903,Z1903⟩,⟨Z2851,Z7118,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4691 u114 114) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1195,(R Z5309 u127 127),Z1195,Z1195⟩,⟨(R u121 Z2123 121),Z6408,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7493,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4811 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1399,Z5590,Z1399,Z1399⟩,⟨Z2285,Z6751,Z2285,Z2285⟩,⟨Z3522,(R Z7767 u111 111),Z3522,Z3522⟩⟩,⟨⟨Z788,(R (R Z4899 u12 12) u76 76),Z788,Z788⟩,⟨Z1726,(R Z5795 u127 127),Z1726,Z1726⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6857,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3825,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),Z4971,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,(R Z5835 u120 120),Z1791,Z1791⟩,⟨Z2665,Z6891,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4221,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R Z5168 u84 84),Z1077,Z1077⟩,⟨Z1968,Z6184,Z1968,Z1968⟩,⟨(R u121 Z2956 121),Z7195,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4746 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1265 121),(R (R Z5407 u114 114) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2183,Z6512,Z2183,Z2183⟩,⟨Z3375,Z7589,Z3375,Z3375⟩⟩,⟨⟨Z647,(R (R Z4841 u12 12) u76 76),Z647,Z647⟩,⟨(R u95 Z1484 95),(R Z5662 u127 127),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u126 Z2384 126),Z6786,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3979 u12 12) u76 76) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z915 u114 114),(R (R Z5055 u120 120) u127 127),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1825,(R (R Z5872 u120 120) u127 127),Z1825,Z1825⟩,⟨Z2764,Z6934,Z2764,Z2764⟩⟩,⟨⟨Z292,Z4478,Z292,Z292⟩,⟨(R Z1124 u94 94),Z5194,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1996 7),Z6264,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3034 57),Z7294,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z4762 u12 12) u76 76) u84 84) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5491 u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2235,(R Z6634 u104 104),Z2235,Z2235⟩,⟨Z3425,(R Z7647 u104 104),Z3425,Z3425⟩⟩,⟨⟨Z691,(R (R Z4861 u12 12) u76 76),Z691,Z691⟩,⟨(R (R u95 Z1604 95) u127 127),(R Z5704 u127 127),(R (R u95 Z1604 95) u127 127),(R (R u95 Z1604 95) u127 127)⟩,⟨Z2422,Z6808,Z2422,Z2422⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4036 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z968 u84 84),(R (R Z5096 u84 84) u114 114),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1866 u104 104),(R Z6020 u111 111),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2831,(R Z6996 u104 104),Z2831,Z2831⟩⟩,⟨⟨(R u7 Z315 7),(R Z4567 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5279 u114 114),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2054,(R Z6340 u111 111),Z2054,Z2054⟩,⟨(R u126 Z3207 126),(R Z7418 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4791 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u95 Z1374 95),(R Z5558 u127 127),(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨(R Z2264 u12 12),Z6723,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3473,Z7742,Z3473,Z3473⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u65 Z1694 65),(R (R Z5778 u114 114) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z6834 u104 104),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4143 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,(R (R Z5132 u84 84) u114 114),Z1032,Z1032⟩,⟨Z1921,Z6100,Z1921,Z1921⟩,⟨(R (R Z2873 u120 120) u127 127),Z7130,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4715,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1205,(R Z5321 u114 114),Z1205,Z1205⟩,⟨Z2131,Z6424,Z2131,Z2131⟩,⟨Z3320,Z7523,Z3320,Z3320⟩⟩,⟨⟨Z599,(R (R Z4817 u12 12) u76 76),Z599,Z599⟩,⟨Z1409,Z5609,Z1409,Z1409⟩,⟨(R Z2293 u76 76),Z6757,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3533,(R Z7808 u104 104),Z3533,Z3533⟩⟩,⟨⟨Z800,(R (R (R Z4903 u12 12) u76 76) u127 127),Z800,Z800⟩,⟨Z1740,(R (R Z5806 u114 114) u127 127),Z1740,Z1740⟩,⟨(R Z2637 u52 52),(R Z6864 u104 104),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3782,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,(R Z4913 u84 84),Z811,Z811⟩,⟨(R Z1759 u114 114),(R Z5817 u114 114),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u116 Z2645 116),(R Z6874 u104 104),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z164,(R Z4163 u84 84),Z164,Z164⟩,⟨Z1049,(R (R Z5142 u84 84) u114 114),Z1049,Z1049⟩,⟨Z1928,Z6120,Z1928,Z1928⟩,⟨(R u64 Z2886 64),(R Z7153 u104 104),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4734 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1229 u84 84),Z5342,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6452,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3326,Z7548,Z3326,Z3326⟩⟩,⟨⟨Z612,(R (R (R Z4825 u12 12) u76 76) u127 127),Z612,Z612⟩,⟨Z1421,Z5628,Z1421,Z1421⟩,⟨(R (R Z2320 u46 46) u61 61),Z6765,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3548,(R Z7827 u111 111),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,Z5005,Z875,Z875⟩,⟨Z1808,(R Z5844 u120 120),Z1808,Z1808⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z6897,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4243 u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5174 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1974 u104 104),Z6208,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2961 121),Z7250,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),(R (R Z5416 u120 120) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,Z6544,Z2189,Z2189⟩,⟨Z3384,(R Z7594 u111 111),Z3384,Z3384⟩⟩,⟨⟨Z653,(R (R Z4847 u12 12) u76 76),Z653,Z653⟩,⟨(R u95 Z1580 95),(R Z5677 u120 120),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R u126 Z2393 126),Z6794,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3999 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,(R Z5063 u84 84),Z926,Z926⟩,⟨Z1836,Z5972,Z1836,Z1836⟩,⟨Z2771,Z6951,Z2771,Z2771⟩⟩,⟨⟨Z298,Z4499,Z298,Z298⟩,⟨(R u7 Z1132 7),(R Z5216 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6284 u111 111),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u121 Z3059 121),Z7321,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4768 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1337 u94 94),(R Z5506 u120 120),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2241 u111 111),(R Z6664 u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3443,Z7690,Z3443,Z3443⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4866 u12 12) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u95 Z1637 95),(R Z5714 u120 120),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨Z2459,Z6814,Z2459,Z2459⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4068,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z975,(R Z5110 u84 84),Z975,Z975⟩,⟨Z1894,Z6040,Z1894,Z1894⟩,⟨Z2838,(R Z7027 u104 104),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z320 71),Z4635,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,(R Z5292 u114 114),Z1182,Z1182⟩,⟨(R u57 Z2100 57),Z6364,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7450 u111 111),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4797 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u95 Z1384 95),(R Z5571 u127 127),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2271,Z6741,Z2271,Z2271⟩,⟨Z3501,Z7750,Z3501,Z3501⟩⟩,⟨⟨Z774,(R (R (R Z4888 u12 12) u76 76) u127 127),Z774,Z774⟩,⟨(R u65 Z1703 65),(R (R Z5787 u120 120) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),Z6841,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3805,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z840 65),(R (R Z4920 u84 84) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1763 u114 114),(R Z5822 u127 127),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2651,Z6884,Z2651,Z2651⟩⟩,⟨⟨(R Z190 u84 84),(R Z4175 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1067,(R (R Z5156 u84 84) u127 127),Z1067,Z1067⟩,⟨(R (R Z1948 u46 46) u54 54),Z6148,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7163 u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4739 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5360 u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2164,Z6472,Z2164,Z2164⟩,⟨Z3352,Z7578,Z3352,Z3352⟩⟩,⟨⟨Z621,(R (R Z4834 u12 12) u76 76),Z621,Z621⟩,⟨(R (R Z1441 u76 76) u84 84),Z5648,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R Z2344 u111 111),Z6772,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3895 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z885,(R Z5036 u114 114),Z885,Z885⟩,⟨Z1816,(R Z5852 u127 127),Z1816,Z1816⟩,⟨(R (R Z2741 u54 54) u61 61),Z6903,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z269,Z4431,Z269,Z269⟩,⟨Z1108,(R Z5183 u84 84),Z1108,Z1108⟩,⟨(R u7 Z1984 7),Z6232,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7256,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1282,Z5459,Z1282,Z1282⟩,⟨Z2207,(R Z6560 u111 111),Z2207,Z2207⟩,⟨Z3390,(R Z7609 u111 111),Z3390,Z3390⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4852 u12 12) u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u95 Z1585 95),(R Z5686 u127 127),(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨Z2404,Z6799,Z2404,Z2404⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4019 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z942,(R Z5069 u84 84),Z942,Z942⟩,⟨(R u116 Z1852 116),Z5988,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R Z2821 u114 114) u120 120),(R Z6968 u111 111),(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z305 7),Z4527,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),Z5239,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,Z6304,Z2041,Z2041⟩,⟨(R u116 Z3117 116),(R Z7359 u111 111),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z476,(R (R (R Z4778 u12 12) u76 76) u114 114),Z476,Z476⟩,⟨Z1341,Z5537,Z1341,Z1341⟩,⟨Z2245,(R Z6688 u104 104),Z2245,Z2245⟩,⟨Z3451,Z7696,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4872 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5758 u120 120),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2472,Z6819,Z2472,Z2472⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4108,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,(R Z5115 u84 84),Z982,Z982⟩,⟨Z1899,Z6056,Z1899,Z1899⟩,⟨Z2848,Z7085,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z325 71),(R Z4679 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1189,(R Z5306 u127 127),Z1189,Z1189⟩,⟨(R u121 Z2117 121),(R Z6392 u111 111),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7470,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z519,(R (R Z4806 u12 12) u76 76),Z519,Z519⟩,⟨Z1394,(R Z5581 u120 120),Z1394,Z1394⟩,⟨Z2279,Z6748,Z2279,Z2279⟩,⟨Z3517,(R Z7756 u111 111),Z3517,Z3517⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4895 u12 12) u76 76) u120 120),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1713,Z5792,Z1713,Z1713⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6845 u111 111),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3818,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),Z4955,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,(R Z5831 u127 127),Z1787,Z1787⟩,⟨Z2657,Z6888,Z2657,Z2657⟩⟩,⟨⟨Z194,Z4203,Z194,Z194⟩,⟨Z1074,(R (R Z5164 u84 84) u127 127),Z1074,Z1074⟩,⟨Z1957,Z6172,Z1957,Z1957⟩,⟨(R u121 Z2953 121),Z7178,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4743 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),(R Z5387 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2175,Z6496,Z2175,Z2175⟩,⟨Z3359,Z7584,Z3359,Z3359⟩⟩,⟨⟨Z635,(R (R Z4838 u12 12) u76 76),Z635,Z635⟩,⟨Z1447,Z5653,Z1447,Z1447⟩,⟨(R u126 Z2377 126),Z6780,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3974 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z912 u84 84) u114 114),(R Z5050 u127 127),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨Z1820,(R (R Z5867 u120 120) u127 127),Z1820,Z1820⟩,⟨Z2757,Z6925,Z2757,Z2757⟩⟩,⟨⟨Z287,Z4471,Z287,Z287⟩,⟨Z1118,(R (R Z5189 u84 84) u127 127),Z1118,Z1118⟩,⟨(R u7 Z1992 7),Z6248,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3031 57),Z7274,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5484,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2224,(R Z6612 u104 104),Z2224,Z2224⟩,⟨Z3417,(R (R Z7624 u104 104) u111 111),Z3417,Z3417⟩⟩,⟨⟨Z680,(R (R (R Z4858 u12 12) u76 76) u127 127),Z680,Z680⟩,⟨(R (R u95 Z1601 95) u127 127),Z5698,(R (R u95 Z1601 95) u127 127),(R (R u95 Z1601 95) u127 127)⟩,⟨Z2413,Z6805,Z2413,Z2413⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4027 u12 12) u76 76) u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z964 u84 84),(R Z5081 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1859,Z6004,Z1859,Z1859⟩,⟨Z2828,Z6993,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z311 7),Z4547,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5275,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2048,Z6324,Z2048,Z2048⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7404,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4787 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1370,Z5551,Z1370,Z1370⟩,⟨Z2254,Z6718,Z2254,Z2254⟩,⟨Z3470,Z7714,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4876 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),Z5766,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6831,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4121 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1025,(R Z5127 u84 84),Z1025,Z1025⟩,⟨Z1914,Z6080,Z1914,Z1914⟩,⟨Z2863,Z7122,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z329 71),(R Z4699 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1199,(R Z5310 u120 120),Z1199,Z1199⟩,⟨(R u121 Z2125 121),Z6410,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3317,(R Z7496 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4812 u12 12) u76 76) u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1403,(R Z5595 u120 120),Z1403,Z1403⟩,⟨Z2289,Z6753,Z2289,Z2289⟩,⟨Z3524,(R Z7798 u104 104),Z3524,Z3524⟩⟩,⟨⟨Z794,(R (R (R Z4900 u12 12) u76 76) u127 127),Z794,Z794⟩,⟨Z1729,(R Z5796 u114 114),Z1729,Z1729⟩,⟨Z2613,(R Z6858 u104 104),Z2613,Z2613⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3830,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R Z4978 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1792,(R (R Z5836 u120 120) u127 127),Z1792,Z1792⟩,⟨(R u116 Z2700 116),Z6893,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4224,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R (R Z5169 u84 84) u120 120),Z1079,Z1079⟩,⟨Z1969,Z6188,Z1969,Z1969⟩,⟨(R u121 Z2957 121),Z7216,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4747 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1268 121),(R Z5412 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2185,(R Z6516 u104 104),Z2185,Z2185⟩,⟨Z3376,Z7590,Z3376,Z3376⟩⟩,⟨⟨Z649,(R (R Z4842 u12 12) u76 76),Z649,Z649⟩,⟨(R u95 Z1485 95),(R Z5669 u120 120),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u126 Z2386 126),(R Z6788 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3982 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z916 u84 84) u114 114),(R Z5057 u84 84),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨Z1827,Z5956,Z1827,Z1827⟩,⟨Z2766,Z6939,Z2766,Z2766⟩⟩,⟨⟨Z293,Z4485,Z293,Z293⟩,⟨(R Z1126 u94 94),Z5200,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1997 7),Z6266,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3046 121),Z7300,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z436,(R (R (R Z4764 u12 12) u76 76) u84 84),Z436,Z436⟩,⟨Z1316,(R Z5493 u127 127),Z1316,Z1316⟩,⟨(R Z2236 u111 111),(R Z6636 u104 104),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3427,(R Z7649 u111 111),Z3427,Z3427⟩⟩,⟨⟨Z696,(R (R (R Z4862 u12 12) u76 76) u114 114),Z696,Z696⟩,⟨(R (R u95 Z1605 95) u127 127),(R Z5705 u120 120),(R (R u95 Z1605 95) u127 127),(R (R u95 Z1605 95) u127 127)⟩,⟨Z2423,Z6810,Z2423,Z2423⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4038 u12 12) u76 76) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,(R Z5098 u84 84),Z969,Z969⟩,⟨Z1871,Z6028,Z1871,Z1871⟩,⟨Z2832,(R Z6998 u111 111),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z316 7),Z4575,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),(R Z5284 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2055,Z6348,Z2055,Z2055⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7427,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z491,(R (R (R Z4793 u12 12) u76 76) u114 114),Z491,Z491⟩,⟨Z1375,Z5559,Z1375,Z1375⟩,⟨(R Z2267 u12 12),Z6724,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3475,(R Z7743 u104 104),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4884 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),(R Z5780 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),Z6835,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3713⟩⟩,⟨⟨⟨Z141,(R Z4146 u84 84),Z141,Z141⟩,⟨Z1038,(R (R Z5135 u84 84) u120 120),Z1038,Z1038⟩,⟨Z1922,Z6104,Z1922,Z1922⟩,⟨(R Z2874 u120 120),(R Z7132 u104 104),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4723 u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1206,(R Z5324 u120 120),Z1206,Z1206⟩,⟨Z2136,Z6428,Z2136,Z2136⟩,⟨Z3321,Z7524,Z3321,Z3321⟩⟩,⟨⟨Z602,(R (R Z4818 u12 12) u76 76),Z602,Z602⟩,⟨Z1412,(R Z5614 u120 120),Z1412,Z1412⟩,⟨Z2295,(R Z6759 u104 104),Z2295,Z2295⟩,⟨Z3534,(R (R Z7809 u104 104) u111 111),Z3534,Z3534⟩⟩,⟨⟨Z804,(R Z4904 u84 84),Z804,Z804⟩,⟨Z1743,(R Z5808 u120 120),Z1743,Z1743⟩,⟨(R u116 Z2640 116),Z6865,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3783,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R Z4914 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1760,Z5818,Z1760,Z1760⟩,⟨(R u116 Z2646 116),(R (R Z6875 u104 104) u111 111),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R Z166 u12 12),(R (R Z4167 u84 84) u114 114),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1054,(R (R Z5145 u84 84) u120 120),Z1054,Z1054⟩,⟨Z1931,Z6124,Z1931,Z1931⟩,⟨Z2888,Z7154,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4735 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5348,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6456,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3328,(R Z7557 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z615,(R (R Z4826 u12 12) u76 76),Z615,Z615⟩,⟨Z1424,(R Z5629 u120 120),Z1424,Z1424⟩,⟨Z2330,Z6766,Z2330,Z2330⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z877,Z5014,Z877,Z877⟩,⟨Z1813,(R Z5846 u127 127),Z1813,Z1813⟩,⟨(R (R u116 (R (R Z2718 u84 84) u114 114) 116) u120 120),(R Z6898 u111 111),(R (R u116 (R (R Z2718 u84 84) u114 114) 116) u120 120),(R (R u116 (R (R Z2718 u84 84) u114 114) 116) u120 120)⟩⟩,⟨⟨Z247,Z4247,Z247,Z247⟩,⟨Z1103,(R (R Z5175 u84 84) u120 120),Z1103,Z1103⟩,⟨(R Z1976 u104 104),Z6212,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2962 121),(R Z7252 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4752 u12 12) u76 76) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),Z5433,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2194,Z6548,Z2194,Z2194⟩,⟨Z3385,Z7596,Z3385,Z3385⟩⟩,⟨⟨Z654,(R (R (R Z4848 u12 12) u76 76) u127 127),Z654,Z654⟩,⟨(R u95 Z1581 95),(R Z5679 u127 127),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u126 Z2394 126),Z6795,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4002 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z938,(R Z5065 u84 84),Z938,Z938⟩,⟨Z1846,Z5976,Z1846,Z1846⟩,⟨(R u126 Z2806 126),Z6960,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4507,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1135 7),Z5227,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2035,Z6292,Z2035,Z2035⟩,⟨(R u121 Z3060 121),Z7322,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4770 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1338,(R (R Z5507 u120 120) u127 127),Z1338,Z1338⟩,⟨Z2242,Z6672,Z2242,Z2242⟩,⟨Z3445,Z7691,Z3445,Z3445⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z4867 u12 12) u76 76) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u95 Z1638 95),(R Z5719 u114 114),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨Z2461,(R Z6815 u111 111),Z2461,Z2461⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4083,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z976,(R Z5111 u84 84),Z976,Z976⟩,⟨Z1895,Z6044,Z1895,Z1895⟩,⟨Z2839,Z7055,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z321 71),(R Z4651 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1183,(R Z5295 u120 120),Z1183,Z1183⟩,⟨(R u57 Z2102 57),Z6372,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7461,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4798 u12 12) u76 76) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u95 Z1385 95),Z5577,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2273,(R Z6743 u104 104),Z2273,Z2273⟩,⟨Z3503,(R Z7751 u111 111),Z3503,Z3503⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4890 u12 12) u76 76) u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1704 65),(R Z5788 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),Z6842,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3806,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z843 65),Z4924,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1764 u114 114),(R (R Z5827 u114 114) u127 127),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2652,Z6885,Z2652,Z2652⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4176 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1070,(R Z5158 u84 84),Z1070,Z1070⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6152 u104 104),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2950 121),(R (R Z7164 u104 104) u111 111),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4740 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5362 u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2166,(R Z6476 u104 104),Z2166,Z2166⟩,⟨Z3353,Z7580,Z3353,Z3353⟩⟩,⟨⟨Z624,(R (R (R Z4835 u12 12) u76 76) u120 120),Z624,Z624⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5650 u120 120),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R Z2345 u111 111),(R Z6774 u104 104),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3903 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z895,(R (R Z5046 u114 114) u127 127),Z895,Z895⟩,⟨Z1817,(R (R Z5857 u114 114) u120 120),Z1817,Z1817⟩,⟨(R (R Z2743 u54 54) u61 61),Z6909,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z270,Z4443,Z270,Z270⟩,⟨Z1109,(R (R Z5184 u84 84) u120 120),Z1109,Z1109⟩,⟨(R u7 Z1986 7),Z6236,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7265,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,(R Z5470 u120 120),Z1288,Z1288⟩,⟨Z2217,Z6568,Z2217,Z2217⟩,⟨Z3412,(R Z7613 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4853 u12 12) u76 76) u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u95 Z1590 95),Z5689,(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨Z2407,Z6800,Z2407,Z2407⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4021 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,(R (R Z5070 u84 84) u120 120),Z943,Z943⟩,⟨Z1853,Z5992,Z1853,Z1853⟩,⟨Z2825,Z6974,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z306 7),(R Z4531 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),Z5243,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2042,Z6308,Z2042,Z2042⟩,⟨(R Z3120 u128 128),Z7370,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z483,(R (R (R Z4781 u12 12) u76 76) u120 120),Z483,Z483⟩,⟨Z1349,Z5538,Z1349,Z1349⟩,⟨Z2247,(R Z6708 u111 111),Z2247,Z2247⟩,⟨Z3456,Z7705,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4873 u12 12) u76 76) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,Z5759,Z1659,Z1659⟩,⟨(R u64 Z2474 64),Z6821,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4112 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z984,(R Z5123 u84 84),Z984,Z984⟩,⟨Z1900,Z6060,Z1900,Z1900⟩,⟨Z2849,Z7097,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4683 u114 114) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1191,(R Z5307 u120 120),Z1191,Z1191⟩,⟨(R u121 Z2119 121),Z6400,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7490,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z535,(R (R Z4809 u12 12) u76 76),Z535,Z535⟩,⟨Z1395,(R Z5583 u127 127),Z1395,Z1395⟩,⟨Z2280,Z6749,Z2280,Z2280⟩,⟨Z3519,(R Z7759 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R Z784 u12 12),(R (R (R Z4897 u12 12) u76 76) u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1723,(R Z5793 u120 120),Z1723,Z1723⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6847,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3823,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),Z4962,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,(R Z5832 u120 120),Z1788,Z1788⟩,⟨Z2658,Z6889,Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4211,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1075,(R Z5165 u84 84),Z1075,Z1075⟩,⟨Z1959,Z6176,Z1959,Z1959⟩,⟨(R u121 Z2954 121),Z7188,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4744 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1244 57),(R Z5394 u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2177,Z6504,Z2177,Z2177⟩,⟨Z3372,(R Z7585 u111 111),Z3372,Z3372⟩⟩,⟨⟨Z644,(R (R Z4839 u12 12) u76 76),Z644,Z644⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5656,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u126 Z2380 126),Z6783,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3975 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z5051 u120 120),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1822,(R Z5869 u120 120),Z1822,Z1822⟩,⟨Z2758,Z6932,Z2758,Z2758⟩⟩,⟨⟨Z288,Z4475,Z288,Z288⟩,⟨Z1121,(R (R (R Z5191 u84 84) u120 120) u127 127),Z1121,Z1121⟩,⟨(R u7 Z1993 7),Z6252,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3032 57),(R Z7283 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1312 u58 58),Z5486,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2225,Z6628,Z2225,Z2225⟩,⟨Z3422,Z7633,Z3422,Z3422⟩⟩,⟨⟨Z683,(R (R Z4859 u12 12) u76 76),Z683,Z683⟩,⟨(R (R u95 Z1602 95) u127 127),(R Z5699 u120 120),(R (R u95 Z1602 95) u127 127),(R (R u95 Z1602 95) u127 127)⟩,⟨Z2417,Z6806,Z2417,Z2417⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4034 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z966 u84 84),(R (R Z5085 u84 84) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 Z1860 116),Z6008,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2829,Z6994,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z312 7),Z4554,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1165 71),Z5277,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2052,Z6328,Z2052,Z2052⟩,⟨(R u126 Z3197 126),Z7413,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4789 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u95 Z1372 95),Z5552,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2256,Z6720,Z2256,Z2256⟩,⟨Z3471,(R Z7723 u104 104),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4879 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1689 65),(R Z5771 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z6832,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4123 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1027,(R Z5128 u84 84),Z1027,Z1027⟩,⟨Z1919,(R Z6084 u104 104),Z1919,Z1919⟩,⟨Z2864,Z7127,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z330 71),(R Z4707 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1200,(R (R Z5311 u120 120) u127 127),Z1200,Z1200⟩,⟨(R u121 Z2126 121),Z6412,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3318,Z7505,Z3318,Z3318⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4815 u12 12) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1405,(R Z5597 u127 127),Z1405,Z1405⟩,⟨(R Z2290 u76 76),Z6754,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3527,Z7799,Z3527,Z3527⟩⟩,⟨⟨Z798,(R (R (R Z4901 u12 12) u76 76) u120 120),Z798,Z798⟩,⟨Z1734,(R Z5801 u127 127),Z1734,Z1734⟩,⟨Z2632,(R Z6860 u111 111),Z2632,Z2632⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3833,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z859,Z4983,Z859,Z859⟩,⟨Z1796,(R Z5837 u127 127),Z1796,Z1796⟩,⟨(R (R u116 (R (R Z2714 u84 84) u114 114) 116) u120 120),Z6894,(R (R u116 (R (R Z2714 u84 84) u114 114) 116) u120 120),(R (R u116 (R (R Z2714 u84 84) u114 114) 116) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4231 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R Z5170 u84 84),Z1082,Z1082⟩,⟨(R Z1971 u104 104),Z6192,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2958 121),Z7217,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4748 u12 12) u76 76) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1270 121),Z5413,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2186,(R Z6524 u111 111),Z2186,Z2186⟩,⟨Z3378,Z7591,Z3378,Z3378⟩⟩,⟨⟨Z650,(R (R (R Z4843 u12 12) u76 76) u114 114),Z650,Z650⟩,⟨(R u95 Z1487 95),(R Z5671 u127 127),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u126 Z2388 126),Z6789,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3983 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,(R Z5058 u84 84),Z917,Z917⟩,⟨Z1829,Z5960,Z1829,Z1829⟩,⟨Z2767,(R Z6941 u104 104),Z2767,Z2767⟩⟩,⟨⟨Z294,Z4486,Z294,Z294⟩,⟨(R Z1127 u94 94),Z5201,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2016 71),Z6268,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3047 121),(R Z7302 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z440,(R (R (R (R Z4765 u12 12) u76 76) u84 84) u120 120),Z440,Z440⟩,⟨Z1322,Z5499,Z1322,Z1322⟩,⟨(R Z2237 u111 111),(R Z6644 u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3428,(R Z7662 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4863 u12 12) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1606,(R (R Z5706 u120 120) u127 127),Z1606,Z1606⟩,⟨Z2425,Z6811,Z2425,Z2425⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4039 u12 12) u76 76) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z971,(R (R Z5101 u84 84) u127 127),Z971,Z971⟩,⟨Z1879,Z6030,Z1879,Z1879⟩,⟨Z2834,(R Z7011 u104 104),Z2834,Z2834⟩⟩,⟨⟨(R u7 Z317 7),Z4583,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5288,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u57 Z2086 57),Z6352,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z3219 64),Z7437,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4794 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u95 Z1378 95),Z5562,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R Z2268 u12 12),Z6725,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3489,(R Z7745 u111 111),Z3489,Z3489⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z4885 u12 12) u76 76),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u65 Z1698 65),Z5784,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2512 57),(R Z6836 u111 111),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3715⟩⟩,⟨⟨⟨Z160,(R Z4147 u84 84),Z160,Z160⟩,⟨Z1044,(R (R Z5137 u84 84) u127 127),Z1044,Z1044⟩,⟨Z1923,Z6108,Z1923,Z1923⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z7134 u111 111),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z334,(R (R Z4727 u120 120) u127 127),Z334,Z334⟩,⟨Z1207,(R Z5337 u120 120),Z1207,Z1207⟩,⟨Z2145,(R Z6432 u104 104),Z2145,Z2145⟩,⟨Z3322,(R Z7526 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z605,(R (R Z4819 u12 12) u76 76),Z605,Z605⟩,⟨(R Z1415 u12 12),Z5615,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2310,Z6760,Z2310,Z2310⟩,⟨Z3545,(R Z7812 u111 111),Z3545,Z3545⟩⟩,⟨⟨(R Z805 u76 76),(R Z4905 u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1749,(R Z5811 u120 120),Z1749,Z1749⟩,⟨(R u116 Z2642 116),(R Z6866 u111 111),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3784,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R Z4917 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1761 u114 114),Z5819,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u116 Z2647 116),(R Z6877 u104 104),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4171 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1056,(R (R Z5151 u84 84) u114 114),Z1056,Z1056⟩,⟨Z1937,Z6128,Z1937,Z1937⟩,⟨(R u57 Z2945 57),(R Z7155 u111 111),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4736 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5350,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6464,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3331,Z7567,Z3331,Z3331⟩⟩,⟨⟨Z618,(R (R Z4828 u12 12) u76 76),Z618,Z618⟩,⟨Z1427,Z5630,Z1427,Z1427⟩,⟨Z2339,Z6768,Z2339,Z2339⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z879,Z5032,Z879,Z879⟩,⟨Z1814,(R Z5850 u120 120),Z1814,Z1814⟩,⟨Z2719,Z6900,Z2719,Z2719⟩⟩,⟨⟨Z267,Z4408,Z267,Z267⟩,⟨Z1105,(R (R (R Z5180 u84 84) u114 114) u120 120),Z1105,Z1105⟩,⟨Z1977,(R Z6216 u104 104),Z1977,Z1977⟩,⟨(R u121 Z2963 121),Z7253,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R Z5442 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2196,(R Z6550 u104 104),Z2196,Z2196⟩,⟨Z3386,Z7605,Z3386,Z3386⟩⟩,⟨⟨Z657,(R (R Z4849 u12 12) u76 76),Z657,Z657⟩,⟨(R u95 Z1582 95),Z5680,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2396,Z6796,Z2396,Z2396⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4011 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z940,(R Z5066 u84 84),Z940,Z940⟩,⟨(R u116 Z1847 116),Z5980,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u126 Z2807 126),Z6961,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z303 7),Z4515,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1139 7),Z5235,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2036,Z6296,Z2036,Z2036⟩,⟨Z3071,Z7354,Z3071,Z3071⟩⟩,⟨⟨(R Z466 u12 12),(R (R Z4771 u12 12) u76 76),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R Z1339 u94 94),Z5512,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2243,(R Z6674 u104 104),Z2243,Z2243⟩,⟨Z3446,(R Z7692 u104 104),Z3446,Z3446⟩⟩,⟨⟨Z705,(R (R Z4868 u12 12) u76 76),Z705,Z705⟩,⟨(R u95 Z1640 95),(R Z5732 u114 114),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u64 Z2462 64),Z6817,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3679⟩⟩,⟨⟨⟨Z87,Z4092,Z87,Z87⟩,⟨Z978,(R (R Z5112 u84 84) u120 120),Z978,Z978⟩,⟨Z1897,Z6048,Z1897,Z1897⟩,⟨Z2840,Z7069,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z322 71),Z4659,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1184,Z5303,Z1184,Z1184⟩,⟨(R u121 Z2112 121),Z6376,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7463 u104 104),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4801 u12 12) u76 76),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u95 Z1386 95),(R Z5578 u120 120),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2274,Z6744,Z2274,Z2274⟩,⟨Z3505,Z7753,Z3505,Z3505⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R (R Z4891 u12 12) u76 76) u114 114) u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1706,Z5789,Z1706,Z1706⟩,⟨(R u121 Z2550 121),(R Z6843 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3808,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z845 65),Z4929,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z5828,Z1765,Z1765⟩,⟨Z2655,Z6886,Z2655,Z2655⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4190,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1072,(R Z5161 u84 84),Z1072,Z1072⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6160 u111 111),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2951 121),Z7174,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4741 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1235,(R Z5379 u120 120),Z1235,Z1235⟩,⟨Z2171,(R Z6484 u111 111),Z2171,Z2171⟩,⟨Z3355,Z7582,Z3355,Z3355⟩⟩,⟨⟨Z625,(R (R Z4836 u12 12) u76 76),Z625,Z625⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5651 u120 120) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2346,(R Z6776 u111 111),Z2346,Z2346⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3939,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,Z5047,Z907,Z907⟩,⟨Z1818,(R (R (R Z5861 u114 114) u120 120) u127 127),Z1818,Z1818⟩,⟨(R (R Z2744 u54 54) u61 61),Z6919,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z271,(R Z4447 u114 114),Z271,Z271⟩,⟨Z1114,(R (R Z5186 u84 84) u127 127),Z1114,Z1114⟩,⟨(R u7 Z1987 7),Z6240,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7267 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1302,Z5471,Z1302,Z1302⟩,⟨Z2219,Z6602,Z2219,Z2219⟩,⟨Z3413,Z7614,Z3413,Z3413⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4856 u12 12) u76 76) u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u95 Z1591 95),(R Z5692 u127 127),(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨Z2408,(R Z6801 u104 104),Z2408,Z2408⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4022 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z958,(R (R Z5072 u84 84) u127 127),Z958,Z958⟩,⟨(R u116 Z1854 116),Z6000,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2826,(R Z6977 u104 104),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z308 7),Z4539,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1158 71),(R Z5246 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2044,Z6312,Z2044,Z2044⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7378 u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z485,(R (R (R Z4783 u12 12) u76 76) u127 127),Z485,Z485⟩,⟨(R Z1363 u31 31),(R Z5541 u127 127),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2250,Z6713,Z2250,Z2250⟩,⟨Z3458,(R Z7707 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4874 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z5760 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2493,(R Z6824 u104 104),Z2493,Z2493⟩,Z3692⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4115,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z987,(R (R Z5124 u84 84) u120 120),Z987,Z987⟩,⟨Z1902,Z6064,Z1902,Z1902⟩,⟨Z2850,Z7107,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z327 71),(R Z4687 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1194,Z5308,Z1194,Z1194⟩,⟨(R u121 Z2121 121),Z6404,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7491,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4810 u12 12) u76 76) u120 120),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1396,(R (R Z5585 u120 120) u127 127),Z1396,Z1396⟩,⟨Z2282,Z6750,Z2282,Z2282⟩,⟨Z3521,(R (R Z7760 u104 104) u111 111),Z3521,Z3521⟩⟩,⟨⟨Z787,(R (R (R Z4898 u12 12) u76 76) u120 120),Z787,Z787⟩,⟨Z1724,Z5794,Z1724,Z1724⟩,⟨(R (R Z2585 u54 54) u58 58),Z6856,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3824,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R Z4963 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1790,(R Z5834 u127 127),Z1790,Z1790⟩,⟨Z2659,Z6890,Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4215,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R Z5167 u84 84),Z1076,Z1076⟩,⟨Z1960,Z6180,Z1960,Z1960⟩,⟨(R u121 Z2955 121),Z7189,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4745 u12 12) u76 76) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),(R Z5397 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2180,Z6508,Z2180,Z2180⟩,⟨Z3373,Z7587,Z3373,Z3373⟩⟩,⟨⟨Z646,(R (R Z4840 u12 12) u76 76),Z646,Z646⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5660 u120 120),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u126 Z2382 126),Z6785,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3978 u12 12) u76 76) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z914 u84 84) u114 114),(R Z5053 u127 127),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1823,(R (R Z5870 u120 120) u127 127),Z1823,Z1823⟩,⟨Z2761,Z6933,Z2761,Z2761⟩⟩,⟨⟨Z289,Z4477,Z289,Z289⟩,⟨(R Z1123 u94 94),Z5193,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1995 7),Z6256,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),(R (R Z7284 u104 104) u111 111),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5488 u114 114),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2230,Z6632,Z2230,Z2230⟩,⟨Z3424,Z7636,Z3424,Z3424⟩⟩,⟨⟨Z689,(R (R Z4860 u12 12) u76 76),Z689,Z689⟩,⟨(R (R u95 Z1603 95) u127 127),(R Z5701 u127 127),(R (R u95 Z1603 95) u127 127),(R (R u95 Z1603 95) u127 127)⟩,⟨Z2420,Z6807,Z2420,Z2420⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4035 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z967 u84 84),(R (R Z5087 u84 84) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 Z1864 116),(R Z6012 u104 104),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2830,Z6995,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z314 7),Z4563,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),Z5278,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2053,(R Z6332 u104 104),Z2053,Z2053⟩,⟨(R u126 Z3198 126),Z7416,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4790 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u95 Z1373 95),Z5555,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2259,Z6721,Z2259,Z2259⟩,⟨Z3472,Z7741,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4880 u12 12) u76 76) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1692 65),(R Z5773 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),Z6833,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4124 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1030,(R Z5131 u84 84),Z1030,Z1030⟩,⟨Z1920,(R Z6092 u111 111),Z1920,Z1920⟩,⟨(R (R Z2872 u120 120) u127 127),Z7129,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4711 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1203,Z5319,Z1203,Z1203⟩,⟨(R u121 Z2128 121),Z6420,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3319,Z7512,Z3319,Z3319⟩⟩,⟨⟨Z545,(R (R Z4816 u12 12) u76 76),Z545,Z545⟩,⟨Z1407,Z5608,Z1407,Z1407⟩,⟨(R Z2292 u76 76),Z6756,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3530,(R Z7800 u111 111),Z3530,Z3530⟩⟩,⟨⟨Z799,(R (R (R (R Z4902 u12 12) u76 76) u120 120) u127 127),Z799,Z799⟩,⟨Z1735,(R (R Z5804 u114 114) u120 120),Z1735,Z1735⟩,⟨(R Z2635 u52 52),Z6862,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3840,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,(R Z5001 u127 127),Z864,Z864⟩,⟨Z1799,(R (R Z5840 u114 114) u120 120),Z1799,Z1799⟩,⟨(R (R u116 (R (R Z2715 u84 84) u114 114) 116) u120 120),Z6895,(R (R u116 (R (R Z2715 u84 84) u114 114) 116) u120 120),(R (R u116 (R (R Z2715 u84 84) u114 114) 116) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4239,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,(R (R Z5171 u84 84) u127 127),Z1088,Z1088⟩,⟨(R Z1972 u104 104),Z6196,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2959 121),Z7220,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4749 u12 12) u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u121 Z1271 121),(R Z5414 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2187,Z6532,Z2187,Z2187⟩,⟨Z3380,(R Z7592 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z651,(R (R Z4845 u12 12) u76 76),Z651,Z651⟩,⟨Z1490,Z5672,Z1490,Z1490⟩,⟨(R u126 Z2390 126),(R Z6790 u111 111),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3613⟩⟩,⟨⟨⟨Z35,(R (R Z3987 u12 12) u76 76),Z35,Z35⟩,⟨Z919,(R Z5059 u84 84),Z919,Z919⟩,⟨Z1831,Z5964,Z1831,Z1831⟩,⟨Z2769,Z6946,Z2769,Z2769⟩⟩,⟨⟨Z295,Z4487,Z295,Z295⟩,⟨(R Z1128 u94 94),(R Z5205 u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2019 71),Z6272,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),Z7307,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z459,(R (R (R Z4766 u12 12) u76 76) u84 84),Z459,Z459⟩,⟨Z1328,(R Z5503 u120 120),Z1328,Z1328⟩,⟨(R Z2238 u111 111),Z6652,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3430,(R Z7668 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4864 u12 12) u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1623,(R Z5707 u127 127),Z1623,Z1623⟩,⟨Z2426,Z6812,Z2426,Z2426⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4042 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z972,(R Z5107 u84 84),Z972,Z972⟩,⟨Z1888,Z6032,Z1888,Z1888⟩,⟨Z2836,(R Z7017 u104 104),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z318 71),Z4594,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R Z5289 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),Z6356,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7446,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z493,(R (R Z4795 u12 12) u76 76),Z493,Z493⟩,⟨(R u95 Z1379 95),(R Z5563 u120 120),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2269,(R Z6726 u104 104),Z2269,Z2269⟩,⟨Z3498,Z7747,Z3498,Z3498⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R (R Z4886 u12 12) u76 76) u120 120),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u65 Z1700 65),(R Z5785 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2518 57),Z6838,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3725⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4154 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1046,(R Z5138 u84 84),Z1046,Z1046⟩,⟨Z1924,Z6112,Z1924,Z1924⟩,⟨(R (R Z2876 u120 120) u127 127),Z7136,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4731 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1210,(R Z5339 u127 127),Z1210,Z1210⟩,⟨Z2151,(R Z6440 u111 111),Z2151,Z2151⟩,⟨Z3323,(R Z7541 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z606,(R (R Z4822 u12 12) u76 76),Z606,Z606⟩,⟨(R Z1417 u12 12),(R Z5616 u127 127),(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6761 u111 111),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3546,(R Z7823 u104 104),Z3546,Z3546⟩⟩,⟨⟨(R Z806 u76 76),(R Z4907 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1753,(R Z5814 u120 120),Z1753,Z1753⟩,⟨(R u116 Z2643 116),Z6868,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3778⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36608 ok36608)
