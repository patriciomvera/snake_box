import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s42108 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293455) (lf 57349) (lf 57349)) (node (lf 10625756950164884619280) (lf 1026943867054456843) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 105015911309471) (lf 1035930175722225722) (lf 105015911309471) (lf 105015911309471)) (node (lf 140752589652176) (lf 134703328510020) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 106507) (lf 3244363) (lf 106507) (lf 106507)) (node (lf 11879637157) (lf 8265060162915189489688) (lf 11879637157) (lf 11879637157)) (node (lf 127008023109831) (lf 8265096220299510841420) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642343) (lf 5903633720499123699724) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812111379) (lf 3252619) (lf 1812111379) (lf 1812111379)) (node (lf 1062944631225090188) (lf 1035922479140831276) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449747535) (lf 1103472077786349576) (lf 7449747535) (lf 7449747535)) (node (lf 132507192090799) (lf 7453223280784909303834) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 2214797333) (lf 1080962875676033076) (lf 2214797333) (lf 2214797333)) (node (lf 1098979476296204436) (lf 8043744285419708792884) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6376054855) (lf 1103475377931894816) (lf 6376054855) (lf 6376054855)) (lf 16712130791))) (node (node (node (lf 1597573) (lf 3293467) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 1117019160485757030) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 8412724206189379584058) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 5460866824533992112136) (lf 15504007331) (lf 15504007331))) (node (node (lf 918828891648401540) (lf 3227993) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416589961) (lf 8634040080386325397528) (lf 12416589961) (lf 12416589961)) (node (lf 127557309087880) (lf 8634040113371674230868) (lf 127557309087880) (lf 127557309087880)) (node (lf 1908965) (lf 8560054939110678544396) (lf 1908965) (lf 1908965))) (node (node (lf 83418980840614172431630340) (lf 83567178874891) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16040468655) (lf 8486529189186280128556) (lf 16040468655) (lf 16040468655)) (node (lf 12396644407632502292496) (lf 1103475376589717516) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 62129856913457) (lf 1044936279357980704) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 828750302635262088) (lf 1026922976333217803) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 135802505322663) (lf 9150593965840568942644) (lf 135802505322663) (lf 135802505322663)) (node (lf 5839167513) (lf 1103492970386636836) (lf 5839167513) (lf 5839167513)) (lf 2105589))) (node (node (node (lf 2483200005) (lf 3195179) (lf 2483200005) (lf 2483200005)) (node (lf 10773348927599370608644) (lf 6862999526919656341528) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 11953940565911115702276) (lf 1035944469373550656) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 9003056068993060733092) (lf 5903651732698609958920) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1695889) (lf 3391845) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 9150666008041444212760) (lf 102816082665643) (lf 102816082665643)) (node (lf 981897982156300482) (lf 9150666041026793046100) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 131407411962027) (lf 828753600833699860) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14295408773) (lf 954857688062918700) (lf 14295408773) (lf 14295408773)) (node (lf 132503030849709) (lf 8264979113515059462196) (lf 132503030849709) (lf 132503030849709)) (node (lf 16175079633) (lf 1103489670777962516) (lf 16175079633) (lf 16175079633)) (node (lf 9445818464107210014896) (lf 1071957877524906022) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10805797005) (lf 126450682822667) (lf 10805797005) (lf 10805797005)) (node (lf 16711622809) (lf 1008906378532094006) (lf 16711622809) (lf 16711622809)) (node (lf 1558297154224275482) (lf 1103478677137915946) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 2105593))) (node (node (node (lf 188423) (lf 3309887) (lf 188423) (lf 188423)) (node (lf 125906229436549) (lf 9150404799263056248856) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182341) (lf 1117012562409111616) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526599) (lf 5682263784414951669772) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288604689) (lf 3162479) (lf 3288604689) (lf 3288604689)) (node (lf 26941055131661) (lf 8264961094718503436332) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 9150666044325327929434) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676909) (lf 8781388851895389683734) (lf 15906676909) (lf 15906676909))) (node (node (lf 118208171532435) (lf 918833285130780683) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550856883) (lf 7896125296833490157620) (lf 12550856883) (lf 12550856883)) (node (lf 14430134419) (lf 1103490770423824406) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 1044949475108126800) (lf 1859795) (lf 1859795))) (node (node (lf 6375612447) (lf 1035944469373550603) (lf 6375612447) (lf 6375612447)) (node (lf 483381) (lf 8412724203990356328502) (lf 483381) (lf 483381)) (node (lf 1810645) (lf 134703329247300) (lf 1810645) (lf 1810645)) (lf 3178761)))) (node (node (node (node (lf 548869) (lf 3227925) (lf 548869) (lf 548869)) (node (lf 15100813471) (lf 1080987064931844192) (lf 15100813471) (lf 15100813471)) (node (lf 12819292335) (lf 9150503897146556252218) (lf 12819292335) (lf 12819292335)) (node (lf 140752589553824) (lf 1103496271203270726) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 1155085) (lf 3440973) (lf 1155085) (lf 1155085)) (node (lf 12416589991) (lf 7896161310237346398232) (lf 12416589991) (lf 12416589991)) (node (lf 13356277897) (lf 9150593979034708475980) (lf 13356277897) (lf 13356277897)) (node (lf 1621361844068098150) (lf 8781325796003048243212) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 12013707411) (lf 3449251) (lf 12013707411) (lf 12013707411)) (node (lf 3288719399) (lf 7896125292435443646508) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 134702523547656) (lf 6375989319) (lf 6375989319)) (node (lf 16175194319) (lf 828755800259641370) (lf 16175194319) (lf 16175194319))) (node (node (lf 84122774184073) (lf 100064618348598) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437512780695877238806) (lf 8634040095779488186420) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 65427317907527) (lf 1103490771094913056) (lf 65427317907527) (lf 65427317907527)) (lf 2023639))) (node (node (node (lf 1335443) (lf 3244321) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 1117024657037197319) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 9150611983537613340730) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 5903624711100845686792) (lf 1876069) (lf 1876069))) (node (node (lf 647185) (lf 3391835) (lf 647185) (lf 647185)) (node (lf 828759099600830600) (lf 9150566928849641881624) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99739700883462732043010058) (lf 9150566961834990714964) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2040041) (lf 8560081960708442816524) (lf 2040041) (lf 2040041))) (node (node (lf 99516071190675) (lf 1026904286984699928) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226791) (lf 9150638997438796218412) (lf 12819226791) (lf 12819226791)) (node (lf 14027448525) (lf 1103492968776024076) (lf 14027448525) (lf 14027448525)) (node (lf 1657386792662138928) (lf 8560054952304818077732) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 85232590957989897410068490) (lf 112155286831115) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361651925158) (lf 9150611980239078457396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120967253) (lf 1103512761596231716) (lf 8120967253) (lf 8120967253)) (lf 2007261))) (node (node (node (lf 10000343173) (lf 3178801) (lf 10000343173) (lf 10000343173)) (node (lf 99517413499043) (lf 7896017195049270280216) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747289283) (lf 981902372551442496) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616135) (lf 7674566185375712411656) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433759) (lf 3359079) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 7822230229749414133804) (lf 129205167038635) (lf 129205167038635)) (node (lf 1053962173398212802) (lf 8412724221582542372950) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1071986469458690218) (lf 828747003898052630) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1237015) (lf 1008900883591462956) (lf 1237015) (lf 1237015)) (node (lf 132503030833297) (lf 9150422829054728552500) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855446076609906966672) (lf 134700107284500) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 9445818463007429755056) (lf 1071957877793341482) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14832378005) (lf 136348502523968) (lf 14832378005) (lf 14832378005)) (node (lf 34638576115755) (lf 7896161326730020814902) (lf 34638576115755) (lf 34638576115755)) (node (lf 120960977617050) (lf 134701583679530) (lf 120960977617050) (lf 120960977617050)) (lf 17249018081))) (node (node (node (lf 1237127) (lf 3195205) (lf 1237127) (lf 1237127)) (node (lf 10846928735012479320070) (lf 8264979098121896673304) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027664488512300269574) (lf 1080987063388209216) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 135805726941351) (lf 6272559594774731063308) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10805715085) (lf 3342703) (lf 10805715085) (lf 10805715085)) (node (lf 26941055082509) (lf 7896044227642150830124) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 8855473106447699329120) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856929895) (lf 7453250300183650320406) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7895918115861830975622) (lf 963869282075574279) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550824083) (lf 8486421107193269551156) (lf 12550824083) (lf 12550824083)) (node (lf 1744981) (lf 1103509462121775126) (lf 1744981) (lf 1744981)) (node (lf 2040053) (lf 1071984267011932264) (lf 2040053) (lf 2040053))) (node (node (lf 4228112407) (lf 1008923973335646294) (lf 4228112407) (lf 4228112407)) (node (lf 434221) (lf 8855464076158700388406) (lf 434221) (lf 434221)) (node (lf 12913153249393756520526) (lf 16443179102) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3293449)))) (node (node (node (node (lf 548875) (lf 3227927) (lf 548875) (lf 548875)) (node (lf 15100813457) (lf 1035953265466703883) (lf 15100813457) (lf 15100813457)) (node (lf 35738356162593) (lf 8486457139288823463994) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181475939) (lf 1103496271471706186) (lf 7181475939) (lf 7181475939))) (node (node (lf 9887797121270329483274) (lf 3211601) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 15637880999) (lf 8486457120597125791768) (lf 15637880999) (lf 15637880999)) (node (lf 15638077637) (lf 8855473095452583051340) (lf 15638077637) (lf 15638077637)) (node (lf 16175145191) (lf 7453178237092054122508) (lf 16175145191) (lf 16175145191))) (node (node (lf 14161207443) (lf 3416479) (lf 14161207443) (lf 14161207443)) (node (lf 4228243499) (lf 8486457131592242069548) (lf 4228243499) (lf 4228243499)) (node (lf 14027448519) (lf 1103492968507588616) (lf 14027448519) (lf 14027448519)) (node (lf 131407411994799) (lf 7674611231267590848538) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 101715094462601) (lf 981884783385329718) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091735) (lf 8412697181293080428596) (lf 105015777091735) (lf 105015777091735)) (node (lf 135254360342726) (lf 1103509462792863776) (lf 135254360342726) (lf 135254360342726)) (lf 16577650871))) (node (node (node (lf 1089541) (lf 3227941) (lf 1089541) (lf 1089541)) (node (lf 8338730055520019054755) (lf 7822194189957278826520) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235375299) (lf 1008918473160097856) (lf 15235375299) (lf 15235375299)) (node (lf 1603336999258325028) (lf 5682272789415183171592) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 385031) (lf 3162463) (lf 385031) (lf 385031)) (node (lf 1044936280432230536) (lf 8855446045267516456984) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 129206509478091) (lf 8855446078252865290324) (lf 129206509478091) (lf 129206509478091)) (node (lf 1630363545429098570) (lf 1071957875780075532) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 117110136283283) (lf 1080947482513244184) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737416622125) (lf 8043600170231632674868) (lf 35737416622125) (lf 35737416622125)) (node (lf 16174948559) (lf 1103464382010146836) (lf 16174948559) (lf 16174948559)) (node (lf 141303419363537) (lf 828759099599880230) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12550627475) (lf 117653516058635) (lf 12550627475) (lf 12550627475)) (node (lf 9076653868811560468630) (lf 8855491096656953032756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549304248956272724) (lf 1103486373450989606) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 17249001663))) (node (node (node (lf 11074117765) (lf 3326257) (lf 11074117765) (lf 11074117765)) (node (lf 11611185285) (lf 8486313005409049673752) (lf 11611185285) (lf 11611185285)) (node (lf 15369609413) (lf 1053959967663112256) (lf 15369609413) (lf 15369609413)) (node (lf 61029808136231) (lf 828753600028393480) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187857) (lf 3228009) (lf 1187857) (lf 1187857)) (node (lf 837765199746654370) (lf 8412526040109193527340) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 42336231399437) (lf 8486529212276024311894) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177963) (lf 828750302432985110) (lf 16175177963) (lf 16175177963))) (node (node (lf 84023517438318590189256710) (lf 1080958476085461003) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691421747) (lf 981883680853590068) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 1103469879702585366) (lf 6107619411) (lf 6107619411)) (node (lf 1666396739890462770) (lf 1071957878195994672) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 120957017735316) (lf 1035940071326973963) (lf 120957017735316) (lf 120957017735316)) (node (lf 105015911211163) (lf 9150539923744552026166) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305051) (lf 1103489672657010736) (lf 15101305051) (lf 15101305051)) (lf 3195139))) (node (node (node (lf 9739988966106397196292) (lf 3162439) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745419427) (lf 1008889885857677336) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821735768159698950) (lf 1080989262411497536) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266394278) (lf 7231790286609372577804) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879456905) (lf 3457393) (lf 11879456905) (lf 11879456905)) (node (lf 95119232770189) (lf 8633913990591875072044) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 9150639028225121796196) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503521126143666995246) (lf 909828289865531414) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1253401) (lf 1008905281637974068) (lf 1253401) (lf 1253401)) (node (lf 3557072917) (lf 7896161325630509187124) (lf 3557072917) (lf 3557072917)) (node (lf 1531270608053633044) (lf 1103478676064174106) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2023543)) (node (node (lf 10805829783) (lf 1053959969609433174) (lf 10805829783) (lf 10805829783)) (node (lf 35738356211759) (lf 8855491097756464660534) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913148743045081579550) (lf 1103492972131467326) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3244301)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162395) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 1117018060974129252) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 8855401027962940342330) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 1103509466014089296) (lf 15369789635) (lf 15369789635))) (node (node (lf 11610988677) (lf 3391829) (lf 11610988677) (lf 11610988677)) (node (lf 15637815461) (lf 8043744270026546003992) (lf 15637815461) (lf 15637815461)) (node (lf 127557309087940) (lf 8043744303011894837332) (lf 127557309087940) (lf 127557309087940)) (node (lf 16175145189) (lf 828753600296828940) (lf 16175145189) (lf 16175145189))) (node (node (lf 1220629) (lf 774702707851493400) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 9150548925446248644652) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 1103512759717183496) (lf 16040714439) (lf 16040714439)) (node (lf 16040911023) (lf 828753601639006240) (lf 16040911023) (lf 16040911023))) (node (node (lf 720660063086346376) (lf 102258876825611) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015642841255) (lf 8412724202890844700724) (lf 105015642841255) (lf 105015642841255)) (node (lf 135254360244374) (lf 134702523777060) (lf 135254360244374) (lf 135254360244374)) (lf 9445854497302812360888))) (node (node (node (lf 4630585349) (lf 3260711) (lf 4630585349) (lf 4630585349)) (node (lf 10773132750418740527108) (lf 8486276976612030644248) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55531042086981) (lf 963886874261880896) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108474179749) (lf 828744803935240200) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 81605370723245044590002182) (lf 3318163) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58827831894059) (lf 9150611964845915668504) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410416439491) (lf 9150611997831264501844) (lf 120410416439491) (lf 120410416439491)) (node (lf 13355938164155175485482) (lf 828744804740546580) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 99516071190661) (lf 837764092583575563) (lf 99516071190661) (lf 99516071190661)) (node (lf 11216124826914795126800) (lf 7527109350565335220276) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027432081) (lf 1103475377126588436) (lf 14027432081) (lf 14027432081)) (node (lf 141303419314385) (lf 909828290939273254) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 120409073901723) (lf 123151745286155) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622839) (lf 9150422830154240180278) (lf 16711622839) (lf 16711622839)) (node (lf 1549304248956256280) (lf 1103496269055787046) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 140753999085758))) (node (node (node (lf 13221798021) (lf 3522871) (lf 13221798021) (lf 13221798021)) (node (lf 15369281669) (lf 819738699360550936) (lf 15369281669) (lf 15369281669)) (node (lf 15369543813) (lf 1026940568519524416) (lf 15369543813) (lf 15369543813)) (node (lf 135805726957799) (lf 1044936277747367944) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 5435957261) (lf 3391851) (lf 5435957261) (lf 5435957261)) (node (lf 1053944579064422562) (lf 9150395803058917769260) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1495237412451287052) (lf 9150621006130030886998) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175177957) (lf 8560009908611962896406) (lf 16175177957) (lf 16175177957))) (node (node (lf 118207768879251) (lf 837768490630152203) (lf 118207768879251) (lf 118207768879251)) (node (lf 12282405043) (lf 1053941275965259828) (lf 12282405043) (lf 12282405043)) (node (lf 14295916739) (lf 1103478675795738646) (lf 14295916739) (lf 14295916739)) (node (lf 2007219) (lf 108863999950918) (lf 2007219) (lf 2007219))) (node (node (lf 1302559) (lf 963886877550231636) (lf 1302559) (lf 1302559)) (node (lf 104466155389082) (lf 8855401025763917086774) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101305045) (lf 134701986332720) (lf 15101305045) (lf 15101305045)) (lf 3326211))) (node (node (node (lf 1188963496839159814) (lf 3293511) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15503581351) (lf 1080947480969347096) (lf 15503581351) (lf 15503581351)) (node (lf 14430101703) (lf 1117019159478976576) (lf 14430101703) (lf 14430101703)) (node (lf 9076870067985174806694) (lf 666609716973174796) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14027202705) (lf 3424627) (lf 14027202705) (lf 14027202705)) (node (lf 130303739076749) (lf 963864884029161516) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 1103463281693196296) (lf 1695823) (lf 1695823)) (node (lf 13503516619794991923246) (lf 7453367393773962166294) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 18143619768329) (lf 1035926879402246196) (lf 18143619768329) (lf 18143619768329)) (node (lf 101716973625493) (lf 8486457135990288580660) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098995421161226388) (lf 134700509937690) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 7986798679)) (node (node (lf 12819095703) (lf 1026940568519524363) (lf 12819095703) (lf 12819095703)) (node (lf 11732417495893935505438) (lf 963872580610555962) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332689952801) (lf 1103512763341062206) (lf 53332689952801) (lf 53332689952801)) (lf 3162383))))) (node (node (node (node (node (lf 90117) (lf 3326223) (lf 90117) (lf 90117)) (node (lf 10625756967207516225552) (lf 1035951068658057312) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12819325111) (lf 1053944574500143162) (lf 12819325111) (lf 12819325111)) (node (lf 123709823778976) (lf 1103509465208782916) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 221195) (lf 3342667) (lf 221195) (lf 221195)) (node (lf 12416508069) (lf 8412634115505134338072) (lf 12416508069) (lf 12416508069)) (node (lf 8486466157489704943750) (lf 9150539935839179931724) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642341) (lf 6051207673089068548108) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1812127763) (lf 3375481) (lf 1812127763) (lf 1812127763)) (node (lf 1062946280693858444) (lf 1053936877918748716) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5302214727) (lf 1103473177297993736) (lf 5302214727) (lf 5302214727)) (node (lf 16175194343) (lf 6272640667264605274138) (lf 16175194343) (lf 16175194343))) (node (node (lf 1677893641) (lf 1080962874132037643) (lf 1677893641) (lf 1677893641)) (node (lf 1499191) (lf 8265105214304626065460) (lf 1499191) (lf 1499191)) (node (lf 6376054807) (lf 1103478676466827296) (lf 6376054807) (lf 6376054807)) (lf 16712130775))) (node (node (node (lf 1204359) (lf 3326235) (lf 1204359) (lf 1204359)) (node (lf 12013838499) (lf 1117019159478976523) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 8486511182484352008250) (lf 13624713411) (lf 13624713411)) (node (lf 15772442819) (lf 6051162634893771505672) (lf 15772442819) (lf 15772442819))) (node (node (lf 139275) (lf 3277145) (lf 139275) (lf 139275)) (node (lf 15637881009) (lf 8855401009271242670104) (lf 15637881009) (lf 15637881009)) (node (lf 127557309071496) (lf 8855401042256591503444) (lf 127557309071496) (lf 127557309071496)) (node (lf 16712081641) (lf 8781415867995595816972) (lf 16712081641) (lf 16712081641))) (node (node (lf 10182981059645083369476) (lf 954846692946640920) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11745452199) (lf 9150611975841031946284) (lf 11745452199) (lf 11745452199)) (node (lf 12396716465226540220432) (lf 1103478675124649996) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 62129856716849) (lf 7674701306558673305632) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269787) (lf 1035930175722176523) (lf 1269787) (lf 1269787)) (node (lf 135802505322647) (lf 8486529193584326639668) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120967255) (lf 1103496268921569316) (lf 8120967255) (lf 8120967255)) (lf 2105581))) (node (node (node (lf 4630683653) (lf 3244331) (lf 4630683653) (lf 4630683653)) (node (lf 11611185315) (lf 810731500105793560) (lf 11611185315) (lf 11611185315)) (node (lf 13758931139) (lf 1053958868151468096) (lf 13758931139) (lf 13758931139)) (node (lf 9003074083391570215076) (lf 828747002958528520) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1302663) (lf 3424613) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 6862999537914772619308) (lf 129204361732267) (lf 129204361732267)) (node (lf 1053955576194228418) (lf 8265123247394833252438) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 131407411765419) (lf 891813891221798932) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14295670933) (lf 954857684640038923) (lf 14295670933) (lf 14295670933)) (node (lf 16174686383) (lf 8412553066105004310580) (lf 16174686383) (lf 16174686383)) (node (lf 15101206673) (lf 1103490770289606676) (lf 15101206673) (lf 15101206673)) (node (lf 8892402629997261095088) (lf 7453277332776530870314) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10403094669) (lf 128649974513675) (lf 10403094669) (lf 10403094669)) (node (lf 1116994424628740248) (lf 1053942375476887606) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1558295504352788506) (lf 134702523826218) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 2105585))) (node (node (node (lf 319495) (lf 3350935) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 837753097870065688) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 1026943867054456896) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143526567) (lf 5903624713299868942348) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5436088337) (lf 3244399) (lf 5436088337) (lf 5436088337)) (node (lf 24741897609229) (lf 8633895976193365557292) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 8486529217773582450784) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906480301) (lf 828753600967917590) (lf 15906480301) (lf 15906480301))) (node (node (lf 118209782145171) (lf 954862082686615559) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282388643) (lf 8043699249423435006004) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 1103492969447112726) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 1071971072872398928) (lf 1859763) (lf 1859763))) (node (node (lf 2080595991) (lf 1053958868151468043) (lf 2080595991) (lf 2080595991)) (node (lf 483373) (lf 8486511180285328752694) (lf 483373) (lf 483373)) (node (lf 1810637) (lf 134703463465030) (lf 1810637) (lf 1810637)) (lf 3211529)))) (node (node (node (node (lf 155655) (lf 3326229) (lf 155655) (lf 155655)) (node (lf 123705863954585) (lf 1117015861950873696) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819292319) (lf 7896161328929044070458) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214430625952) (lf 134703462727750) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 9887652990688889487364) (lf 3457357) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879637129) (lf 8043735262827291246616) (lf 11879637129) (lf 11879637129)) (node (lf 15638077639) (lf 8486529206778466173004) (lf 15638077639) (lf 15638077639)) (node (lf 1621361844068098148) (lf 6125012663782550487052) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 14161191059) (lf 3473785) (lf 14161191059) (lf 14161191059)) (node (lf 4228259887) (lf 8265060173910305767468) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 1103486371437723656) (lf 7449731143) (lf 7449731143)) (node (lf 16175194287) (lf 7231889373497756303386) (lf 16175194287) (lf 16175194287))) (node (node (lf 101715094462613) (lf 100059853537291) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107957927) (lf 8855401024664405458996) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232641372183) (lf 1103492970118201376) (lf 52232641372183) (lf 52232641372183)) (lf 2023607))) (node (node (node (lf 1597587) (lf 3277089) (lf 1597587) (lf 1597587)) (node (lf 15235080355) (lf 1117024658043895920) (lf 15235080355) (lf 15235080355)) (node (lf 14161600707) (lf 9150639005135377612858) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 6124985639985762959368) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 253963) (lf 3440987) (lf 253963) (lf 253963)) (node (lf 1044936280432230564) (lf 8412724187497681911832) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 99740291179273090748661770) (lf 8412724220483030745172) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 891813890684928012) (lf 1925227) (lf 1925227))) (node (node (lf 117108257235091) (lf 1026904284635267083) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452263) (lf 9150666019036560490540) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573325) (lf 1103496267310956556) (lf 123709085573325) (lf 123709085573325)) (node (lf 1657386792661942320) (lf 8560081973902582349860) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10671579283) (lf 116557292929088) (lf 10671579283) (lf 10671579283)) (node (lf 9076653869361651925142) (lf 8634112153373526245428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510256153) (lf 1103475378334548006) (lf 6510256153) (lf 6510256153)) (lf 1941725))) (node (node (node (lf 11074084997) (lf 3211569) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565667) (lf 8043591147639215128600) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 1008923970718318656) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616103) (lf 8560009900915381501960) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695903) (lf 3408231) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 7896017206044386557996) (lf 102816082649251) (lf 102816082649251)) (node (lf 1679437) (lf 8486511197877514797142) (lf 1679437) (lf 1679437)) (node (lf 1071986469458493610) (lf 6051252714582900473878) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 30238650343447) (lf 1026915279751708683) (lf 30238650343447) (lf 30238650343447)) (node (lf 16174686353) (lf 918833285130879028) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 1103509461987557396) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 909820589526040618) (lf 811091) (lf 811091))) (node (node (lf 14832377997) (lf 136347495432203) (lf 14832377997) (lf 14832377997)) (node (lf 34638576050203) (lf 8265096208204882935862) (lf 34638576050203) (lf 34638576050203)) (node (lf 120960977551514) (lf 1103509463463952426) (lf 120960977551514) (lf 120960977551514)) (lf 17248952545))) (node (node (node (lf 1368199) (lf 3227973) (lf 1368199) (lf 1368199)) (node (lf 10847144907794593103878) (lf 9150422813661565763608) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736546106338197510) (lf 1117015860944044096) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143297191) (lf 6493920523659648335884) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879456909) (lf 3375473) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292645) (lf 8264979109117012951084) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323533) (lf 9150621011627589025888) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856929871) (lf 7674638250666331865110) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7896026202252887867526) (lf 963869285364187188) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 6863008549520194945170) (lf 8633995059783214399540) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5704933445) (lf 1103512760656707606) (lf 5704933445) (lf 5704933445)) (node (lf 2007269) (lf 936853182406590526) (lf 2007269) (lf 2007269))) (node (node (lf 6375596055) (lf 1026938371845161046) (lf 6375596055) (lf 6375596055)) (node (lf 1564735) (lf 8634112154473037873206) (lf 1564735) (lf 1564735)) (node (lf 105784551419033653416149022) (lf 134705745166440) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326217)))) (node (node (node (node (lf 286739) (lf 3277079) (lf 286739) (lf 286739)) (node (lf 123705863905425) (lf 1053967664244621323) (lf 123705863905425) (lf 123705863905425)) (node (lf 4362477601) (lf 9150539925943575281722) (lf 4362477601) (lf 4362477601)) (node (lf 7181492323) (lf 1103509465611436106) (lf 7181492323) (lf 7181492323))) (node (node (lf 11611021453) (lf 3244369) (lf 11611021453) (lf 11611021453)) (node (lf 15637733513) (lf 8634031073187070640152) (lf 15637733513) (lf 15637733513)) (node (lf 14027366537) (lf 9150621000632472748108) (lf 14027366537) (lf 14027366537)) (node (lf 16712016103) (lf 693631314737446924) (lf 16712016103) (lf 16712016103))) (node (node (lf 12013756563) (lf 3383707) (lf 12013756563) (lf 12013756563)) (node (lf 7449468971) (lf 8855392013067104190508) (lf 7449468971) (lf 7449468971)) (node (lf 16040730831) (lf 1103496267042521096) (lf 16040730831) (lf 16040730831)) (node (lf 16040943823) (lf 8560054946807259938842) (lf 16040943823) (lf 16040943823))) (node (node (lf 88520954912905) (lf 1053942377423388726) (lf 88520954912905) (lf 88520954912905)) (node (lf 101717107859607) (lf 8486484157588052852788) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211594469526) (lf 1103473179177041956) (lf 118211594469526) (lf 118211594469526)) (lf 2039929))) (node (node (node (lf 872488965) (lf 3162407) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 7895981166252251250712) (lf 1351717) (lf 1351717)) (node (lf 8338874188302428700867) (lf 1026932871938015296) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603338648727093284) (lf 5903633718300100444168) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 385055) (lf 3211615) (lf 385055) (lf 385055)) (node (lf 1044936280432214152) (lf 9150593950447406153752) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 120410282221763) (lf 9150593983432754987092) (lf 120410282221763) (lf 120410282221763)) (node (lf 1630363545429098538) (lf 909804096851623948) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10268876933) (lf 1116976279532273688) (lf 10268876933) (lf 10268876933)) (node (lf 62126769446959) (lf 8264961099116549947444) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353743) (lf 1103469879568367636) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507191877809) (lf 855785095410728998) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14698111123) (lf 119855827861568) (lf 14698111123) (lf 14698111123)) (node (lf 12416639157) (lf 9150639001836842729524) (lf 12416639157) (lf 12416639157)) (node (lf 1549291054145634328) (lf 1103489671985922086) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 17248936127))) (node (node (node (lf 13221601413) (lf 3391797) (lf 13221601413) (lf 13221601413)) (node (lf 15369347237) (lf 8633886957998994522136) (lf 15369347237) (lf 15369347237)) (node (lf 13758931077) (lf 1080981565829988416) (lf 13758931077) (lf 13758931077)) (node (lf 108203214782563847118798918) (lf 6494019600652427411464) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1140957193) (lf 3309929) (lf 1140957193) (lf 1140957193)) (node (lf 1053937981860438178) (lf 8486313016404165951532) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 44535388872717) (lf 8855464093750886432854) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726117) (lf 7305631311597431685142) (lf 15906726117) (lf 15906726117))) (node (node (lf 84023517546408279848181766) (lf 1116987274648551468) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3959873587) (lf 1008905279020466228) (lf 3959873587) (lf 3959873587)) (node (lf 6107586579) (lf 1103472078725873686) (lf 6107586579) (lf 6107586579)) (node (lf 2023669) (lf 1044939579503476798) (lf 2023669) (lf 2023669))) (node (node (lf 120957017735308) (lf 1053954470104891403) (lf 120957017735308) (lf 120957017735308)) (node (lf 102816351084699) (lf 8043744286519220420662) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853205) (lf 1103490772168654896) (lf 14832853205) (lf 14832853205)) (lf 3227907))) (node (node (node (lf 9739988966106397196292) (lf 3211591) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282290339) (lf 1026904284635594776) (lf 12282290339) (lf 12282290339)) (node (lf 13893165251) (lf 1117018059967332416) (lf 13893165251) (lf 13893165251)) (node (lf 8781695141208057757862) (lf 7305577262904345001996) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14026940553) (lf 3482023) (lf 14026940553) (lf 14026940553)) (node (lf 130303739125901) (lf 8855274919476792344620) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132620) (lf 9150666049822886068324) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110620845065368920025317422) (lf 101165136855062) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 18143619768341) (lf 1008905279020367883) (lf 18143619768341) (lf 18143619768341)) (node (lf 1387137825643986964) (lf 8043735278220454035508) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 117112149942421) (lf 134702523695130) (lf 117112149942421) (lf 117112149942421)) (lf 8121147495)) (node (node (lf 12819112095) (lf 1053959967663112203) (lf 12819112095) (lf 12819112095)) (node (lf 35738356211743) (lf 9150639002936354357302) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843297) (lf 1103496270666399806) (lf 1843297) (lf 1843297)) (lf 3260685)))) (node (node (node (node (lf 1106053) (lf 3195163) (lf 1106053) (lf 1106053)) (node (lf 2885984291) (lf 1053968763756265483) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 9150548933142830039098) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 1103512764549021776) (lf 15369789603) (lf 15369789603))) (node (node (lf 13758472325) (lf 3424597) (lf 13758472325) (lf 13758472325)) (node (lf 12416491657) (lf 8265105198911463276568) (lf 12416491657) (lf 12416491657)) (node (lf 114362498449544) (lf 8265105231896812109908) (lf 114362498449544) (lf 114362498449544)) (node (lf 16175145189) (lf 828755799320117260) (lf 16175145189) (lf 16175145189))) (node (node (lf 46732801155093) (lf 810731504870522904) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702699) (lf 8412724198492798189612) (lf 11879702699) (lf 11879702699)) (node (lf 1071971074416656582) (lf 1103463281961631756) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8855513644349823500462) (lf 7674593220167616217120) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 828750302635278484) (lf 918836583665713163) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 105015642841239) (lf 8486511179185817124916) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108003719927611542) (lf 1103486373316771876) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1153058410315284664))) (node (node (node (lf 1409392645) (lf 3309863) (lf 1409392645) (lf 1409392645)) (node (lf 10773348927599370608674) (lf 8855211858086892765208) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 11953868503918561476612) (lf 981901273039798336) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 130307497435301) (lf 7305586267904576503816) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1187975) (lf 3342687) (lf 1187975) (lf 1187975)) (node (lf 90067113590792198824411146) (lf 8855473066865280729112) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206509461699) (lf 8855473099850629562452) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407546245323) (lf 8559964871516177481748) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 117108257235077) (lf 94567060209708) (lf 117108257235077) (lf 117108257235077)) (node (lf 11216124835161333678096) (lf 7822257255745224917044) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 132506252353741) (lf 1103478675661520916) (lf 132506252353741) (lf 132506252353741)) (node (lf 132506789224625) (lf 936849888703545382) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 120409073868947) (lf 125353386082368) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416622745) (lf 954863182198341686) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 134701315244070) (lf 1794139) (lf 1794139)) (lf 17181884606))) (node (node (node (lf 7231862348606289805445) (lf 3162431) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517413499013) (lf 7822239225953552613400) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377247941) (lf 1035947767908483136) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407277777095) (lf 1071957875511640072) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 2214731785) (lf 3441003) (lf 2214731785) (lf 2214731785)) (node (lf 1417261) (lf 6863008545114027376684) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 9150639020528540401750) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177933) (lf 8781370837496880168982) (lf 16175177933) (lf 16175177933))) (node (node (lf 100615985504407) (lf 98965106720820) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550840499) (lf 1080962874132135988) (lf 12550840499) (lf 12550840499)) (node (lf 14295916691) (lf 134702523662358) (lf 14295916691) (lf 14295916691)) (node (lf 2023651) (lf 1044943977549987910) (lf 2023651) (lf 2023651))) (node (node (lf 2214846491) (lf 1008922873824018516) (lf 2214846491) (lf 2214846491)) (node (lf 102816283967642) (lf 9150548930943806783542) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101305037) (lf 1103509463866605616) (lf 15101305037) (lf 15101305037)) (lf 3350935))) (node (node (node (lf 1122437) (lf 3342663) (lf 1122437) (lf 1122437)) (node (lf 15503646887) (lf 1116976278525181976) (lf 15503646887) (lf 15503646887)) (node (lf 15503843527) (lf 1117021358502264896) (lf 15503843527) (lf 15503843527)) (node (lf 1908841) (lf 8559955859918876213260) (lf 1908841) (lf 1908841))) (node (node (lf 7674638256168252833928) (lf 3473779) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 792728653582860428) (lf 981879282807078956) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465227) (lf 1103464381204840456) (lf 5436465227) (lf 5436465227)) (node (lf 132507192090855) (lf 7453376400973216923670) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 2214797335) (lf 1035926877187244043) (lf 2214797335) (lf 2214797335)) (node (lf 1098979476296319140) (lf 8634031088580233429044) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9003002017000365523092) (lf 1103509462390210586) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7986798647)) (node (node (lf 855771900802187414) (lf 1035947767908483083) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 11732417495893667069982) (lf 981886979388473402) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510223393) (lf 1103490773510832196) (lf 6510223393) (lf 6510223393)) (lf 3211535))))) (node (node (node (node (node (lf 155653) (lf 3178773) (lf 155653) (lf 155653)) (node (lf 87046201075363972919787536) (lf 1035951066443415563) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12819325103) (lf 1080966172667019322) (lf 12819325103) (lf 12819325103)) (node (lf 140752589652128) (lf 1103512763743715396) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 352267) (lf 3375437) (lf 352267) (lf 352267)) (node (lf 11208532105) (lf 8486421091800106762264) (lf 11208532105) (lf 11208532105)) (node (lf 14027382981) (lf 8265105227498765598796) (lf 14027382981) (lf 14027382981)) (node (lf 1621357445551800420) (lf 6272568601973985820684) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 10134659219) (lf 3408249) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 1080958476085624876) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 1103475376321282056) (lf 6375989323) (lf 6375989323)) (node (lf 132507192058063) (lf 828753601236353050) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2214797321) (lf 1116991672695062580) (lf 2214797321) (lf 2214797321)) (node (lf 34638307581975) (lf 8412679166894570913844) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839052823) (lf 134702523744288) (lf 5839052823) (lf 5839052823)) (lf 16712130743))) (node (node (node (lf 1335431) (lf 3178785) (lf 1335431) (lf 1335431)) (node (lf 15235063971) (lf 1080992560946429963) (lf 15235063971) (lf 15235063971)) (node (lf 14161584323) (lf 9150593969139103825978) (lf 14161584323) (lf 14161584323)) (node (lf 15772442787) (lf 6272523563778688778248) (lf 15772442787) (lf 15772442787))) (node (node (lf 253969) (lf 3342681) (lf 253969) (lf 253969)) (node (lf 15637815433) (lf 9150548914451132366872) (lf 15637815433) (lf 15637815433)) (node (lf 1663051) (lf 9150548947436481200212) (lf 1663051) (lf 1663051)) (node (lf 16712081641) (lf 828759097855049740) (lf 16712081641) (lf 16712081641))) (node (node (lf 10182981059645284720644) (lf 963853892201398296) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12819226795) (lf 8855473077860397006892) (lf 12819226795) (lf 12819226795)) (node (lf 12396716473473078771728) (lf 134702523580428) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129454063665) (lf 855771896439357472) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10404224882845061103626) (lf 1053944574500093963) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 135801968320663) (lf 8634103146174271488052) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510272537) (lf 134701181026340) (lf 6510272537) (lf 6510272537)) (lf 2105565))) (node (node (node (lf 4630814725) (lf 3260715) (lf 4630814725) (lf 4630814725)) (node (lf 12148056227) (lf 7527082313574408159256) (lf 12148056227) (lf 12148056227)) (node (lf 14295802051) (lf 1080980466318344256) (lf 14295802051) (lf 14295802051)) (node (lf 9003074085041038983332) (lf 828750301493461000) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1433735) (lf 3457381) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 810742495222071340) (lf 102815948431523) (lf 102815948431523)) (node (lf 1053962173398221003) (lf 8486484176279750525014) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 129207851638955) (lf 1044936278552674324) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 117110136283269) (lf 963864887317676076) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879686289) (lf 8486340042399976734772) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 1103492969312894996) (lf 16174948497) (lf 16174948497)) (node (lf 9445818464107209818288) (lf 8560081977201117233194) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14832328845) (lf 131950455947328) (lf 14832328845) (lf 14832328845)) (node (lf 1531963) (lf 1116992771199598646) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 1103489672254357546) (lf 120410684874907) (lf 120410684874907)) (lf 2105569))) (node (node (node (lf 581639) (lf 3473729) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 7822257240352062128152) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1035951066443415616) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 6051198665889813790732) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5436219409) (lf 3285391) (lf 5436219409) (lf 5436219409)) (node (lf 3020251149) (lf 837764092986343468) (lf 3020251149) (lf 3020251149)) (node (lf 121509793849485) (lf 8855464099248444571744) (lf 121509793849485) (lf 121509793849485)) (node (lf 8855504637150434525356) (lf 8781397859094644441110) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118209782210711) (lf 954862086109429812) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282388627) (lf 8265060178308352278580) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 1103496267982045206) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 127555697705054) (lf 1728691) (lf 1728691))) (node (node (lf 4228112411) (lf 1080980467862077524) (lf 4228112411) (lf 4228112411)) (node (lf 532533) (lf 8486529194683838267446) (lf 532533) (lf 532533)) (node (lf 53332690034775) (lf 134703731900490) (lf 53332690034775) (lf 53332690034775)) (lf 3227913)))) (node (node (node (node (lf 155659) (lf 3162391) (lf 155659) (lf 155659)) (node (lf 10805780625) (lf 1117015860944044043) (lf 10805780625) (lf 10805780625)) (node (lf 860289795624386718) (lf 8265096210403906191418) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1859683) (lf 1103509465343000646) (lf 1859683) (lf 1859683))) (node (node (lf 9887797105876965343236) (lf 3490125) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 15637815463) (lf 8265096191712208519192) (lf 15637815463) (lf 15637815463)) (node (lf 14027382921) (lf 8855464088253328293964) (lf 14027382921) (lf 14027382921)) (node (lf 15638257893) (lf 6272586616372495335436) (lf 15638257893) (lf 15638257893))) (node (node (lf 10403111059) (lf 3187075) (lf 10403111059) (lf 10403111059)) (node (lf 7449485359) (lf 7896161321232462676012) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 1103489669972656136) (lf 7449862223) (lf 7449862223)) (node (lf 16040943847) (lf 7305676349792728727578) (lf 16040943847) (lf 16040943847))) (node (node (lf 88520954929289) (lf 954863185621057590) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717107957911) (lf 9150548929844295155764) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 1103496268653133856) (lf 118211661586583) (lf 118211661586583)) (lf 16577781975))) (node (node (node (lf 1597603) (lf 3326241) (lf 1597603) (lf 1597603)) (node (lf 12013887651) (lf 6641602569237720039448) (lf 12013887651) (lf 12013887651)) (node (lf 15235342531) (lf 954875276826345536) (lf 15235342531) (lf 15235342531)) (node (lf 1603338648727339076) (lf 828743704423596040) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 385035) (lf 3473755) (lf 385035) (lf 385035)) (node (lf 1044931881714614408) (lf 8486511163792654336024) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 99740291233317385788735498) (lf 8486511196778003169364) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076604459) (lf 936849886958714892) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12147925139) (lf 1035911486239457304) (lf 12147925139) (lf 12147925139)) (node (lf 16040583343) (lf 7822239241346715402292) (lf 16040583343) (lf 16040583343)) (node (lf 132505178595533) (lf 1103509461450686476) (lf 132505178595533) (lf 132505178595533)) (node (lf 1657386792259289136) (lf 828755801064947750) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 12550660251) (lf 116553870213131) (lf 12550660251) (lf 12550660251)) (node (lf 9076626847213796245654) (lf 8855473082258443518004) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120868889) (lf 1103478676869480486) (lf 8120868889) (lf 8120868889)) (lf 140753864851676))) (node (node (node (lf 13221568645) (lf 3244337) (lf 13221568645) (lf 13221568645)) (node (lf 125906229436579) (lf 8264952076524132401176) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377182403) (lf 1026938369496236096) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273252903) (lf 6272631650169745866760) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695919) (lf 3424615) (lf 1695919) (lf 1695919)) (node (lf 129205167055019) (lf 8043591158634331406380) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535388921925) (lf 8855446079352376918102) (lf 44535388921925) (lf 44535388921925)) (node (lf 1062978719843958954) (lf 6125039690877872898070) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 47832447000599) (lf 1035922479140667403) (lf 47832447000599) (lf 47832447000599)) (node (lf 1080961229026328720) (lf 954862082686713908) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5839167571) (lf 1103512760522489876) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 8560199070791429079082) (lf 811059) (lf 811059))) (node (node (lf 14832279693) (lf 981896874993221643) (lf 14832279693) (lf 14832279693)) (node (lf 105015911276715) (lf 8486457137089800208438) (lf 105015911276715) (lf 105015911276715)) (node (lf 990912328639266970) (lf 134702523875376) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162371))) (node (node (node (lf 1630343) (lf 3260741) (lf 1630343) (lf 1630343)) (node (lf 10847144912193109417990) (lf 954846689523925016) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12027736550504384708614) (lf 1035953265466703936) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 135805189808295) (lf 828743704692031500) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14026940557) (lf 3408241) (lf 14026940557) (lf 14026940557)) (node (lf 97318390292621) (lf 8412553061706957799468) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 9150639026026098540640) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856897071) (lf 8781442895090918227990) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7896026205551489900678) (lf 963869282075574283) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1482805) (lf 8855355988668131672116) (lf 1482805) (lf 1482805)) (node (lf 5704933397) (lf 1103472078994309146) (lf 5704933397) (lf 5704933397)) (lf 2007253)) (node (node (lf 6375858207) (lf 1035945571099918422) (lf 6375858207) (lf 6375858207)) (node (lf 35738356244535) (lf 8855473083357955145782) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913153249393756454942) (lf 134706147819630) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3178765)))) (node (node (node (node (lf 548883) (lf 3293463) (lf 548883) (lf 548883)) (node (lf 1008894837821472912) (lf 1080989263955099748) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1441187619047604256) (lf 8043744288718243676218) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504023779) (lf 1103512764146368586) (lf 15504023779) (lf 15504023779))) (node (node (lf 13758505101) (lf 3260753) (lf 13758505101) (lf 13758505101)) (node (lf 12416589989) (lf 8855392002071987912728) (lf 12416589989) (lf 12416589989)) (node (lf 15637979273) (lf 9150639015030982262860) (lf 15637979273) (lf 15637979273)) (node (lf 16712016103) (lf 8781343810401557757964) (lf 16712016103) (lf 16712016103))) (node (node (lf 14161240211) (lf 9060220939) (lf 14161240211) (lf 14161240211)) (node (lf 4228243495) (lf 9150539918246993887276) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 134699301978120) (lf 13893198023) (lf 13893198023)) (node (lf 16040943791) (lf 7453277323980437848090) (lf 16040943791) (lf 16040943791))) (node (node (lf 101715631349909) (lf 1116992772206690358) (lf 101715631349909) (lf 101715631349909)) (node (lf 135802102669479) (lf 8855419039062914973748) (lf 135802102669479) (lf 135802102669479)) (node (lf 135254360342678) (lf 1103475378200330276) (lf 135254360342678) (lf 135254360342678)) (lf 206716307161192))) (node (node (node (lf 1409359877) (lf 3211559) (lf 1409359877) (lf 1409359877)) (node (lf 55528894275619) (lf 8264916047727113371672) (lf 55528894275619) (lf 55528894275619)) (node (lf 1613893) (lf 1053954470104891456) (lf 1613893) (lf 1613893)) (node (lf 130307497681093) (lf 6124994647185017716744) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 647199) (lf 3244383) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 8486529178191163850776) (lf 1400875) (lf 1400875)) (node (lf 129206375243971) (lf 8486529211176512684116) (lf 129206375243971) (lf 129206375243971)) (node (lf 1630363545428901930) (lf 5903633724897170210836) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 12147957909) (lf 810742499986800684) (lf 12147957909) (lf 12147957909)) (node (lf 62126769446957) (lf 8486322028001467220020) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101206733) (lf 1103472078591655956) (lf 15101206733) (lf 15101206733)) (node (lf 132507057856721) (lf 882806693175001126) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14698373275) (lf 119852807749643) (lf 14698373275) (lf 14698373275)) (node (lf 101717107974297) (lf 9150666023434607001652) (lf 101717107974297) (lf 101717107974297)) (node (lf 1549304248285167640) (lf 1103490771497566246) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 16577847487))) (node (node (node (lf 11074183301) (lf 3473717) (lf 11074183301) (lf 11074183301)) (node (lf 12148056197) (lf 8855247886883911794712) (lf 12148056197) (lf 12148056197)) (node (lf 15369674949) (lf 1117010363385823296) (lf 15369674949) (lf 15369674949)) (node (lf 108203214782563847118798886) (lf 909828288926007304) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 2214731789) (lf 3342697) (lf 2214731789) (lf 2214731789)) (node (lf 1053944579064430763) (lf 8633886968994110799916) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1495239061920104516) (lf 9150611998930776129622) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906726093) (lf 7674566193072293806102) (lf 15906726093) (lf 15906726093))) (node (node (lf 84023517546408279781031942) (lf 819754097288069172) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691405347) (lf 1026919677798383668) (lf 3691405347) (lf 3691405347)) (node (lf 14430150867) (lf 1103473178237517846) (lf 14430150867) (lf 14430150867)) (node (lf 2007267) (lf 891820490707484740) (lf 2007267) (lf 2007267))) (node (node (lf 120956615032972) (lf 1080976069815566412) (lf 120956615032972) (lf 120956615032972)) (node (lf 104466155454634) (lf 8265105215404137693238) (lf 104466155454634) (lf 104466155454634)) (node (lf 14832853197) (lf 1103492971191943216) (lf 14832853197) (lf 14832853197)) (lf 3252619))) (node (node (node (lf 1188959098322862084) (lf 3227975) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15503515811) (lf 1035911484024553496) (lf 15503515811) (lf 15503515811)) (node (lf 14430036163) (lf 1053968763756265536) (lf 14430036163) (lf 14430036163)) (node (lf 9076843046387410583718) (lf 7453151215494289850380) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11879587985) (lf 3359091) (lf 11879587985) (lf 11879587985)) (node (lf 97318390243469) (lf 9150422824656682041388) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 9150666053121420951658) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503521126143666798638) (lf 1044936278686892054) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 13745439023113) (lf 1026919680147488820) (lf 13745439023113) (lf 13745439023113)) (node (lf 101716973740181) (lf 8265096207105371308084) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269653364932) (lf 1103489671180615706) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8121147479)) (node (node (lf 10671579287) (lf 1080981567373705302) (lf 10671579287) (lf 10671579287)) (node (lf 34638576148527) (lf 9150666024534118629430) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510338129) (lf 134702925856830) (lf 6510338129) (lf 6510338129)) (lf 3293453)))) (node (node (node (node (lf 1204357) (lf 3244315) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 1080990363466727526) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 8486484160886587736122) (lf 5033746499) (lf 5033746499)) (node (lf 15772475619) (lf 134705744511070) (lf 15772475619) (lf 15772475619))) (node (node (lf 112711552835717) (lf 3490133) (lf 112711552835717) (lf 112711552835717)) (node (lf 15637880997) (lf 8412679151501408124952) (lf 15637880997) (lf 15637880997)) (node (lf 1044949476048404616) (lf 8412679184486756958292) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16712016101) (lf 7305676342096147333132) (lf 16712016101) (lf 16712016101))) (node (node (lf 10182836929063844724740) (lf 837753102634795032) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11879702695) (lf 8486511174787770613804) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 1103472078054785036) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 909828290536620064) (lf 1974385) (lf 1974385))) (node (node (lf 828746454143238280) (lf 954865381221548043) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 100617327796375) (lf 8634085131775761973300) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510272597) (lf 1103489671851704356) (lf 6510272597) (lf 6510272597)) (lf 1121531563521933496))) (node (node (node (lf 2483134469) (lf 3326247) (lf 2483134469) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 9150359763266782461976) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11953940561512599404548) (lf 1008922871206674496) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9003074085041039229124) (lf 8559964864919107715080) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1302673) (lf 3514795) (lf 1302673) (lf 1302673)) (node (lf 90068884478223274941366282) (lf 9150620972045170425880) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314800843) (lf 9150621005030519259220) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407546245291) (lf 8781325800401094754324) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 117110136316053) (lf 94562295316491) (lf 117110136316053) (lf 117110136316053)) (node (lf 11216124835161333661712) (lf 7896044232040197341236) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 123709085556881) (lf 134702523645972) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303419117745) (lf 101166210596902) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 981886983952621714) (lf 125351036977163) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711622837) (lf 963870381587300406) (lf 16711622837) (lf 16711622837)) (node (lf 52232909840411) (lf 1103509463195516966) (lf 52232909840411) (lf 52232909840411)) (lf 17181819070))) (node (node (node (lf 1105927) (lf 3244351) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 7896026202248525037592) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289221) (lf 1053962166686400576) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407277777063) (lf 8781541966586139164680) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3288473609) (lf 3457387) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131685) (lf 819749694476828716) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301387) (lf 9150666042126304673878) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175177901) (lf 6272631657866327261206) (lf 16175177901) (lf 16175177901))) (node (node (lf 118208171548823) (lf 98960341893131) (lf 118208171548823) (lf 118208171548823)) (node (lf 12148170915) (lf 1116991671687970868) (lf 12148170915) (lf 12148170915)) (node (lf 14698602707) (lf 1103486372377247766) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 1071965575314260038) (lf 2023635) (lf 2023635))) (node (node (lf 2214846487) (lf 1026937272333533268) (lf 2214846487) (lf 2214846487)) (node (lf 855786745484361882) (lf 8265123229802647207990) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843421) (lf 1103512762401538096) (lf 1843421) (lf 1843421)) (lf 3482023))) (node (node (node (lf 1187977) (lf 3162443) (lf 1187977) (lf 1187977)) (node (lf 127005875298467) (lf 7822338305145354944536) (lf 127005875298467) (lf 127005875298467)) (node (lf 15503909063) (lf 1117024657037197376) (lf 15503909063) (lf 15503909063)) (node (lf 62129454243941) (lf 8781316788803793485836) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1204243) (lf 3506547) (lf 1204243) (lf 1204243)) (node (lf 1062946280693907620) (lf 1008900880973955116) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436465223) (lf 1103466580228128776) (lf 5436465223) (lf 5436465223)) (node (lf 16175194347) (lf 828750302701420570) (lf 16175194347) (lf 16175194347))) (node (node (lf 1677910025) (lf 1053941277911760948) (lf 1677910025) (lf 1677910025)) (node (lf 1098979476296319124) (lf 8855392017465150701620) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1098999269653250196) (lf 1103472079396962336) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 7986667575)) (node (node (lf 1318945) (lf 1053962166686400523) (lf 1318945) (lf 1318945)) (node (lf 11732412989545260630046) (lf 1008908577555349562) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123709890896033) (lf 1103492972534120516) (lf 123709890896033) (lf 123709890896033)) (lf 3244303))))) (node (node (node (node (node (lf 286725) (lf 3195157) (lf 286725) (lf 286725)) (node (lf 10805829785) (lf 1053965465221333003) (lf 10805829785) (lf 10805829785)) (node (lf 12819325087) (lf 1116994970222854202) (lf 12819325087) (lf 12819325087)) (node (lf 1153045214430625952) (lf 1103492972668338246) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 614411) (lf 3391821) (lf 614411) (lf 614411)) (node (lf 15637733541) (lf 9150503878454858579992) (lf 15637733541) (lf 15637733541)) (node (lf 15637995717) (lf 9150548943038434689100) (lf 15637995717) (lf 15637995717)) (node (lf 1621361843598311524) (lf 6493929530858903093260) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 10403094675) (lf 3424633) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 1116987273641459756) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 1103478674856214536) (lf 7449731147) (lf 7449731147)) (node (lf 132507192058031) (lf 7453232287984164061210) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 88520954929301) (lf 1116991671687872523) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437512784544503578646) (lf 8486466143189543338036) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232641470535) (lf 1103489671583268896) (lf 52232641470535) (lf 52232641470535)) (lf 2023655))) (node (node (node (lf 1597575) (lf 3211553) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 1117021359509012586) (lf 11476983971) (lf 11476983971)) (node (lf 15235326147) (lf 8486529196882861523002) (lf 15235326147) (lf 15235326147)) (node (lf 8634112179769926238370) (lf 6493884492663606050824) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 385041) (lf 3359067) (lf 385041) (lf 385041)) (node (lf 15637880969) (lf 8265123213309972791320) (lf 15637880969) (lf 15637880969)) (node (lf 58829979623499) (lf 8265123246295321624660) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974505) (lf 7453277316283856453644) (lf 1974505) (lf 1974505))) (node (node (lf 10268876947) (lf 1008889888475185176) (lf 10268876947) (lf 10268876947)) (node (lf 16040452267) (lf 9150620983040286703660) (lf 16040452267) (lf 16040452267)) (node (lf 12396716473473078755344) (lf 1103490769752735756) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1657386792662138960) (lf 828753601907441700) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10404368998033136959498) (lf 1116994971229945914) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 7010591510958326464662) (lf 8855464075059188760628) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120885273) (lf 1103509463061299236) (lf 8120885273) (lf 8120885273)) (lf 2007277))) (node (node (node (lf 9463472261) (lf 3309867) (lf 9463472261) (lf 9463472261)) (node (lf 15369281699) (lf 7822230218754297856024) (lf 15369281699) (lf 15369281699)) (node (lf 15369543875) (lf 1117009263874179136) (lf 15369543875) (lf 15369543875)) (node (lf 1892455) (lf 7305631303900850290696) (lf 1892455) (lf 1892455))) (node (node (lf 1695879) (lf 3506533) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 7527082324569524437036) (lf 129204227498147) (lf 129204227498147)) (node (lf 1053962173263995074) (lf 9150566962934502342742) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1071986469458690250) (lf 7674755343157132083220) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 7822230218758660702340) (lf 981879282806915083) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16174686381) (lf 8855274923874838855732) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353681) (lf 1103496267847827476) (lf 132506252353681) (lf 132506252353681)) (node (lf 9445818464106941382832) (lf 1044936280029069354) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10805747853) (lf 131948912050187) (lf 10805747853) (lf 10805747853)) (node (lf 3959775259) (lf 8633995060882726027318) (lf 3959775259) (lf 3959775259)) (node (lf 120960977617098) (lf 1103490771766001706) (lf 120960977617098) (lf 120960977617098)) (lf 17249018097))) (node (node (node (lf 1122439) (lf 3178821) (lf 1122439) (lf 1122439)) (node (lf 56628540203047) (lf 7896044216647034552344) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687883331) (lf 1053965465221333056) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805726941383) (lf 6124985642184786214924) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 9731940489) (lf 3309935) (lf 9731940489) (lf 9731940489)) (node (lf 3288703013) (lf 7822257251347178405932) (lf 3288703013) (lf 3288703013)) (node (lf 130306155323589) (lf 9150612004428334268512) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 6494019608349008805910) (lf 1957999) (lf 1957999))) (node (node (lf 6715326495144419672198) (lf 954862082686615563) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12550824099) (lf 8412634130898297126964) (lf 12550824099) (lf 12550824099)) (node (lf 8043744303020015894674) (lf 134700241502230) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1108019663920054450) (lf 130854232637534) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 6375596059) (lf 1117009264881107028) (lf 6375596059) (lf 6375596059)) (node (lf 532525) (lf 8634103147273783115830) (lf 532525) (lf 532525)) (node (lf 52232909938767) (lf 134704134553680) (lf 52232909938767) (lf 52232909938767)) (lf 3260681)))) (node (node (node (node (lf 286731) (lf 3211543) (lf 286731) (lf 286731)) (node (lf 15100813465) (lf 1035953267681312868) (lf 15100813465) (lf 15100813465)) (node (lf 4362592305) (lf 8412670162993851039802) (lf 4362592305) (lf 4362592305)) (node (lf 6913040483) (lf 1103512763877933126) (lf 6913040483) (lf 6913040483))) (node (node (lf 81000834017446539126980612) (lf 3178833) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416508041) (lf 8412670144302153367576) (lf 12416508041) (lf 12416508041)) (node (lf 15637995657) (lf 9150611993433217990732) (lf 15637995657) (lf 15637995657)) (node (lf 15638257893) (lf 7305604284502109274124) (lf 15638257893) (lf 15638257893))) (node (node (lf 12013723795) (lf 3219847) (lf 12013723795) (lf 12013723795)) (node (lf 3154468903) (lf 8265096202707324796972) (lf 3154468903) (lf 3154468903)) (node (lf 14027448523) (lf 1103490769484300296) (lf 14027448523) (lf 14027448523)) (node (lf 131407411994831) (lf 7453250302382673575962) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 101715631349911) (lf 963870384875814966) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015777091751) (lf 8265123228703135580212) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116066455) (lf 134700912590880) (lf 135804116066455) (lf 135804116066455)) (lf 16577781943))) (node (node (node (lf 873787397950718084) (lf 3195173) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15235113123) (lf 774702703086764056) (lf 15235113123) (lf 15235113123)) (node (lf 14161633475) (lf 963882476215304256) (lf 14161633475) (lf 14161633475)) (node (lf 1603338648727339044) (lf 8559955857719852957704) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 647179) (lf 3490139) (lf 647179) (lf 647179)) (node (lf 1044936279761125512) (lf 8634085116382599184408) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 120410416455883) (lf 8634085149367948017748) (lf 120410416455883) (lf 120410416455883)) (node (lf 58830516477995) (lf 1044936278015803404) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14295408787) (lf 1053925884748972056) (lf 14295408787) (lf 14295408787)) (node (lf 1450033) (lf 7896026217641687826484) (lf 1450033) (lf 1450033)) (node (lf 15101206735) (lf 1103512759985618956) (lf 15101206735) (lf 15101206735)) (node (lf 132507192074449) (lf 7453250308979743342630) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14698143899) (lf 117656804573248) (lf 14698143899) (lf 14698143899)) (node (lf 9076653869361651826838) (lf 9150620987438333214772) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120967193) (lf 134702523793446) (lf 8120967193) (lf 8120967193)) (lf 17249001711))) (node (node (node (lf 10000375941) (lf 3309873) (lf 10000375941) (lf 10000375941)) (node (lf 12148121765) (lf 8412526029114077249560) (lf 12148121765) (lf 12148121765)) (node (lf 14295867589) (lf 1035945568885194816) (lf 14295867589) (lf 14295867589)) (node (lf 65428391780423) (lf 6493992579054663139336) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 927837191354318982) (lf 3178857) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167022243) (lf 8264952087519248678956) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388921869) (lf 9150593984532266614870) (lf 44535388921869) (lf 44535388921869)) (node (lf 1071985919098699946) (lf 6493974572352735019030) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 84022336846697872777953286) (lf 1053936877918584843) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466419) (lf 963869282075672628) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 1103466581167652886) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 936849889374634032) (lf 679987) (lf 679987))) (node (node (lf 87971266199692) (lf 1026932871938015243) (lf 87971266199692) (lf 87971266199692)) (node (lf 105015911276699) (lf 8634031089679745056822) (lf 105015911276699) (lf 105015911276699)) (node (lf 120410617757850) (lf 1103486374122078256) (lf 120410617757850) (lf 120410617757850)) (lf 3187075))) (node (node (node (lf 1122313) (lf 3342661) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 963853888912883736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736550504854511622) (lf 1053967664244621376) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9076870068535266394310) (lf 7010429357724455305228) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10805715081) (lf 3441009) (lf 10805715081) (lf 10805715081)) (node (lf 130304007577771) (lf 8486340038001930223660) (lf 130304007577771) (lf 130304007577771)) (node (lf 8117504253868195217548) (lf 9150666047623862812768) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 61030076833839) (lf 891813891356016662) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7896026205551422750854) (lf 981883680853491723) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3557187621) (lf 9150503893848021368884) (lf 3557187621) (lf 3557187621)) (node (lf 5704818709) (lf 1103473178505953306) (lf 5704818709) (lf 5704818709)) (lf 2007221)) (node (node (lf 10805829787) (lf 1035945568885194763) (lf 10805829787) (lf 10805829787)) (node (lf 35738356244511) (lf 9150620988537844842550) (lf 35738356244511) (lf 35738356244511)) (node (lf 12913153249393488019486) (lf 1103489673596534846) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3195149)))) (node (node (node (node (lf 548899) (lf 3326231) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 1080989262411497483) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 8265105217603160948794) (lf 1597507) (lf 1597507)) (node (lf 15772459235) (lf 134704133816400) (lf 15772459235) (lf 15772459235))) (node (node (lf 112711552868493) (lf 3342673) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879620745) (lf 9150539907251877609496) (lf 11879620745) (lf 11879620745)) (node (lf 15638077577) (lf 9150666036628746534988) (lf 15638077577) (lf 15638077577)) (node (lf 1908967) (lf 8560027917512914272268) (lf 1908967) (lf 1908967))) (node (node (lf 7748434236364146507923) (lf 126452897726475) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468967) (lf 8265105209906579554348) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 1103509461182251016) (lf 16040714443) (lf 16040714443)) (node (lf 16040911055) (lf 1044936278955327514) (lf 16040911055) (lf 16040911055))) (node (node (lf 6789122479188201341064) (lf 102263641604154) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 135802102669463) (lf 9150566944242804670516) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108003719927611542) (lf 1103478676735262756) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1153058410315284712))) (node (node (node (lf 2483101701) (lf 3227943) (lf 2483101701) (lf 2483101701)) (node (lf 55528894341157) (lf 8412490000317058220056) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505150531) (lf 1117004865827602496) (lf 55530505150531) (lf 55530505150531)) (node (lf 125909316706469) (lf 6493929528659879837704) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 647215) (lf 3277151) (lf 647215) (lf 647215)) (node (lf 58827831877675) (lf 8855464059666025971736) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314784459) (lf 8855464092651374805076) (lf 129207314784459) (lf 129207314784459)) (node (lf 1630361895557480490) (lf 6124994653782087483412) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14295441557) (lf 810742494416699403) (lf 14295441557) (lf 14295441557)) (node (lf 11215908654132681342992) (lf 837768491032854580) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16174948557) (lf 1103473178103300116) (lf 16174948557) (lf 16174948557)) (node (lf 132507057660081) (lf 891813892429758502) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 102815008776339) (lf 123154362794048) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416639129) (lf 837769590544482358) (lf 12416639129) (lf 12416639129)) (node (lf 1549304248956272664) (lf 1103492970520854566) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 17181884654))) (node (node (node (lf 13221666949) (lf 3408183) (lf 13221666949) (lf 13221666949)) (node (lf 15369412773) (lf 9150395792063801491480) (lf 15369412773) (lf 15369412773)) (node (lf 14295801989) (lf 1008926169741606976) (lf 14295801989) (lf 14295801989)) (node (lf 128108608643271) (lf 101164197330952) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 3288473613) (lf 3359083) (lf 3288473613) (lf 3288473613)) (node (lf 1053944578930204834) (lf 8855247897879028072492) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1495239061920104460) (lf 8855473100950141190230) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906726061) (lf 720658410059857942) (lf 15906726061) (lf 15906726061))) (node (node (lf 100615582834835) (lf 819754091852234763) (lf 100615582834835) (lf 100615582834835)) (node (lf 3691405331) (lf 1035926877187342388) (lf 3691405331) (lf 3691405331)) (node (lf 14698586323) (lf 1103475377260806166) (lf 14698586323) (lf 14698586323)) (node (lf 2007251) (lf 936857586492899398) (lf 2007251) (lf 2007251))) (node (node (lf 120957017686156) (lf 1117004866834595916) (lf 120957017686156) (lf 120957017686156)) (node (lf 104466155454618) (lf 8486466144289054965814) (lf 104466155454618) (lf 104466155454618)) (node (lf 1810651) (lf 1103496269726875696) (lf 1810651) (lf 1810651)) (lf 3318163))) (node (node (node (lf 1188963496369373188) (lf 3260743) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12282355879) (lf 1053925882802470936) (lf 12282355879) (lf 12282355879)) (node (lf 15503777987) (lf 1080990361923141696) (lf 15503777987) (lf 15503777987)) (node (lf 9076870068535266164902) (lf 7674512144379207122956) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14027071633) (lf 3391859) (lf 14027071633) (lf 14027071633)) (node (lf 130304007577741) (lf 954857684640202796) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898083468) (lf 1103458883646619656) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503521126143398363182) (lf 1071957876451164182) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1677910037) (lf 1026919677798285323) (lf 1677910037) (lf 1677910037)) (node (lf 99517816152213) (lf 8412670159695316156468) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653364884) (lf 1103490770692259866) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8121147447)) (node (node (lf 12819095707) (lf 1117010364392734806) (lf 12819095707) (lf 12819095707)) (node (lf 96111964126363120197550110) (lf 954865381221597242) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510338081) (lf 1103509464806129726) (lf 6510338081) (lf 6510338081)) (lf 3326221)))) (node (node (node (node (lf 1335429) (lf 3277083) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 1080990361923141643) (lf 11208532131) (lf 11208532131)) (node (lf 5570617411) (lf 9150566947541339553850) (lf 5570617411) (lf 5570617411)) (node (lf 15504007363) (lf 1103512766159634536) (lf 15504007363) (lf 15504007363))) (node (node (lf 13758734477) (lf 3178841) (lf 13758734477) (lf 13758734477)) (node (lf 15637717129) (lf 8486466127796380549144) (lf 15637717129) (lf 15637717129)) (node (lf 127556637982856) (lf 8486466160781729382484) (lf 127556637982856) (lf 127556637982856)) (node (lf 16712016101) (lf 7453250294686092181516) (lf 16712016101) (lf 16712016101))) (node (node (lf 10182981044251920580612) (lf 83571943931928) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12819243183) (lf 9150593961442522431532) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192781) (lf 1103473177566429196) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 101165807943712) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 828750302635278472) (lf 981886979388424203) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105015642742935) (lf 8855446060660679245876) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120885333) (lf 1103490771363348516) (lf 8120885333) (lf 8120885333)) (lf 1153058410180968632))) (node (node (node (lf 4630618117) (lf 3162411) (lf 4630618117) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 6715425574329711493144) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953940565910645915652) (lf 1026937269984591936) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9003074085041039229092) (lf 8781325793804024987656) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1433745) (lf 3375461) (lf 1433745) (lf 1433745)) (node (lf 90068884532267569981440010) (lf 9150638986443679940632) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314768067) (lf 9150639019429028773972) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411962059) (lf 8560009907512451268628) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 12147925125) (lf 918828887084204043) (lf 12147925125) (lf 12147925125)) (node (lf 11879702701) (lf 8043618184630142189620) (lf 11879702701) (lf 11879702701)) (node (lf 132505178579089) (lf 1103486372243030036) (lf 132505178579089) (lf 132505178579089)) (node (lf 9445818464107210014928) (lf 1044936279760633894) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10805797013) (lf 126452897726528) (lf 10805797013) (lf 10805797013)) (node (lf 136901614280857) (lf 981884780365217846) (lf 136901614280857) (lf 136901614280857)) (node (lf 1558297154224275530) (lf 1103512761730449446) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 16510730430))) (node (node (node (lf 73735) (lf 3277119) (lf 73735) (lf 73735)) (node (lf 125905692565637) (lf 8264961083723387158552) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311429) (lf 1080983764853276736) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608413863) (lf 5534689831825006821388) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5435957257) (lf 3506539) (lf 5435957257) (lf 5435957257)) (node (lf 3288703019) (lf 7896026213243641315372) (lf 3288703019) (lf 3288703019)) (node (lf 130306155323595) (lf 8486511200076538052698) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906676941) (lf 6493992586751244533782) (lf 15906676941) (lf 15906676941))) (node (node (lf 118209782161559) (lf 918833289090400308) (lf 118209782161559) (lf 118209782161559)) (node (lf 12148170899) (lf 7822338320538517733428) (lf 12148170899) (lf 12148170899)) (node (lf 14430134467) (lf 1103489670912180246) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 1044946176573243466) (lf 2023603) (lf 2023603))) (node (node (lf 4228128799) (lf 1035944471588290644) (lf 4228128799) (lf 4228128799)) (node (lf 532539) (lf 8486484158687564480566) (lf 532539) (lf 532539)) (node (lf 14832804045) (lf 134702926594110) (lf 14832804045) (lf 14832804045)) (lf 3547567))) (node (node (node (lf 1253513) (lf 3195211) (lf 1253513) (lf 1253513)) (node (lf 8486322024707295297670) (lf 7896125281440327368728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023044291) (lf 7896161338824648720460) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755045) (lf 5682272791614206427148) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1543675923) (lf 3539315) (lf 1543675923) (lf 1543675923)) (node (lf 1062946280693907596) (lf 1026915279751872556) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6376005711) (lf 1103469878763061256) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090831) (lf 7453205266386399789082) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 18143619751945) (lf 1053941275965161483) (lf 18143619751945) (lf 18143619751945)) (node (lf 1098977826827436180) (lf 9150539922645040398388) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1761367) (lf 1103473178908606496) (lf 1761367) (lf 1761367)) (lf 2040055)) (node (node (lf 10625612834976808763408) (lf 1117012563415990362) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 105015911309487) (lf 1026922976333267002) (lf 105015911309487) (lf 105015911309487)) (node (lf 141302345375905) (lf 1103496271069052996) (lf 141302345375905) (lf 141302345375905)) (lf 3260687))))))
set_option maxRecDepth 524288 in
private def p42108 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bf4430c7c30f7920ee80c88b910c12086410883a906f0c540f283cb1fca0ff441b890110b9220e43188829033243440c50d59fca0adc7dd50d38102035c174803d011543460158462a19f01ac0f8839302cd43360f880cea19700b423150c982ae045a81cd039057d1ffe392852484d7018c13540b98ffe02e2863c88f0a41431607c90c38a22033a860c519019d42fe1a180cea17b03c406750bb8e46148a85cc41103fd42de3538748a16b03b40eb50b3868a033a858c8710fc142be40d8872a15b1a5c33a48cb91ee232a855c41d2105403e80780b8a1530c3c7f250a781f2429243fc90f10fd429618d80cea147020c18a87f980be02e43fc890d0fc201d40038fe886930d2406750a18d4e1cfa808c0f9213921d605c901102a11ff605c87f90ffa243448087e110ea01cc0048468a0f302e43fc87fd121a24043f0887520f211a284fc6970cdd4276035831d019d40ce03c90330409425e0f28083212d426e11c83e5066d42661c28ff6a12f040c1c2902e881f103c19d50958a72033a849c033011d424606e85030fa9407e27d805f203d423e02f846aa11b0374284864d0fa9422e05c87f9121a223c2915089864e0b62843c05f001201ca401c803017141ee02f907aa10b017c0bc8150a1071ab425650818bf23e5a83fc7e511251f5602f87d4a0b702e42c5905aa09305e4824507d8ff202e283dc0b90ff224343f080749fd33fa41355079801201d247bc91111ee1d42835c05f20d541de3f2884ca0eb23c403c507382f241c606d906f80be01e2836c5350c1541ae01b8070a0d305e406d83091fed419e02f803900e54196208833aa0c717e42924ff780be406445c883b04d2004c0038ff6a033017c3f488152031403e807826c90bf239442f5061902220727fdc01901723fec3e848479172211a435c90110d5417e11082fea0bb041481d505b900611bc43dc86310f5208645c88208ff71fec05c4ffd879602e47fe81a49f2f02e42928f970ff14166190873ea0af40cc0ff50558fca1fc2829c103029d0aee1e582baa0a315442f285c0a09f021415d504d86060c04825c31b05b1412602f80db03ba07fc0a79047902220a2822c89710c61fda3fac84711721fd2821c22706460b627dcc47d0b3522a648888a8920f24244834801900202e244cc911113120fe41f8fb9066d410633f8f82a07f13a40504807900e243c3f1503d8a26033a81dc06903f20e440b3503981723fec4205037921a20fa81ac901106d40ce41487e592021f92818c17903fd40be03080b920220552816c841202a0ce23f7c90f0fdd3f7e7ef8338a05718bc7f7c7511fde22fa814c8352043243c420500fa01e20da805c063204120ce02980a08fb7011c02481d48faf21ec05c87db10051f3e419883b0f9e1f5c3f088792015409e3fe80b88fab02e43fc87fd0f9e1f543f088752017402c03a5025920221d2811c83b117221e2810c21d04d5407e20e846aa03b10742c58470a0370c9416c501980e200140a7501781160cdc3f79015921e212a809c50f019d403680680b89023240440850119022403e48087fca01b1ffc7d7814e909f1f5c427500b801211aa406c90d10194026030803701b605e4803c07111e302e447887e0903f239440f4fbb9f760cda7f9cff3106540160f1814ea0072434419481b921e206a800c22105b121c648688709fff02e47fec81b1ff7243c3fd4ff9820a059a409c81311ca20e27fbc14f00e23fd64068ff3921a1f827f8c90f100d3fbe48988f49fdb13842624feb8fae20ea46cc91111b13fa641d80b90fae20027f3c32505a93f9610e82689fc704340de4fe1866e3f7e05c884911e324343fc47dd8fba23c27eec7c30e061ee242cc76d089e177c2ba47df8fbe21627edc22904561d9a349c7690d261e5a7ecc15f07593f5e04a84f690a724444294fd58ede0d641be4fd395da0f7c57f4fd1844a00ba7e7c76d0aaa178409b85769f9b01fc25048f991f21d4244dc90911353f2e08a81130ecd229e453891312051a8e3b486a30f2d3f263a888ab121223e2313c0290056189a7e3c5e3012a08440e94fc5845e0c9c1694fc3864a0b427e0c32305a53e66111822107b5324e1eb83db0442324619282d2991f13f43928f988b3310a42cc4c8d8a2a10a42644c8b9916323433e86831925323664b867f1921322e6478c8d0d02322a3cfc7c90f3d3efe0038001061209ac7dec3391f7720cc7dcc90d10913ede3c485969f6b1dfc3ce485b921a216a7d9c009000a000427e858508d205447d8c8771f5f23944094fad86b60dea7d5c0c7005d089611182250ecd3ea608585669f4f1d6c3b085949f33002400084691f32148a7d2c789199d22c648688b09f47176c27b4fa18dc61eb27cfc7690f3d1e6e3b4877f0f353e7607a834c9f3714847ccc8711f2f243444745998a2a13022c9c5990eba164a7cac5ff0bfa1eb27c9c76f04ae19127c8c42309b63e3e28784c09f1b157c2b087650eae0dec126c261049a00ba7c5c6e30eae3e262f187ac9f0f0c9c16a4f85844e0b427c1c7950c5e3e0648288c1922223027bfc5db0f593df63b2875d076e09ec1d64f7b894e170a7bcc66b1edd3dde2978543019d3dd67ba8cb10b3e33327bac5a30b52328a589cc4507ce2c4a7b9c5590ab600ba7b8c3350e593dbe113832304fd3db62f285510b7d) (q (ReplayFast.packedGroup 6 0x47263c487bea38f018c43c90251fd6409c007826aa38b021c28388e0a38703a406748cb919619527d1c4c50992108c7d151c18fde21ca8dfc41d237b11ac8ddd0b100e946e6030858b121e3ec40aa43f7861610441fb51b7807246d606e8074a367187436351b181ae134401f808ea35f17740eb51ad807211ac8d5d0b100e546a619087330a261c6a8d3c10d21b146962ae85c68c131b8c27a46038c121e9430151a38822077c03851a1876e05ba8cfc1e9070a053a8cec55d0ba2171a8cdc0d9007e134c04751498da64522816c2dd043640b28ccc1f10429465e2c18154a32b1ccc1a650df8c4a437a8c9c02b0212042c24191918cc2199c3b3518f8bc21eb28c6c4830939462e18f834c885b1e2c3db442b885a10ac3b3518990f611a27fec08506223ff281cc08506220f2c81c51879fe609aa829c38520a6204c1345185870a03fc8548813029d460e0028076a30315542ba510985ee4422455c8e5115616fa8bfc7090f6d45f62f28200a2f7086483591799fe609a28bbc35906f545d627f88e0a2e701a40fc80cea2e31e248b7c7c50f7545b601984d322d701cc8b4d0550119459e3f59165912e14928b1c6d50d99458638987b6a19b185c31e473d80d24332172c2e501151cde39e87370f59457e069803300e545761899026a2b716ec0d451598bbe1eb28abc6db22ab1f0c3d651538aaa21628a8c41908d1453e37f80cea29b04140b750e583f201a4872514b89160ac28a4c6170d99451e269808ca28b0e0c2065143823a0fa404547398bf6080239ac7390e6a1eb28a0c2f90f5944fe2fd906f227b1f9c4158200a08f17dc2c18201208e05427dec3090c961c847de826aa277162c0aa51398052098a89bc12d048a00ba89ac56f023d44ce2658522a263054483081a6a21f443c206512f8d9a185c3128262a25b17ec558512b8842120a894c2e10066022a893c21d200640dc13482bf070643da892d0f7057d448e2bf91218c8e120a88fc3c5034944761128262a23700dc03a51199fd61fa483751178c720ac288ac76f0ed20f0a889c77f0f2d44462068789221f0cb43db50eb872243aa886c41908d5442e2888482a21313ac05051078dae0bf2882c1f9220704140b351018c1e3e0a87fc5410e9143f619690c0a1f714dc3a4502d860e40b415e50f9901a401287bc3c5081943d63f0906ea07f03b481f483f810a0b7410d883ea1e73fd40394427884e10943b350f183ce2382877c0731fea40123cdc7c10f3543b63e28f7ea1d740ec0b6810f07b64356206832d219f1f14862c7890f6d42ee06e8307006e0b7410d82bd211a210a7cfc7c71f3d405e18480d7007a0ba480b50ab8fde022a84bc08b211a1fc2849c179200942467f587e900e90ebe0b8906e874f0e9c3af83aea11f09b4811d02308d542363f2807480f3017c03c508580c64352819c05f206520fe183883ea02f020480b4fe980c63fa2807c063201d420e07290baa0fb021c8485069861242323e7c0650f9d40260ee9008906f018c41b42bb810a0aea832c0df0a41418e27f9062a03b0c2c8324fb5810e420a647c0872155244e28685f092230c5484b490f8a0a4072486c0e5191d24263b48fb4920301b486248ff83ba421247ec1dd20d123e627e908e91e70204849407580be01d203bc05f00ed01ce02f8072834b020c0d2426980c609a2047c081011d0af604282bc834f020c0d341a9810606a2236c06508d911ae032846a8117020404544ab810e12aa234c06508d111c6032847088df0194237426f80c609ba136c06304d90556030815482a301840a8415380c2054a0a7c061029d12a604384a8811b0204046409181020242474c51f09a90afe04282be895b021c25648e7831e433a472c90911f1233648488cc9187242446148879222221a3e9c9010fa5234648088d0914324044504831920220c2404c90110112386486907c8f9b24343e648bd921a238243ec90d10f922be45e88ae913b22f444e488d917a223246ec8f311b9222e479888a918b23cc46247d992261f6246bc91311ad232648988c890c7218c47448d590c6235245dc8631175229643188a4912f218c44b486f90c621ba45cc8b911cd234e45c88d2916f239445b48a391ca228a415c8e510551f4648787d090d3243c434482f921e20ba3a8c8ff0ea123ee47e875091eb23ec3a847d991ea1d4200cc7d900311f4e3e980188fa31f4400c47cd8f9a0062038c0db00be01c2854c06321514016081806120091a4e3c086928d471f1c351479f8ed21e7a31fc76b0c7d0dfe3b7837e9ef301ac7bc427f80d609fa3cbc7690f2d15de3b6857682cf01a40b3416d80d205b20b7c06902dd05ae034816a82d301a40b4463d8ed618f2322c76b0c8919063b586408c871dac321457d8eda15f22bcc76d0af115d63b685748af71db42bd437d8ede0df21c0c76f07010dee3b7837a8f331da43cc479d8ed21e7282ec18b20b93eb63b78fac9edf01ac7b750e98d2e19c2873c7c50f594396196903c907f20fc15e50e380d207c40c7816680e3415c0384ff983e201a40c38ff8a1c3061410050338bf640ca86fc623005d43762fb8204a1b713ac7ca50d980d207c40c68166a1af1b8c17e501586160384208833690834054420505383ca018c1c2905280f3037403c448380da120a42ec81110b9406636b82fe9fcb) (ReplayFast.packedGroup 6 0x4b9e308862ca5cb1e442ca52e38bba181a1dac3b51fa94b860f99258a597185496552df8f221642908c61124221ac296ec35f02620dfa96dc611117e235c35852d98dd2184c35852d78dc6027c17f52d5888e116401750d1803a4342969c8c311dd4b4612782faa59f093c1c052cd88aa127a8c3d18700e94b2e346863c9fbb1e1c7ee52c9894e3db2279c5e309e54b1e03f869708fa127a962c78d1f714b0e28392c18dee22e440052bf846e3e0a95ec6110c5d4aee3b1837ea573129c35852b7894e16fa95ac4a70d6d4ace2ab85cca5631eac0e952af8a3a1282956c033237f140c8df52ab806601cc82a88f2a5531bf43a252a79fea053a952c22d045e1d9a951c085060e2002950c0f90a914a7e283841d0ca211c294ec10310e94a6e26184c90baa487a94cc0870a0a238294bc31503da409a94ac21904714a4e09c8380a52317d42f7528f81d60bb4050528d81ea492a945c31b05d60884168525b83e6496a944cc7d07ce2caa943c6111f0517062a785c0a5071a0c3198f819f021e5293acb15248b0f9c62350d5a4ea0f0c92281f3042a07cc86a85dd250614bc942c7c50c014a0e93981f324b20f6c0df81b106fe438c12a82450b2611d4017527380d249ca940c55d134518c63088630a4ff133c2668e70a3af475c359527d8e5249ee3ee890aa48b1d7c1ad9244a4f3183c3098be6947f0f9451f527583e649d28d5d1ab08d149de0be8e5ea4eb08543e4925ea4e701b42c9527181ee03a473b526f89fa46ec237525f8f06497a936c2dd209d49ae356902ca4d300cc267808ca4cf16f425452658f82497a931c055028d4986335827ea48b07cc2069245017e085292fc6a90f2d49760f181030349496e18f840ca157034c01990aaa26b010c89a5259864a033a92bc6d50d9149563f38072a4a700d406f8072a4a315bc2d948078ade201c039524f81fe040c7304807900e047a275c4eb01421b742a45167a2ce01ca926c7d10fc5492e0f980cea15701cc85587e2a49300d4039487580c221d2830c1e3034a41840a8524780b200ba922c40d065a490e3e287b6a483187c91fc78f0ecd210618383371082413a91ec30704360b7415e523b8a16192423552398e460cea91bc1f5021a05ba91ac1f707a20c94206523387a23f0a918c2f7245f03ac05042f985f2071c1bf522d8bc6027c0eb522b8c1e18ba815c60f205548a609a837ca44f093c1bd5225826a0eec1be522387ca3002910c5d90ae9487e2ae85c8a43b113c2be521b8ec218f290cc55710b1485e2ab8574a42b1b443d6521381da1522908c62d1186236a907c7c70f59483636c8748a41703b405052098ba6155c2bb44d988721362903c25d06fd481634c863ca4070d6c1bf52018baa027c8ffc1b503a947f63c8859aa3ef1e441d551ed88aa15f28f3c7cb0f59477603f81a0a3ab1f2c2a0860a9d2715542bb4a238ede1eb2502c2c907b5278630b86c69383175c4d1c1b50b9125ee03f84a2929b21a4448434993820f7c4d183e512f60d6c1f3894d0692093c1bf434986921f1450289c107ca25ec3e08a23028616a44f04e7f886a18b24fdc1410af527be30d8619005d245e2ab85c691171d742e343499116479c48b88ad11ba47721a0c3410691222e44585dd140927463a987ac922f020c04391ed0a96245c2e189fa922f27444458a0523da1d743db86fd0e121c2c3dd91d5122e020c04085630aba159424189ef23ee172c261853b0c0e07cc8e180cf1d263a3c109858b02d239fa8fbc75d0f6e1eec0fb91faa3db020c04391f713c2472c4fd89d1111628148ea89170b9206bc8fd87b70ea647b28fdc70b0e12033c8fa85470c0d47e638580cea3ef1db48f651f58422082406751ed93a2222c50291d50f5a47b436e89fb129a17241f181b5134547ce0a1837ea3e304dc2bb4a1f865a1c6a4e8c88b140a47548f689fb13a2172c2e3875d0f761edc1968a1f03ee0cb44458a05122e021c04080850e26033c8f386bd1d3e03b48e1860693a327444f091f323e21edc35d91e6a3e747cc28b871b065a47c43dd51f38f6e47c63c4877f13de167c51151ef84ae0dea50fc71b1423144c30049d19116281450f876d0aae171c8f787710efe288c5088795120a221c8f891f313a128463418a1108aa15d28f9c88b140a1eb426f8600a3e3021c04084d70a3a18028f7c5570b8e1db43dd87b7065a145c38d86bb0f5947b64458a0523aa020c04391cb0b8627842a5855113de1e242c8860123cb12142ba51d58106021c2e885d913f6472c4f04a1b85921b22445d1d523ce020c043888b11be22bc2eb89fb239617844f0488b9116286c8ea8087010a1adc8ed860d142227041f383e5129a25ec12e91e50c7e1a6450f51eb8c2e18fa445c88b23aa479a8f4c2c907a9479e3d6876f12f60f944e0488ba3aa020c04380810bc2175c2f191e513c227ec4e88a1f23961bf4456888b09ae136428e84390e7e1a6450851e58106021c2f085d70bc627844fd89d12396477c8f1c88b115947661ad83d4a3ab475450f86dd23b1478611082d2a3ab47548ee51df810e02048e951dda3ba284437091d8a3bb476c50d86d723b1476e0438085239d4756043808111be22348ea86e323b325341f389c0a3af241c46d51d593a2474e28f84d6a3a3151c06751cf8c221ada8e6c37d00aa0dea8e5c54f0b85))) (q (ReplayFast.packedGroup 6 0x1ad44bf84cb13064ff474593ef09893a2e04180811f82268c06685170a2a0b4c16a802d045e131c0da85c91d163a54747875d27f1268e26284c3005a10bc4d182d6a817389474d82a1054e1d0aa04c01f0042501e16980cd098550163d587a30f6e1ef43ae83d10b913d2e32887ce85ef1ad44c1940527ee0bdc9f84f43836a172a17bc97f014602bc05680870102021416d86e10dba0bdc1798a171e963d0c26bd1db11be0ce4446885109ae225c2fa8524a80b1ad44c1897f0996501406084c501264fec9f7540592fe132c9fe80a1003e008426384c3019a0b4c9f7d3ef28071eaca00c1b527ff17243b283daa7fb1b741f289c6a7ef0fa49fb53fb817e0304169802d09854fe6328867906914fde51286dd129d260e4c186b4a7eb0f949f9c3e11331260e4c186d727e30f941f4893c9307260c1f289c2a7df0f841f48938a7db1d7c1ea53eba7d6252c369894ea7d71b8436b8a1293070f941f489830dc224f29f4c9070f29260e1f2897f010e020404289830d6e237c44691df09ae14749f589b8a7cf06d49df53e18582033a4c1c611137925461f4895092ff0fa44bf86e307ca26a24bfc3e5127925ce1b083a88f031a5448446b5a7c2260c35a93e912ee25cc4b086e30daa24dc4bf91db0c22236c3c093ee92e725cc9f4897727c2260c35a80870102135c44288d727cd25ce9f4897727c2260c9f889610a3e4fb44b953f18d6a4f844c187250dc61b5449b897f23b6184446d93ef85ce230c31753ed8a3a4fae3d587a30c014f9e8ed897f0dae24dc19a895ca7cb4b7c7fc46b58d6a260c9f0c6dd27c91ad63d18087010a4f9c4bf93e106924fac9f686b4a7d74f841a493eb0f462364476872927db1b9c97653e1a7d64f9c4bf80870dd24f8496c53eb8f0225dc9f4c6e127c91e0633d87a30cfa1a0c1a489870f021e5a9f3c6d727cb24dc1f3895ca7c715d43ae8796a7c3236447687288ffb1ff4001801123554f7e3b18674a7bb185c369863ea7b705fc01a91a2a7b30d6c1eb53d7883211b28a6c16d229a06829eac2dd20294f4e28b83270d861c6a3e7d1bd0f9d1d1e10e8746a7a31e242ae8590a79f0f841ef8a42984f1a0c3408c26a79b10e431853cb8bb215da9e4c0f901ea180a9e3c0eb05ea0d329e2c3db05d6324a9e1c5fb0a494f0610c831504d14efe2ab85c8a77b1d9c21393bb8c4200ba9dcc41b099a12a29dbc6c325353f061138fc0887b0114315843ca76b10b420653b3821a40ea9d8c6d50c4612d436353af8bba4eb63e59362a63f0084211930506b24c7a9d5d3ab187a167c63553ab8b3a168c62353a9843e09fa9d3c2c905f93e5e18580e50e4a3e5a9d2c82f10692536269803f01b213f420c894d22a221cc8128869112610ec2d58520929b134c01f80d90b42169421d894d0a414e8e2d085a50b4e32ca978c7730c1e4bc43ca53a1a742276c2d189d8a74316a42cf89e8a6431944990539f8f921eb29cec5e303ad4e6e2ef857aa7331b7c3b590eca72f1bec33953958f861eda951d04f108e4a8a9c9c38324694e462b38766a71f07ac9c6c58b02a14e2e174821906124e2c3f88831206a4a54134836d07060f0a9c5c2e901154e261f38338a70f07a49aa537583ba036c9ba538581aa02329c1d27313ed4e062f08e92a6ff00ec08f537d89a202329bdc7610af5280e3818a02a6f3193418480e1238e11c4008801726514dde1c288fca6eb05e489ed13d00e54dce3f08072a6e30ba4047536f8bd622ec40b536d843209a29b5c06d00d24d629b4c9af07ca25aa9b3c21d1fd1402e187900aa6cb20bc42553638dba1eb29b0c02300361dbc3b68146a6671e2c999535fa27a41aa9aec877204a3ebc813800d02a14d6e30a863ea6b31d843ad8596a6af1dbc7c45355862a426233bc78d267d19ce33b875b0ce54d4e0088470a6a31cd439b82b0a69f20340a7534d8dc6027c27b534b84324ca2381c7870e054a760f1929ca6931e2499f524da49a01ca9a3c3b9121146f600b800723794d162658462a6871b6431e53418ca238fa8e0d1c1011946b637087ac9d6f10648d64e35a0ee0ce2715c06b00d2019c7158e3503063ada715c06b00ce05f40bb8e2aa67f01b403485550b2d49963bf9264a67b05ec71c533b84de204c0aa533992ca0f944d5533784660cbc156470380da01ac3818676a66b175c3d6533380d601a4201836107614cc6035806906b20eb2997c06d00d64cb630a8674a10f1f9c43b908708d14cae36186c50cdd0fde0ef83f6a6530c247f447cf8f9e09aa993c7610eca08c2992c2d906c20f5a991c21926430c5c135531f828e4c762f08574a63711ac05b826aa6331484846d08d11254c5e0108027005a3dcc2bc517f8f8645fa98ac70f0c3a19ba989c4e32623108c260530f8f161ee2986cf8901414c2e2de81a887fb07b418c83fca613078c0818154a60f01840f58800a60b157c981c4310ecd4c060c381688e8f0c3c13747438e861e8c3a34bd98bba2f6497fd171219e0cb43e2860503e64bf630092731eed4bee0e991af020e06f28f2c5170d7e10c42614c198f8a18042aa91e50b212f663ba877717b2314c97a840307be306297cc53d25ef47d497152f58ee245ba456c8dd11594bce03480cea5e32414460862ca5df1c0c976c7870f6d4bae2aa92e98f221d9a885c49f2216128a3a6c74d06e5) (q (ReplayFast.packedGroup 6 0x139659f83df16a1112e25984e519c614b4a0c8907056a12949fc845f28c6112ca0983e5187e4fa45dd541387ca3112671c52d2832241c1608c8d056a12949fc9463089651fca0991cf29024b6435b860d0b3e16a46648ce3213f1e2484f54818b523392a3fc3e50b52315aa3ec3e518b151ee1f28c5e8a5b51ec483852d28d951eea3d876b21da112aa3dd419120e0b0415a84a50a5a5194a0986b70c2251d61f28c72a8e30f9463e437386a20dcaa0cc9072882241ca3a93f928c616a4a0c444b858a027c2258027804e51c2a3ad475120d4e7e3b4939ea8f31d8433754778abe00baa3ac52d07ca31eaa37c3e5187d51b61f28c46a8cb0f94630544f868e0c0a483c2c5120e1dac160809f056a14b4a3690ed289e2594225c44b1f0a143c2648431282d513e252946f0ed643b4a328c8d28261adc3068613289e2ebca39c5a9173551965b98b970b522e3aa21c8d711d5504e2a7809f0bc6129446d88df113622bc8e581a303aa04642b884351f0a143c264802700560084a324907a826323415a84a50a5a510c9fc845f28e6518c4838b7716fa2dfc9f48b2c920f51d448385a91731241e30886b711b6241c2d48b9f16661a0c3bb8794a8eb153c04f85e31752184435b88db11be226c45791cb034607540e981191ff215c421a85931f0a4e9c29a8ba0a8e72e445cb8b9516624fa630886830eee4fa435b53f98582027c2f1851727a613243c3802700560084217843108463e14a3283d307a21d9c3d093f8a8cb07540e9814701ee512610380cea887504c2968b7b1766510c2d49464a887323428b93d309921e1c2179448a827027c2f19413287650bc1e884c9288607540e9802b004208340a35471818e1322463c4310991117e20188c68897178c225845f099200bc06080cb036207540e98127042951be3b590ed16f62ecc2d48b9ca8db178c3b587ad0f864b2c9e9546b81ee074aa34c7c525d9519e29b8f84a8cb2e74a31c7c521da1d4c3db54618a3a1c9a463c78b0f7d227644e88c6a8bf145c1939454a8bb1e1c33c545b8862108c31e5459845e088431f54578efe1f049fb87b7064a145ca2ac2d9005a1322a29c15f0b2551463b0875b0b214b2e22892caa89b1854a264fc99eda0d443098fc8a89f1e1ca26c68f0cdd512e3418728a893167c2c88b88a88f24143ca53e9a7d2236aa22d3050991510e264802724b151061f28c42a837236447687268a5b1da43bf87c10f6e145c264842f0862506a272c52d09c950fe0178369287b15843b354398efe45fa296c5170a5a0d1ca1c543ba2fe1f0c4e854398d4e1d0a272c34709c9506e3bf943889cb12cc27282f1283550e63b383cd0f75139625984c9004e0c0c27282c1012e033ca17c4072825422e072908aa41f1f1c352920f09ba1d22a0dc4c9084614dca0d520f8ed2483aa0dc4f70f4a42da303c7cb0c0d504e3e1941aa5f30c9497c9258a40311f49e84f8b87ca301a259c4b3095e175404f8f8b240207540e985c90aca504c181822100aa50baa09d413063603d416c90a5003e081c0a352019f1612bc25981b3035e48028a6d14d033d480604f92010606504c1a290a4a827009406282d8a4030884128942e9f17027c2ea84af096606d416292011d3a074c2e4810b0eca3e2c1eb94390036051c10787c12672504c1f289b70b3a26baa09d41312e150e6017926100aa0c0aa1bc3e517ed50d659d943387be2d32a18c0c9042950be16c80c5005d50b6347863ea857016427b542988a613daa13c25f0c855096350849ca8470dc47c1542191ca236aa0fc1ef019d507634d863ea83727443dd541987ca319aa0bc2530c8550561298644a82716a42ce9382a823094c31f540f84a60c0aa06c3270e85502e34b8672a7fb01fc0cc53f98f7a1eec3c393d2a7ef1dfc3dd53ef8b462a229f3c489055943ee35390faa7730d1418153b78bea17ec6c753a78b5216745c653858b5216ac52b531981be4c6297dc5dd25f544de12a9136a08f07848234ffd83ca3ff289fc0df227d40e60f29038a067037c819537f81be4f0a9b8c517276d4bc633f92f0a10f037c843523981ca48e294bc063252d438606d90e0a52313fc948526f81be49ba8dcc1eb237146160f49184a0a70c5482951938a32464a9a6c50121054c2e36b93a6a60303d48cc52ef82024dfa975c03d26e14a560f3930aa51b1db4975519783d6465a275c0ed09d54a0601b9294a28f03648a35261863e4a32915c7c50c0941860819060a1ff1f2c87f50fb8db643ea8b6c0d922d90aee18882baa0c7038c831501d81c240727dac5071f69323e2818c8e922707b4489490f80ca243a7a1c5d71e85444e2e993e6a21313ec9dc4fc580764e127c2c5e326993ace0f8930098331e2460c4ea78cfa48aa751c32b24c13a762eb92809d2b03b488448f381a623ca4f0c6d313c13a3e3e09112876b04d41da4e8b8f864bba4c1c6c11f8925fe1918f848d6b4feca0480a085ef1ad44c182f70da21b5c4a844d780a2098a17bc9830d6a021c04093f705ee3a2c7598e8f12a2020404280871d3e25fc05180af015a0b6c37082ef142e135c7534e8f8d6a1b749f84e8b8d6a260c9fe89510d6a260c9fe82f712fe132c3d58081010a3a2c747850f0a2e145474e8081010a3a8ca0580a30022000c040808500ea1f84353887124763a82747c2f70f56) (ReplayFast.packedGroup 6 0x2d6aa7bc5af0b462922a7ad4bb07ae07cc0e854f38bc215f2a73c45529cd53c6a7783d6a94328f42d28b189ed706c41174f25a87206c4a1c94a1035a05a2791cf231ed617ec7924f238bee17d479154ef86ce0da401754e78bc215d434f94e6a9d32a842538a7ea9cf4be4a3f855528760f942d185af14dd52ee0e881d501d20852825d04b09e91a7e34f8e8ea9730c9c3dc54a38eea1ddc5ea54a186c2100c3c58c350761481636c9204a923108c26153e38aaa4c7234ec69d27c551fe2f092bea8f31e3c13d86150d1e19c2a20c54b0ae94b2e36f92caa8770fa41f28afca8730d8420183d6a85f0ad4a0ec36108060f529dec7872779506621184c6a7db1f04a5d530d8d4218f295fc1370af9483e3738740a2ab0f946324fa387ca31b27b6c6db0f863e22648c78f0c421d9a61acfc107a919e63b0875d0cf110c62ef84308fbf0f9c5a944318136117427b422f87b632441eb40278862009c11787df098e00b401088fb8bc250623efc22f0eda1b6c2ef91548f8f0fa4580475186c24a3233cc27d0cf1181e21a8b6a8967186c123863e88970edca484431a22608ba1c3c6d9086108be259822f28822dea117c22f0db60e1c3b487c71f1108be11784c528720e1e259822f0c0e1f0c61a8c47241e12cc3e1949f17760d447458c410c261ddc1178c3f0cfe0e1c22592bf15ed0e1e3bb8c3b094a131428b917f10c21e241f58c390aa223ec3a888af0fbe16fc2c18386986b0f9430343dd86c20f725d2d4790b212dae7c092e68c0f08bc303930d15ab1f2ca75460789662dfc1178b73094a2dd43e18e8b16f2181c9078b768c0f184ca528905115223647b686b116e21b9c862453f87ce2b22259c22f0f86483c3e1822f004e12cc9fb9439080a101c262853f019d12ce303844b09662b54a0e84b30c0e112c1f28ad48c0f12cc745860718f631bc61a84392945181e74584b307ca2e945d98b6b29422eaa259c22f09664c343e193ed0db6176c22586071f46176c36d943aa7db08bc259930d27da1312a03c54d198d4fb63e193ed0f5618029f6c5dd2875483e36c9406896712cc11786d90f86501a29fc6db0696483a259c22f0966112c36d87c3004e50bc264802d084651fc38582d327da101c067853f1faf178c7eb547f8966428636d87c321421edaa17c4b30db61f0c8bf90a18ea63e22225c6db045e009c2f1844b285e50ec1a044b38f86527c745822f094a13148bf94390ee21e24a3f90a10dba12cc2d4859f07d22c5a259c3e50965428611787c3098a145c28790a0a8ff1314a3f94e707ce52e2a73c6dd29d1534e1f494d2a9ab22e443c4afb87ca2bea569cb5707ce2b4a986c50f29a94be61f294e69f47009c2648fa3004203a498681c10eb20f6c1eb820925f153b61f38b50a9a3534456c54eb8bba1802a74c34729595386a708b5298f30f9463c549184f65242a73c3e9160d53961f48afaa9c70f9c56c54e187ce2b3aa6fcb5129bb0f9c566444b88964b5aa6dc3e518d553661f28c62a9af0f9462b54d58a761312a01c2b52805501e2189407099150163a987550cdd500e0d1834f07b5268e2c58e78845f08bc36d86dd0f56500c4d185172809534e1f28afea9a30f9c5ae54b9a9722b62a5bc8d310f123264648902845f08bc2ea87c3296d410630787732081533e1a8877b0fb153361a58748966b1dcc59a5059a0b21d22a65c78f0759532630a878f2961531e58394c587d22d72a61c3e517512d661f48afe95ab2b541f38b58a9830f9c56847998f8e1e6285fc34b217d52fe3c694bd88fa16423ccc7850d4a0ee61dc8798a9771dfc3db54a58ee65292a5ccad1158e5284569422f845e50062eb9400a60710bc98154098b3e16a466454078a1e145c34d873ea7ff150439f46b587ca12e61f48af6845f4ffca03822f28121ad4a4a85d7134606d40e984b90a1e075423181470326126aa5bc1b50f5a1d5c2e454b58a2e033aa48c78f12e550761f48b02a80f00a40159406845f502421884c31f5608bc110941ca7ff52449ff547fa8fe2d72a59c50f0c0152c613d8674a95f0f9461b44318862108c90254ad8a1e145c3a254aba5aa18f2a54c50f0985529e0448302a94b19fc3ca54a3a5e231d2a50c43925e1527e201949d8f161eeaa4dc3470e915266673859d19a9525e3c6866ea92b10a428a84c2a927126402684a0a7ff175c0da85c927fe1d5c2b2842f058a1eb426187cb0182032c7d5809903aa074c0998214a92317542259400a82f108ca0b53eda7da1eeaa47c42f022a3eac264548d8bbe136c28785750ab2155c26453e5a7ca164aa44c7890ecd515e3c68678a8333dcc2ba8577084604bc017504b8992143c27b48a7914e170a7e4c8db11864b9a483c7c127ed12ce6308c7918d631545e2854f1f91112e2598c8d0bc6027c225945528c606f40ea81d32096083c0c38593120e4fa45ba8b7128ae168c5bf4907920e5062825d263028e0c0c00f904aa8c700a401582d9019a1322a2ac0c901965152483d45f28c6241ca44548b8b522ff2483c3e50b52241aa44d4571f170f847c5548787c230aaa0cd45f28c65062a42c02b0042051aa41c3df167d5066a0c947f0b520f7c5a0548187be2d12a3fc5a916a550de5a0943587be2d4aa0cd45716920f7c5ae53f9a86a4fa61f0943699c70f94483c3e117f914b61f283e117f5)))) (q (q (ReplayFast.packedGroup 6 0x29ba545ca8b0b3e16b454c55c58ac6130a550d5c50b3e16b455055cf8b4e2a5264ccc390b4e29b2545ca8b0b4e3262ae6ccc11582168466e55cb98aa168453d55c987ce29e2ae3d5c70b3e16b451955c7961a169c51855c59942169c54955c3a46e0662ae0d5b90a7d56fe58a8b190b4228f2ad2c76d0bba5692aded23703a156ee33f8683175956e629a94eb8f8a53aaadbc273264d56be15a95aeab6b06d42e655b385d242aaad8c75d0ae956be25286b6ab5b083c30555ab886653ba8e8c4cd263114ce29991d0ab53184435855a78a821282abac4a7190d2b1e1f28ac6aad755d4ab555a58dca439aad1d59106f556862a7854d1891567e21a92f0ab372cac11b8bb4ab2b0ad47e44fc7841e4352257c53f036a08bc7e38025019e12bc7a15579880e06b41eb5571880a1c2c3dc4ef9829a3be2aa9c7c50bba47ec3db54b98a9e1544652453d880a52e41ea452b8a7a14ac06755298bc215da501caab0b4e332229fca030a7e554aa68c5a329a1534e2d78a8ea9a316bc54e49538b46327229fc9530a7e280cab849538a7e280ca698952a3c7050c9c04a03a3c655e450151e3a9a2280c8f1836906ce1d7c3b285e1267e15dc2ba8141088a00baa68d4d12a525344501835b2b3d54a61f483e50b462be2a68d26525f2280c1ad94d0a9471e343b393bb8c3e4eeaa1dc6212a51280e501959b287551060da83d69ed711f430f86749e4b10d4a204a03ab42566c8f194e10bc2050c749857d086a4bc4912814306fe08cc1be85e12b363dac79294a32b2a0a749418a02941311242bd4a0394062822ad0d59b24ca2e84acd926523c6050c1bf85e114163dacaca559bab3616bc2d189531ed6478c3b685e107d254b474985551f9e05042ba8919277a10d49788a38aa5b0f9457c4acb8b462e2a4a9d59b12a6168c2d785a92a5a2b2c5648fcf145954b6acd85af12a654b4acf8fcf07ce290aacfc5a32a0154b6acd85a912a654b2acec5a30b522c32acdd26512a65442a68d26529a15196a328b96ab33100c3c5897292a7478c912814306fe254c2f08e9304aa09142d185af0aee24947b955978eea1ddc5e9495382860dfc2f08f6b24ca565c4a99594ab2f050c1bf92650bc23dacaca83e71391565612a82452b223dcc222857aab2710d4a3f5591848a0954017558f8f1e09ec30f84770ce9563623d8674ab0311f424c55278f22549a920c55f2481554e29f9580aa7b10ac2cd54e3a08a1482a62c3e729893f267e4956ea5470c1c95154c781ca1c8c1868fdea3c7478ca70953d0b52531c8f1926525f2538aa63d53d0b52478c93294c6aa7b478ca86553987ce2c5a8f1c35b244a478ca9c95532a79562e2d6859f153554f68f192652a7954e68f19538a7574eac62a55898b3a2a928f1c35b244a478c93285a92b1216ac1f38a3cab1316ac53d51e386b6489493291e2ab0f0f9c58655858d4e0ab2ac1c3e715c549d62d485ab14c1478e8f18a6d07ce28c28f1c5af24e913568f184d4ab032c6c1f38c62986b02e445b85ea92e70d8461a89729ed700a47b5557fa8762d4aabec3e5173d1f7e1f487deaaf7026c9ce557986b65386a1d94e091cb0d443be88e48aa7154c1ab88f6a273015489c5421a84255baabbc7830d4555d61f294f8aae70f94565556baad62d6aab8c35b16b155be30886b2aadb0f94638556b87d22c1290ec5e302864872ab4c3bd0f35559e0c5818f03a15596227947eaac7145c98184c8a12b14a484a48ad915a1ac2860c06d2181558633d8e8e913b15c444e92e6aabf1a9474752b38bc206d495954c1894e13525accb5907ca53025accb5916a953961e08908a9bf537ca728b50aabb06d4a7a54df87ca537a25cc4b91699556e53695598b4a30e2aabc749052e1272aaac42b090549160e881d30d3b013c0a3453f8d3a14fa8f7c6e727d91a76922869d2a7247bc92282571f5a0eecaa9d55307ce16b451a55538b5a29c2922d1ef248a1a7412b8fad0776554c1f385af1461554e2d78a6ca48b16a48f7d24506b647bca9e5551822205aaaa2c7870f7149161ad869d2a8a49148f78b14aa9f03dc10a80cb0a914916aa2835b0d3a47bc922554586b616acaa2869f244a28f2aa2c5ab2a8a0d6c1f3922514f555362af9488aa970d6c91255499392551e1f38952aa8b0d6c8f7c3bd23dd550e12b8640aa83157c3b3553f8a1e13124a4c3e7129154f658f83e718d554ee7f88872aa732c3c1f38c3c84c304fc130837e8a7f1a7c29f5537aa2e54d602981d4aa67147c3955531850619d2a97c3350e51546e22c86408a7f546ca68951b29c21a742d4853eaa5b0f9c5a655198f1a5462a8dd51b25f154ae23e84a0aa5309d433a5527876e3f62a92c21b0fa6210c8275523850a127aa8dd51b0b5250eaa90c6150c81525e23e9496aa3f1e3ca8c551d8db21912a8dc69d0d69546623e8674aa2f07440ea80e9014154562a78f7aa47f1dac30a923eaa27096432251d7a3ae1e52a88d2f929a1543e62383e516fd543635a853f8a7e2d325e6c7770ee62f32a85cc8d0b215426a7783d4a9cf06c4649469d88aa539c3e085e10d39541e26295058a2e4fb2a73d4e706b6050c12b837ea9cf17848c094e70bc215f409b94fb17422e342d28a56aa07184c37486b2aa032b2ca7fc3e7169d53f65b185e516c153eea7b8a4d0b4e2e0aa7ccad707ce) (q (ReplayFast.packedGroup 6 0x4c8c41e88d50d095b5e8e3846b2dab0044b69c0171fd15356a6a86f2acfb1b4cb3e542d8c2a50b2b68c50d0df15b3e3d182fcad9b17442e456cb83165b26082816aad8f07e40b654b3a966171ab62c77322015b0e06e8e3500e95b0602c90cb04c55afe27d8522ad7b016413156bb8f061e72094d5f5005e04a41be56b980fe54aab5bc54109455ad60a18fd4ad671d842e456afad5e28d42d48a30ad632c5458f85ab14795abe2d785ad161d56feae395bead5b17ac0d3881b11655aae39392d3a5a618b2b54c4cd0e4d52b67b985748dff52b437f86c6ad4f12fc2e356a58ac2165ab51c66b093d576630888c511ba5764317541ba8361ac2b50c0592c3d484e27092128f931f243cb569f8b7a3c12b4ec6510c963d6ab4dc8c1113218cc1b88570ad330b34160853ead2f07bc07b9012ad2b072c3d6401990f60062b49c0e50672148c44b8850ad2300d408080db034e592c039568f899a10f2b46c1eb0b065862b45c50922a15a2619180cead0f140c20e8468a2d713448b556858bee07848704807806a201ab41c1e302a144ee0f5913aad031064b3fc56f087547ae36986a123d559d63869674a8231b5c3508617282159f630b86c8acf71bf43a056798dfa1b229dfc5d3277d4da69b49265124e168c2d28932932f4ccc4cb567785b6022ab3ac06d00d6502ab36c61d143506961f081a492934994493966d0b5e16a43ae9675129226ac7e7891eaceb249c2d785a3274247c44924949924e59b42d785a90f1a0f944bc896512362524a3f567387be269ab38c3e5130959be3ae89c0acdb26141f2966ba4ca2722b30d273135d265e1f08996aabb175caae533f8d86130a7f0c0c7018a1b5c36e871a94174d8c29f49e9a5e224a24edc6ab0e3526de1738fe092e311549024949886a11549788974924f25c44db89272cc227a403680690f12165c3b292271291249eb3089e90f12499450583bb124e59844f4933f0b5a276a93dd27b0f2959a634b8702accf05d40b98e4aaccb10d428e849aacc35994b3092652cce282ab32d26514165994b33c5a7124d59969328a0b0afe4e84b31c06900ce04dc0ce5661877625c64db83e512e14d1e3549346acbf162c5f956458f864c3aaecd56f04660ad417e537b8dc24dec3214a1b8dae286aaeac327254a4c92843c4fd210d48e61869238aae31f0cab855b5813e5762ac7c5d72b6947c62f091f0ab071a5cac7545f8d86517a975c0d725d52f9e3e08be6a7ef174490f538b8bae57529afc6e12c89485e2e992169d6704147594c198bb2306298fc42f263d4b0e069938aa3f71f0c8fd5127810e4b0a806c061201943ae0fc90eaa10b0c3c89342b9857242129aec0db26bd13c6030935c89df13c43d584eea53b010420c862b0ade10fa811c65120464c828d5c8390fce01cc003826a97e705e48438faf11fe005400291aa97e3020c94e4beba3ce14fa5f3c77f0f6e0cb49fb4bcf839a0c0a5e3c7870e321ee25e1c2790ce12b8e31e84b325a9264e2ee89932455284607b903c93272b8c8b787c50f6e0cb42ee8993142247d2571c77f17e62f0c3c38beb0ee21d4c3ae85dd0f8a1eb45718bf10dba560a571c6810f2a1a0448288c107ce2b8c37086e317ce49e45e3862d086a10e49108bcea3f31c248fc565d82c64d62b2dc3ab05060ec260ec3df18395966af8943cacaf055c1d656558eba1d7c08b5635a9de00bc09381b10ac258d2b29c0e70141113630c844d0c79594630d824704e60d8c118564f8ec61d6c1d5564d84e608c2b25c81b0fc559263348766ac8f1e3c33a56458c36092c31f564382160752a2cd45905b150c605f9430ac8307bc0de563f83ae074c0839262ac7b015c0a3563b86ca06f2b1cc1f3039d58de01781b129e158d60ac8116aa831e44aa056338b5e3202561c3df15855286a508b1eac6304dc904562f889a15642bd562d8266016ab15c1b1025a0752974d5f125d158a609a8214abab06ccaea562786360b52974c55d25d1589618d83210d91588e0fa8168a28f00fc8a342d784420b5ab10c35b06f955d60fa810d02cd336e0fb81bc998f331caba8cdaac3f108c017561d884652b4260561b82a20034470561981fe0542b0bca690b522992b0ac5190b35584e21784c0ac230eb41d4960f83f205a2ad5c7650ec656aab06c58b253957ee30b86d913c21b3411095faa80f15942eb95d70b92130c0d98faa995352e4a038ca8ac1706bc2e456098ebe4cbca775607839a0dfab02c18f022d580e3c795f10ecd58060808ffcabff0eb4afec1110ecd50f63c8943cabf71b3438082d0abf318fc3b186190c360dfcafbc12d005d57d61ae835f005d57c61b195f0a07f014c81f55f38aba575aaf8c365005d44fe0c2913eabdf4b741bf835d005d57b60a18380ab973264ae541ab8356049c10381ceabd71e442b083650ecd57a62f08f73005e04bc2bb51e78bba479a7ecc7911fb1579e04f84f2abcb04d41c055e3a5be1e44af0c7650751577e10786028ffb01943fe55dd82ca47f29cfc5dd273d0426084810b0ecd576e06080cb042951261069448abb3178c30455d78bae171a81cc21d20714bee8fa80cf01264beaaeac5650b91505e1649401282e1b5c164809f04a60c02ae9d0371049574604982fea82f0b2430b86d70d9a1b2428b94170981572eae58c46993332642cf8c990b5a) (ReplayFast.packedGroup 6 0x15bcb40843b0836381a708d7610996138c7088d071a2634446878e490bf613f47cd96869c2300d403b87e110e23844b438e090bf613ec98c4e119c0e38442fd84fd26315d86029876b0eda362467f803500ee1f8443896872ea25d7c6c54e178bee17ec70b575f89c6118abaac171012a01fc68b803500ee1f9c4158e1d2d0a3642701c4850916380aba9d3a102325d4a8e0c0d92d0e133c8e05751ad0e105c211846909fa3842ba6cd17090e34329d0d3a100fe05c404a87530eae16442ca818f2e9a37ac6848de9091600d403b8de70fce17d445185b2ae9b15bc6f584871bc14e863b6876f2ea2083c3b493a10ede16a49d383e518a94e863b7918597060f94625505981be419a664c4cf263105763d487a12e9a0572383d1f9219d1c160cc82a70335057604a870502e201fc35387071a2e00d403b87e1101a057466490590ed21db4067975f274227da82cc1d903e258646b44cc982e21e843d383430e820c9c195832d1b9636f41588df7230a063c6b4415d82e2025403f86a71a2e00d403b87e9109e1c1c382871d02321e843d381991b2201a40ae80cf0686376c3a0901d065a37da0aec11903320574baa47058d4e332204ac7050ed61da43b78095297a534cbb097772eda4162bbbc76b0ed21db4bb85761aeee032405f90b50cf61e843d39760aeef19eca5e94d325fa5ddc664975f0ea61d5c06587a10b2a45ccb92577f8ea61d5c0f88594aebf42d4ba480cea5fb1ea43d0974f04124bf2ba7c7a90f421812a69c76b29a616b4bbf974f2ebe2ad4bc0c681156d5dfe2d685a92ef219fc55554d38ed61db4bac974f2efa19fca698caaaefb32b42d78a90aedb5db45d4867d17695dee52b823715715de62d485ad15595dde3b587690eda5dc43b4876f2eda4e145d0575faeb21a0c33f975eaeeb16a42d68ab0aee332e4660867d19795db63b5876920b2046c560867d15715d7e2d68abaa97b1d4c3ab94bc812b1c1433d87550ea60254baf847d04f219d2bafc0950ed21dbcbaf976d18f22ebabb6c67b0ed61dbcbb697590b525dc4bb9cfa317455dc63d4868319d25dbe107922aaedb1d643d0876d0f4e1dbcba783430e820c9c19683d52eda30441f08b78aedb16a4bb2d15517355d7e38280952ebe5d92bb4c3e517895d9604a97650cfa19ec3ac87a10ed21e9c3b7976916ba2ed41a18741064e0cb41ea83df16915da604a97650cfa5da2bb5c84f07ca0ceabb4c67b0f421da43d383e518fa5d9e1a1870b0e815d963b4876b0ede5d8ea3a8ba8aebf19ec33f86812ebe19ec3b587590f421db43d3876f2eb22ddc1a18741064e0cb41ea83e1181d5d7e05f94cd216a1dac3d087a70b525d7c6729761868647e43a0575f8f521e84baec20f0c095d663b5876d2eb25d6e340868319695d663b5876d2eaf32dc33f8cbaa99b1d4c3ab815d0b2933263d087a70a8a533204ac705199211e423a8095216b1d4c3ab806900da165a04ac7530eae16540ae867b02321ea4067809501ee42d204ac07f0946033c04a94492ea71ea40eb40958ed61db4029809508c533263a987570b211c163b4870518aa1dbc1f28b8c8e0f1e843d385310e7e1464250470582325d4c2d687a90ed61c14383807f199206840cc83b72b7933263b597530b5a1c1c2d48cc90d06083ca044cc9841e3332383ca9d0d062a8a382d7530b5a16a4bab87052e9e2a6a382c20f0cf61dac3aa87531992249c33f8207041a332c38285310e0e2f0c06757578b5204643d491d52b1601fcbaad70d034206641db9236aea71db43b7975196e20f9461c574f8f521e84ba6c5410c015d2e2d68a9cae931d4c3ab84790b215d1e2a28748ae8b046c56050598ed21dbc55e811b175d1c1e3838a108e0b1e843d390590e7e1c14a24574381da039c250574180865a02b9fc5850b06382ab9ec6d70c3a1b22a2dd45b09853d4e79f8ef5070a3d4a8ebc6130dd21a048eb56a98dd25aa496c573b8c3a1c34364573981260c0ab9bc32f2bb1463e3b6918eae6b1874b9a509f88fa427ab9ac47d0e1a427ab99c2c507b55cc6386866eae5f1eac2ba572d8d2e0abab95c2532e531b8431f56598bbe116c2ba4785acb200ba1dcc78507715c9e25b8f42ae4b1e243dd572385560ab403f83c2ae431e1c3868670ae3f1574b094e4981ba03840728e48ae3b078c0ed8e32840717e4101571b80be037418380b8ae3300b4012801f2a1141de83b906aae2f15543c8815f0b2d52b62f094acaca7011cb29571580a2482a95bc551256d426e41a9035105e213484d571389c2013c9055711820e042c2e45177876645dab87c32714215c363d481d0ae171b4c986570999b22af42d08cbcae0f0c5413655e18eba5782b82c64d2dad423e3268315211d3c4e04280831e255c0e3c6943b1ed600bab80c6c305a53d2e2858f4aadff034c03a56fd8d364f72b7dc5df0af95be630080f70c09408e285841920455bde93d872ca67b061499e4e37830a05ec71b56f582060542b79c103034d5bc641490252d0d5bbe95282d0addb07740bc807084730f8411c5077a0ee0cdab75c41d0a0611aab74c50f29215b9e04280831d19210610d82dd108120fe7358e65107e39a20b9c1731cd95b9643787f6adc703bc8cc56e1ab560f5239cc0e30e715b7ea5d81f103a1588e0869622adbb01240a356db8a2a10a424156d98c96))) (q (ReplayFast.packedGroup 6 0x192c18492591cd208748058fbd107a400c16e88630fc2399437986ab292a136c73891b72fc73884be5c29b1cd9420e390864b016a07641848e77109239cc036851508525f8473797cb24b239a4805883d112e218c84186f309961aac26157e183da39e2be5ce77109239cc28a806d2f9639e40f581e11cbe398c05f94492fbf4ecc73651878006003c8c357dd810e13ec3fc50999cbe49dc84c5239af9e39b2424c84924722124186872301ca4e22424c649061a1c8c27e88492fb722f437b57d79cd60c340728f4b1cce5f5cbecc2831cd95f5e735830d0e460394732803700ea5f563f4884f06720f9c19d57d3861a03947a58e672fa30a4473657cfaf8e398c87197cd821a5f2e73097c983ce39e2be3c1e11cf15f169908e72af870a9c73657c1832239b2bdfc71f0e4239dc735831f12015ef61f0904eaf771ecc30057b985ea40fabdbc09303ad5ed68bf80ceaf670d2c3a480f3056525ce3c587c308061ee437e8972af630f845fb57af87be31b2bd6c5ad0b5e32aabd5cc130b563092bd4cb0707be2bd2818c6dd068e5d3276fcc630b5230fa59bcae507c60f9c59b4ed5a7520aca768ced50bea3b5a722ce4502fa3b4275ac17d0306061475a4e8781b640c2741ce8305c60b747434e839d060b8476f57a787be2b9abd2caf715fa16a458356b1ad5e5ac2b05c58f0ecd4f3eaf891f682cb05949724ec78bae582a572c3e507d20f845724a638bc613b2520d3cf14c60f945204ced99da3b1c2688e7699db134c2668e74997f33b42d58cbeaf471f0cb9257a187960afa846c0df211a5afabcfc41924755e760ee858502a54f0e27e93c2af37387c70686511b795e6602c8462a557034c955575f80a61dac3b684232ebd5afe26696bea1971dac3b6801f21955e5e18b87f8a2fb078c7d7881f105605448be81a6a2cf037c8b357958b0a16046b357939ac2350cb9f80409c1f5e4c325864d1c1d5e4e6df86491b695e460208cf8a08b4114291578f89c25252bc6c87509e25e2e00a8468af130f6c0fb83d4af0f082c302578584664c2a8eac5dd041e47528d0c1a123420662bc1c27b05615db61d98fd4aecb177487354c988aa46029efc5d923d9393e23e94c89933571c1f38c98915b1f0c29b86db0e7d16fe25388ad0b7d389e3718f889c4b1d7c3b1866e9c4738947278e2305ba389a727c2e105c6393a857c28f0ce9423e3af93de9ca739943158e709c9b0e14847490f921e42bc94a4e259c4a39341748e52ae631e1c30e9730aec31b7c31e5755849e5792ba9c551094e239446d86b0aea3185c01582c906d2286c8a483db0a2e06ec26054278dc21184a13574d849e0bf2ba2c6010f561cfab0ac7a90f42182aa6dc43925cd53663928d90a9ab2acc28f8a86a16b42d45bf54cd8ed21db43b78bb52e8a3302a58c7550ea611f4a5850b78f421e9c85b54bd8cfe2aea93ad5bb17461a045d350b588722dba7f7d6150f6d11e623c85969c23037c06e8dd69bfb4274338456d90e2227a04ad4d508dd010604a87a90ed61d4c3d08757008242d42b7856d1bfa046c70885a91fde2a7455585911c0618027f7d0b5012a01042b7856d1bfa046c70885a90f521d4c3d08fef15362494302860122de1edc104832d1eed3fbe3d487530f421d5c2c894bd1c0618047f78aac9c2337f43b5876915722a9470894bd157a183c31688bf07c229ac3b4876b1572183c3d094cf293e49d2a36c077284742c4b4353e187ca29ea708c769154a24cc7088ab2a5e7039419b4dfd8ed21dbc9c28dfd130a2e347088ba09bfb1dbc3b585ad149237f452750b580821da43b6876f216a4bcc5238b7116fe16bc7088b74a5e74bcc3b4876d27c216bca3653e180821db49d052f3a16a4bcc3b68c9b297a32b404a876d0ed632ac307876919661dcca1150b58eda42d44ec53a187ca29b2979c0410eda4bcc7088a88a5e7010404a87550ea61da43b687a70ede05dc0c081831c2232941f495c72742327c34b8deb1ad2364468b821103e20a84147829b07860bf4b23867108f60c9c97953a18ed61db464e8769194a02547f7c3712d8938463d49171219e4a14915832d2efe2842704cfef0c5937f63b7876914ae52f49788a50981b08640ffc30904d5057668b8125853a3422020c11900fe4e840d09755053a049401a80411a01049603f817102ba4e8408c819903425d4cbaa8291053a0a8c0928095181a07fc24d876b0eda014c70884632ec237f42fd8e091a265d449dbd0b100ed37f603f817102ba4e8408c819903425d4cbaa8291053a0a8c0928697181a1da43d487a10c161dbc6fe9023a9b62e826fec76b0ede37f470bd4d9173137f63b792f12ec907fe243974d1b0e367470081ff03c24d72606c7a90f42182c08c819900d21db43d3876f086a15bc24d81ff19362dd4a66847907d20f845878c0d05fa024c9f041ffa76e385c6c6412581da122c24881ff008604920ffcd0d1b0e36cc6e88dfb01b60c247a593db1c0a43946f741258ade07fc6878d9f00ee1f8c7f88371024907fe2b780ed083207fc26584e1087637f4433807710e25a1c68841ffaeda01dc67f8d031a02341c10c902301c2346487285131a1615240ef84110be607fc2d988a510595db63f087e710e2228c8a885b309f25a062f985489c9321c44334dfd8fc21f8c43888691c9237ecb438dfc9c93) (q (ReplayFast.packedGroup 6 0x493c73c81790502399401b80730fc2203487ec58311fd2fc62c18bf0a10701b4067925906520c7c7348e671cd6021410e90fd01ba420c9945861862e13e437b53b78c924edc237585f81be41eac2ed85f0cd66172c2fc57f005a6164c2ec5851ce5616628c848287330c4c73e83071cd649bc1cc49a3816e029c182841d30b2191c13f93a90052399401b80750fc221c4234857f1346616e0fc816eb0b3029c8df80373049615e28f8200b0ab03d439e585380d60e743b3842702223dcc2b3585189f6106c255584f851a39aac26c32b3097146438d5849891e39ea647ce710832323a9b2c28b052639ac4248e7aa32f39347cbc28f1cd93936c248e672f8639ec0778067309639c47cb8e770a26465c739841926ca39a497083271cde1cf473c8e5f0a1239329b2ce672f8639ec8cb8e730c9a612c738900b107a21ecc0293d6a32f3e5c2468e769f2f612cc248e672f8639ec07780671f2e39cc28c91971cd24d94067873d03e607bc72f8e6f1cc20e1441b5365b092399cbe18e7b064239ac07287252f9608741878e711cca394c02282dd2ffa4d9411e5849b092612ebe18e7b0926122473b8f971ce56126be18e7b1cce39f4c2597cb3091612ebe18e7b0e426002c24ce651ca65b62c23ce6b308b0a8c736584388365a3a8cbc51901de019c97083271cde033c39e831503de397c73c8385249e465c40a8feb26da608287ec64d0c9639cc87e8e7cb08307a403083852676409c8179035002609ba99dc00d001e4ceac1fc085043a4ca2984c305063a0c7c7338e6f043a0e1413788132611422e391908ab07b07740ef983b9cbe4dfe1cf8e6ea4df19ac739865d1cf6034406080bd017e49bc71080f301de42f473b8e631cd61c9418382dd0672214444b93c2a4df086c119866b1ce6197473d864701a2030401b8075237e1f843f187e91cea40dc937882f109e39ac18382dd247a08f419c86ab1ca61c942118e7709b6130a937c0f91cee49bc27e85011ce619ac73e526f81ea398c07c8e7701a202f401b8647010a346c9bf8e7324de15fcc1d8311062639bc73e86630cd260f44d1c9a31cbd60f61cf816f2bfb043cafe583b80be40244708e5f03b6077c7308e6f073e48da9bfc0f51cc603e473b8037300e191c3f087eb2006225cc1d8e670cd6197c73e8e7b0e3e4dfac1dc21b061e09aa5f9c0f9303a39da1ccc0f91cee607406880f11c4203e473b80f51cc660ec733817903ba00dc04280c1017e346c5f98e73307a09fc1c1807320121f84188880d1cde054c1cc83a10afe55525f9c0f51cc603c471080f91cee03444d18bf2b07b03440788e2101f239dc07a8e63005a05e40ee80c1090615fc8358e790bf61f8445885eeb0770214187981d201160e60b8817902ce397ac1bc57f1cc660d62fd8e7909fe07842f75833860e0b7487b904eb01f15fc2c5980ea34f07ac0f381e11cbe398473191a72faf5f5c710583190e25fd47bc8f6f1ce6191c237582f81ba1f84447906f030a398c93884ff0bea1ffa840c4ff210160b60688e7724e203cc731982b9c4260a60c2906eb04f140473b58259cda0a0c73258238d560b62c10d7cb1cc9586e449888f1022586a85ec0672179607e0ef830b11c15c1e0428311204d056eb83815b2f83063c7364ff39fe609b2853c309061e39ac8538e68ae0f607473b848d2343602c739415b83420e4c7338e2102be05c41c180a909f2346c0d08397071a0e44737815b1cee13f4739906f2aaa1f84323970682b7057c0ab815b2f8203cc8d057c182be056c0348171070602a427c8d1b2f8238840d08393072e0e34733981f1ce6555432384851ce2419c3f09707a0065c1ac0fc0a9016e13e42858e7d019e0c9c734821d223209a2c0ec4ff1cf1606e73683931ccd491e2139246b03301ac68d906b00e63994018821f007200bc2138e70b02f39b41c98e5eb02b0e7c733580984320c2427e806501ca145c73c8e75010e602473181e10bf24ca4470864d111e39ec27e8521092a49fac04c08709fa0194c048879204a3fac813826903d6079c1c18e5f234e3982bebce6b01ca00dc03a87e110e25f5c73e85171cf239d42c09686b02703bc9388e21302300dcc03580f82de397ac06c5011cf9602e2848e78b0136014b43580781be01d2c01c30b1cdd3e5e077806709fa0194c038011083a39d4c0498030a2e602c3268e670656033c0ec81f31cf239bc2fa8f973001602e27e980508dd602673e88493001601e27e980308d260162c08e78b007409444984fd1cf217d43ff98019cd65ffe1508e6c8fff03943ff57d3909239ecbe197d31c415ff616e8338a96f0e4c7364c8f8c92394c91d94b70d09220620e8c8f1102409491d57fbaaaa39cabfcc1ef1cc55fde0ad83aaafeb0e3c7365367810a4d9abf9c26d201e400c0019372afc75fbcbf157f1802e4c82bf7c0e52fdb0c5c7a557eb9ce25ba626d96e8a1070294325900b107a218cbf386ad210639d2bf4c7210c96085c007821d1cd20c9416c83d11cc239e428681e72fc95f9e390864b06121bc2379c7210c960c24bf280850106003c7348e611f7a09ac1e8832505b620f416a88630d561bcabf2c30900c63fa44008fdf042e087445c82db1cd21bcc9198fc30d560f3411757978c96461cbcb508383b202d4841851d2fca49c4be3d7c71cc55f9628a806d0e42) (ReplayFast.packedGroup 6 0x11a20dcc1b91cee60740dc8e7707e2393473183ed1cde07e40fb8e5f249e39e40bd904687db06e473b83f11222414c71090a31c9a398c1f68e6700c6076418a80b9105639e42fc90dd136e081286ec4113001428e0dc8e7707e20fb47338083015a39840fa81f71cbe39bc73c85833081414e7268e63037239dc1f883ed1cce414c0418003001a39840fa81f71cbe39bc0bc90f3233d414e7268e63037239dc1f8891107da399c0ec87f91cf20c5473781f903ee5a0c72f8e61249e41bc8be87e69c9b06e473b83f112220fb473381d91c9a07bc0f98e211cc2428c73743f181be038c1f84e53a32e398a488c647122239cc0dc8e7707da399c7298e21232e398c24784891cf639c432585fb1cfa414c4888e73037239dc1f68e6700c6076486e96db0afe43f405c88e1116e223c29084cb0b3216ec2f58e78a1fb2444739842907da399c18a830f1cde39a40fb9370a1bb06e473b83ed1cce018c0ec80c91cea33b420d852111262244447886b10fe2384b4784ab061e0c2473286ab1cd239ac11082eb05a5394e72983ed1cce0c541338e6f2d065e5cc314e53b0da46a40018e52a0a7021404380831cd239d473096db27a607dcbd14911837239dc27e89111cbe07d4730808303b20fb4733806303e2398c07181f91cde0c5405c88b71cf216049484173854e05ca488c1b91cee13f41f68e670b0a414c7318e4d03de07cc7108e611cde037c4885053837239dc0ec817b20a620444148738a0a705ec1f68e672f3a4e3487e41b9a0a639ac0dc97ff1c41414e8298e7b037238848cb8e6307da399c0ec830901c21234739864d30165b5a829c1b9104f5f0c71041b9837239ec4138e6f03e607e40fb96831cc6397c9278e7901b612442458e711ce600e4879938e904f06e473d984730da414c72f81f11cc6036c73c81d908224374c3690531cbe07c473180db03ea39840418e7907da399c18a806303b2209c412882b204223848d597f90a12191c73e97011ce5414ec3683ed1cce0e1418a81b91cf64f04c3c8e6301b64ddc8bd9052a78320547f583ed1cce0e140dc8e7b03b24d549e080dd20a7399414c8e6a83730fb473381b901b6398c0f881ef03e6397c7308e6f070a61b4c3c90531f5e001c47fc7e700ed06e647f83ed1cce07640dc8e730c9a5b5c18a8e6f2d064e34bcbcff520dd5a0e0f981f91cc605e472f51a987da399c8d48e78837306e473a808707da399c73c88ff30da46a683787e10fca203494b8e6f03f207dc72f8e610b06493cb4141b987da399c47f81d9090a61b4738906f00721f843f187e9103221a446984dd1cfa394c18783091cd239ac36181b92351394ec3683ed1cce018c0ec9007010639840fa81f72f41137618b9796837311f432384851ce2525464684cb0a6a137496581b90442394c3439409088106e62dd81d901920b641e281b91cc217240d4876502060f5c0fc8e5eb0f74a9416c585d8c3a1b0c33848ffaff239f40548e790a1239cc47f87e130da41babfcc50d1cf15e8684c8e6ea1fb0e1473748ffa006206440680b707da399c47f8647201609ac1368e69042e004cbd08e5f070a39bc0f98e6321fa39e2bd0c1d9019603240fa8e611cf2141473a84290d86456e16c84c9078a456a47fc80d206e23fc73797011cf123fe0f981f903ee398c72f924f1cf223fc282857f2db639d2b80c0a9016e0fb473381d90196141473a84292db642640fa8e6125364dc43558e69043a5e825f8d2771c410fb61f698688bcf1eac3a443edb0da619c1f683fb81c203741f8ce63232e38821f6d87d03b20324736828f05220a0c7108e7b1cca017cc3d87e91cf2213c1f88e6f06164a6473a83ed1cbe07c4731841127aa405419d8e6905b639f4113970087db39b414783f11cde0c2c710987b0fd2213c1488e7b1cf21f9402f97f905063994c3e8819101a2fc41fd8e7d1cc607bc1f6924f066e4e3c16e8e731ef239a21f8d87d101a5fe40ec81f903ee4e3472f924f1ce62fc40a88e7d30ba3a8a1f6c1d903e207bc0f998791cbe39849278e6f07e20fb40a880830352179c813538d83b207e40fb8e5f249e4e3473c587d8fc261ecc34433b861a0ceac3dc07930cd5fe6bec8e652ff2619ac3cc1f103de397c8028e60aff33e5c71080370706037403987e1101a618c7368291072639ec72f90ef07f65fe4730586383e607e40fb8e6330c6397ac3bd7f51cdd61d627f907ab0e7205c43d846eb0e34f5c73849b7b0da38840ec91971cc605ec72f8e6d03ea0a3c150829b1cc2399c7358e650106018c18a841101c226dac37c8b710ed61b693b818503e2398ac35c2911ccd61962c5846e97e361940f98e6317e205e4c34cf971c4161967cb8e2130d2020c73081ef1cc605e4c3258699c4239bc18c81d91cda0a241418e6b1cca39e406e80370a1a41eac33c83b1cd561961fd9329afa239ea5f8cf971cf214340fb8e611c42036c9948bf087f720ec1fd5863a12639821fdd8631cfa388473781d9019239ac185907707060fea83bce211cde104418580db2fb2399401b907705b60b7473482271ef23dbc1698e730c8e1b0c8df8e74b0c7388406d8e6f107639ac390901d109a5f643f2906b1cc920ee1448e6c87f7036c208883b07f50cee390833aa653032c05e80c31c42029c1898319061a39a47378e6b25c207e40fb8e631cbe))))) (q (q (q (ReplayFast.packedGroup 6 0x2e427c80cf1cf213fcc16508d804606e406883f1019e144c73b4845821a39843318e67004606e473e884501a20fc40678e770a22143c7398e791cea16f42c0908ca2131aac4408e68a11b4a7cc378912908b39f40868e6103ca198c7338063010602c484697f90172409c45b9025108a15fc8848e730ca25b4c23851098afe043473081e5004606e473c8913252216ec2de8e771cea42542cc4845821a398404180b103ca198c73380632ff2200c4418801117239e442286510c9639cc73d96db091639d42438e770b7a4424738484581625b443558844a11b1e1c8464845821a39840f283eb0cc6399c031810f016200a4422508d8c8e39f40868e6103ca0fac3318e6700c6044408780b10052346c3b3861d108b2204734821d0796211415f86ad1cea4d9c0158023037213e428084c3212a39da422c083016203f44229021103e1fec0d4850b0a0e16ec7398c8d1ce922061eb82d88cc752dc331466d806e41ea331c111021e00a468d827f0cc639cc332c6650cda1d9a331cd1b0222043c014827f0cc639f4323810d1cc202c48468f971c422204be4917c9103142c07e802907e2037473b8e6b0a1e0a3473a8e791cf610742de846b110221cc734881b10fe4a549b2c4ad078a608a8becd1b0cc63e5c7108e7d0a16191c04187d4a11b346c088810f005209fc3318e7d004606e4067908d1c424d940798e76a11b008c0dc80cf01a2346c088810f005209fc3318e7d0a16191c0868e61010602c4be487d4874b0a1c73240b18052346c18280b122fa39f4aea827f074a397c08781110cc50e96182802303720e948be8e7d005202c4aea827f0e1e033c323908d1ce602dc05980fd2c965a0c03e8e212d1e05340bc846f1cda398c43d82830fd6604c732568f8b0a0542b41c58502a9592e18280290162575413f8647211a39cc05b881710f6161423756499cee49c40798e631c4205e483755d5816220ec735830b30ed42361d280b11a36423473a943d22fa39f2a1ec02b00523a8c33586bf06ca50f28bed17d01614236058908d30ee0d941d280b10056346c18c83111cfa39a433586c1287b50f4c2c5325804603cc861508d894a0e9405883050056007401180290372346c13f8ea30c3a46cc32f866d1cfa278436786d50dae39ec18c830d05a239bc73594ef2f7e2404140828b0ece39dc7328e211ee600dc84684631ce10e9605883a51cfa45f6186986687bb45f40aa43a581620c1407e802907ba146428b8e731cf239d4992827f07060e9472f858b227645f67d89686874b00a40588305264a09fc68d810d02220e941cf8e6f2baa45f2992c71707bb02c41828023005206e406783dd05b239a41838e6b1ca649bcc124e5386961c6a1eec305004606e406780b1005600740148d1b29de0f74331827f0e360d2c20198031cd5198e331964887bb00ac1e280b1060a03f401481110aca045472f84c91cc239d41ee86470cd639cc4878e7887bb09fc201932507b902c6053830501fa00ac00e8023005206e47338317062a0c241878e7d1cde39ac73490a71cee02c493090bd1cc6388472983c529de0f44730968305a64f141a08e650e3600dc73c87b50bf25a3c08885651cbe13240bc8e7520d6592c94a568f8c8e02dc0538d1b0ece464473991bf263239d426591e4ad0739e4733830f1cd20c5c73e86c31cea1aac18a8e6f1ca60f4473083c5061239ac0dc8305016242f4710802324c2398c05b80fd0b7a4a5440e88230fca220c256965f80123932729ce67061239ac0dc8305016242f471083151cde008c9308e63214e39dc1878e69062e39f405b80a7005600a468d82d90d8210341b2943d2d061c3473c811130b2397cb2f8e728163399c18b8e7d0a2e39d428c8e73083a39e401190a71cee0c3c73483091cd60c5473780b7016602c4056830501fa00a438982d305b20bac1e283d11cca398410c85bd252a207441187d3117600dc2f68e210bf2394a853c3171cfa06e428990a6ad071ed43608766a7831edc3ad86c6a537145c35f929a916705c402f84ff07e206e493b81852d0639b47318e61072240ec041816d005603f42bf90d5017e03d42068e6b078a4a4445988b7103602e4b8d9295061a39a473a93711cf94e360f697cf072239ba833c5f509fe0fc444b88bb0a421ffc2658e7b0b32121c2dd8e710bd617d41f881eb03ce07840f68e5f1cc2398c737810d2d06419c3f5889719da4e342bf93c0ad0705c4bef53c18bea13fc1f890670fc21fac458889720ca132c2cc85bb0bd14e360dc97c102d14dde02f806d0bea13fc1f881b91a36409c47087e5111e419c8328ced02e249dc26584290a2a16642dd8c350afe120c9bb816d0cae00742b29602a6ef017c2fa83f10372409c61a87e50b06419c72f817102d132460f0908090c7192c18b826b107a218cc30467986c619e4648524f80c2018cc0a8e5ea35714042858e77120239ca8d4c17903ba0014038517d862239a287ec1e900c20fc43f0800d11c20c5418598671ccd43ce01b90dd85023992851c8bb10f639c48518e7309fa60148a850a38bf60fc473c84ff03c2418c3ff85210e4639ec2658e7d0b32196c2dd96db0afe17aa676c3f10a3a39d467684fb0a41414e28c81b9064242f2823c3212079393606d89b7830a01ca488c6e708ca611433944f1810a0b747ef43ed89e2) (q (ReplayFast.packedGroup 6 0x2c4440c88100e924468da8881800e09a237cc6f90172397c07e814f10b71d1c5f84845a30e403a3a3d19702f6398a0aac0b91cbe018405880fd00562114190831d063e0c6c73e8e671cde39a40f4808502aa409c1f88e77091639ec32587471fd6123440a8e2124ee467a409c8130e8d211605c8e5f016203f401181b9019e42f406880f51c42398c0bc81dd029e4034410cfaf0006495237cc0b91cbe198e0f58e78895b20ec73343f989f639f473a866b287a394a0aac811206a05548918746878f207481a821d070a09a205cc0b101fa00ac68d810d021e0444730808301725f341e38e7d06420cb4193832b1cd639bc7348e6707f60f2c031866307f239cc73c929b1cea4a542828ffe87f302e41e38e7d064239ac1958e67021a39841968e6f064e39a41e5821d07f65f3405884ad04d619347368e7b054e388437c8171031e41bc73187e10822216c1fc46f981720f1c73e832b1cce12b41938e69043a02c405f83211cd609ac3268e7b065a39bc8548e6d0706043473083cb07f606e40b6829d1cca21042089171042a398a256c0b9078e39f41958e6700c60434730832d1cde0c9c73483cb043a0c8473583fb2f9a033404180b101fa00ac41a90352042206c81382bf0352140c35584ac8cc702e41e38e7d0656399c1938e69043a0c8473583fb065a39bc066810d1cc2044408780b11a36191c8c88e73253e208413543c781720f1c735831b063a39a47338663106a1be4323900a8df3198c41a80b9078e39ac18e8e67063639a410e97c501720f1c735831f0dce033401591c90905198e0868e6101720f1c735831f1cde0c6c73483cb063a399c10e97cd019a02c407e802b2042206c15f81a90d561ab4256c5bb099239d21e3c3c71cce12b4710805f021a398405c83291cde0c8c73483fb01fa5fe47fe44ad821a398405c83c71cce0ca473783231cd20f2c73791971cc610441fd8841050a39921e3c3fb2f9a043473080831cf214341e38e2109ba39cc256864b309112b61fd84ac89bb0fec32884ada69660821e3d7cd00c6043473080830162409c81288011fd606e41e38e730ca24c848078017000e0e0c23890070afe05c40b643c7af9a043473080830162079683d84dd007239ec2438e708173043473097c9004606e41e380cf0172398c93884ad1cfa615473587230a0203440f28e6f0cc6399c0868e6101062204bf240b9895a39f4bfc810d1cc2076c44088451cea12b473e802303720f1c06780d10cc6399c0318083016203f401580290172200440f88b926ce1be473486ab22b522064408e73095a39f43318e67021a398404180b10c9639ec243848b091e39e47388e7726ee3882440c4ad1cfa008c0dc83c7019e03443318e67021a398405886510a162202422c4ad1cfa008c0dc83c7019e03443318e67021a39840588507108a39cc32888819102398c0ed96d6910303448cb8f4b1c4121162568e7d0a0e008c0dc83c7019e03440f28e6f0cc6399c031810d1cc2044408780b10056346c42284830c8e1e1c3b3861d0cae39ecbdf91270dee076c4718e63206a615413597e91cd521162568e7d0a0e008c0dc83c7019e03443318e6700c604347308083016215fc73c81e70b7a02e445b85f0895b008c0dc83c7019e03440f28e6f0cc6399c031810d1cc2020c088810f016203f401580291a361ed43b38e7903ce211473a85050b7a02e44008803103e22dc7f58883252a17c41e2857f095a0b647349145215112b6355861d095a616420e8e72908b1afcaea45cf872239b21e3c6631cce173c4228e6909f207947378063021a398404180b1078e39cc28a85191cf239d473e81e70b7a471435688030fc2220c44043c78cc6399c2e788451cd213e4031810d1cc2020c05880fd122239f428b8e791cea079c05c881f078e4a52488c4f9021a398405886512f924d9a2e7c6631cce0434730811107e2423473b8e7d0a22143c7398e790b9e39d432885bd2072388406e80db1cd6398c2c08911198a05642979300a073465c0e7484583ca39bc4228e6d07225f3a422c4f90cc6399c031810d1cc2020c05880b91002409c401881f1fd6409444188451cfa40e428a8e730ca25fc427c846aa07304347308083016213e43318e6700c602e440f81e51cde03f40148e7520720b641e292951cf140e673a84f9010602c403188031106409c3f286ab110216f473c48b3883a11aa440c4f9095a107420d8e731ce2144473c8e7709123884459906e908b13e407e80290a32145c7398e791cea16f494a841d26c907963318e6700c604347308083021e02c407e802907d60794422908d22fa207c44084f90a32145c4018e731cf239d444185bd252a10741e59109095922068be881f108a42340868e6107d6198c7338111021e00a468d90390c8e4644739929f110239a294fc1e5016203f4015821d07964d9c80581a90a0620d42dd8e752042132435582be91031c344405039908a42340868e61010602c40f286631cce018c015810f02224a7c401888322fa207c1f580fd0052346c73c90391cea16f494a83cb1cd2220436086ab0ece12b420e8e730b1e616281cce612072575626484c30baa172281cc0630d561b0c81c8e68a53f346c73c85090a0a39cc73a929bb0b24a6cb05517d908a42340868e6103ca198c7338063010602c401181b90fce) (ReplayFast.packedGroup 6 0x2e472f81eb029639cc2c581551cc202c407e81b9064242340dd902f07060e1473781b1081906ee0aa8e61005600a404280871cd206ec73a41738172397c0f5814b1ce6162c05880fd07f60f1c71091971cc64de473d84dd1cfa0fdc0b9887487ef00a404280871cd239d41fb86c3211113761fd80b91cbe07ac0a58e730b1602c41fcc65103510fde0aa8e61029639cc05c8e5f01fa0f141e88e6f070a44ec42e83f6878f0fec05c8e5f03d6052c739858b02aa3984058802b005206a43288e7d078e02140438e691cea0c9c0ddc5170d860b640dd84c8878f02e472f80b103d6052c739858b01fa49dc43a41a9a38e5b54238415582aa137473e80b91cbe020c0a58e730162008c0dc8321211a06a406790bd01ea03e47108e631cee05e427e960d1cf106a626e8e7d0172397c0f18083029639cc03080b109f2145c4018e751cf221ec0d4415589ba39f405c8e5f03c6020c0a58e7300c202c473583fb07f2200c43d81550a2e39d473c81a9883a162c23441559cd60fec05c8e5f03c602c4041806107f2200c45d87fb2042055473383c7070a39bc1c181a91cf2199c73481551cce08740a58e730172397c2c581e3016200ac0dc85f10b7616f473a84c90d564492333c14b1ce602e472f84dd1cfa39ac73c858b07f6078c058808300c20fe440188bb005617c42dd85bd1cea199636184c8878f052c739980b1cd60fec33241a987f6137473e81551cce02e472f81e3029639cc05880fd0056033419683271cde39a41c283cb078e19940d485030b7639d438a84c889bb055473380b91cbe078c0a58e730162194428584dd0de639ac1fd8747070a199c73746f389ba052c73981551cce194405c8e5f063639a42c2930889bb052c73981551cce194405c8e5f01fa008c0dc86f309ba03441f88661019e39dc1c2850f1cde39e473a90f7121d13760a58e730a16055473386510172397c0f1808300c202c440088031fd621ec3a387d51cd613749908e21002e001c238814d200d1f5605c8e5f02aa399c736814b1ce6142c0f180b1010601844008feb0ca20a549918e648e8f052c739850b0172397c0f180b1010605547338651201d1bce0a58e730a16055473386510172397c0f1808301620e0c8078661829639cc05c8e5f01fa008c0dc80d107e2033c73b850f1cf246e473a4155829639cc05c8e5f01fa008c01481b902aa198406883f107f639dc735831d213a411c13f850f1cfa39e41c1828d1cea39ec32491b88cc30fe405c8e5f03c6020c0a58e730162198473e8e6d05220a3c73d8e210c921f52330c0830172397c0f180b102aa0fe40a58e7301fa00a4195827f070619821fcc14b234105560d180b902960fe4be8815487f31d1c73b81a307f20ca437980b91cbe078c0a58e7301fa008c0dc85131422033c731964901e61f84710880d02f25a3a3a3c1a307f20ca437986470172397c0f18083029639cc03080b109fa200c43d86f9b0ca39e2379c14b01720fec8468e6b051a05521fcc3f9265119960a58e730172397c04181e301fa02c4330c585205d0fe60d1814b1ce602e472f8023037219ec0aa832b211a0fe427c84fd019e39dc938964901f203cc73187e11cd63884406909302f20e0c83b43f98172052c0d1867b02aa0cac84686470172397c0f18083029639cc0588e6d051e1f547104155acaa38943378761022d052e05c8e5f00c202c468d86f90c8e0fe40a58e670cd6197c73e8e7b02aa398404181e30cc2200445c883b1cd61c8437b46618df2052c7338279004606e406883f1019e144473b415582260454332414b8cc2388437c864702aa0e0c05c8e5f070a1bcc73780a503c6052c73092351cd2446480546f38172397c0aa83851cde02c437c864707f219847108667070606e43a38e6b120239dc1f893670de639a23a3c6611c420fe437c864701620fec8c387f88de748d473080830ff1199e18f83251cd639a41fd93668cc3055405c8e5f11fe20840dc86f907f202e472f91971cc607743a393251cee0fc43238d1b1cda0a8414d82a71cd6399473d934b0de6020c73e8e610cce19847e547478c8e0c7c13c83251cd6399c73483fb307d0fe61fc8e2102aa02e472f874711ff39bc1c288219f2e399a3a3c3f91c4213e401181b900fa033c1968e7d091a609a1fcc0b924ee0fe4054906e87f303f405a80b91cbe1f8440683f902a11be601586f90e8e39dc2468e21090a39c401c80b924ee120c2bf8e5f01fa39e40f581511f5e23fa3a3c7471cf11e0ebcb81508e8f0fc428e802b0df2120c2b0857f0172397c03080b101fa07ac27f88211c42465c24787471cc639ec2ca860310ea586c83185f70f060d243408a0c904300ac37c84830afe02e472f80b101fa33140a8882110e9331605c927690b702c47b78e69010a41ea37cc0b91cbe02c407e84f90a2a144473c8e751cee07ac04383f10df221d440ac85b1cbd1be605c8e5f07f3160c73c41558172397c05880fd02aa13e428a85111cf239d473b81eb010e0fc42c1902e82ab02e437c8faf0fce331471088151cce0554735927707f12fc68db8e7087f30fec83741558372346c0aa831d213a24048d583f91ced20566628e210df23ebc3f388151fd602c44888bf11cd602a40aa4cc58df2205c44b9197091a12247318e771ce217ec67690a31cd60554829980c97e3))) (q (ReplayFast.packedGroup 6 0x7ac0f6983a8e8f017c043830d09f2422c83d927f006210847d5436b86d660f41c18e6b07f602c4bfa8e6f082239b41c983950716397cc0c91a9254d0dae0bc981682a70a0c73287e9109e1f8481b80b10e8e39bc0a98e5f0726239c1b581df1cc5054e3f090370e8e39bc1418e650fd2213c40680c11a3607a41b58383072a0e2c0a9857f0b0a5fea1b5c0d1017e0dac7b7981d1cd249c49ea8e628e8f02fc1418e6503720e3c13f8f6f042e60cc734472f81a201d2379c0b1037215fc2c28e5f073e05ba333c30907f602c40dc87e5206a41bc488817124ee19861c181668be31ffc2438e7a8a0f1facb6d857f20ce39e226ece5f03d24262238c6170c850ff67368e7b30d639ec1fb8e6b1cda0ff473183fb0e5e06e40318309054e0a747108e65006e08640c2917b20d60e0c3f087e9206e400c427826b08e213743238e6f306639e4734826d27a639d226ec185234511c619683271cde39a416f901487fb03dc1fd872f0a2611c42838e690fc240dc26e8e6706560ff2283d1971c4201d401c84911ce1137605881b92006402c85486470706438c72f83851cde0cb438d86ab210911c68cb8e2101ee1cbc28981b9064e5c3c39e806d1cbe39cc93b858520de42c4b438e7527a61b0c32396e930e10ff60dc806b0cba5a24143871b1cd23994355923c87ef611473d406f81b6398cbe083fb1cd60fc473b81b900de029403480db1cc661547bb95da879739e493b8e5f07f639ac1f88e77037201bc05289011ce602a41fb83cb30ca01ac3268e6687ef21dc43d8faf0fd6460c9c740a59c420fec735831d1cce0c8473e864b063639a48058839116e217c18f8e6f01b6398c05297c1057f02c40dc816902ce15fc1c18e7907fa244c41b83c50b760afa052ce5f24ee0fec735831d1cce0c7c7378385064239f4325831b1cd2402c80187e110723ebc0529183029d0f2e0dc80d107e239dc1fd8e6b208e39f448080cf1ce6143c91d841d1ce90dae02f8f6f275239a47328085062200dc8034229a06e0dac1148e6886d7141cc2782270652021c19783fb06d60a1c7b7839f249e397c47081e31cc20f4491982d9078f1b5c181436b90e2191c32f88b31ce508a63568229309d0afe0de8e60845348f41d241e5891612147388e2100be01b405881b91cce429c1148e7503ca39f40dd8e6b056246dc3f0900306d639bc15f8e632e1e39a48548383070a438c72f42bf87f6017c15f436b837201b40dd8e6b07f60cb45088e63057f39e4136c1e1253107961148e75010e01b473390a71c421214738848b0a2214740dc850704da033c06892712f8e0792136ce7b1cce192c283841b010e388401c81b9017e420c73782bf1cd20c6c73582b107f646dc0f287e103d2400c72f826d07065f3a15fc1b9043a402c35688352006408443f87e1057e3ed403b83c5079616ec93b8fe31cc108a60368e67214e38842428e710072122c73d80b1037208a473e864b06d602fc1e38e6b063639a48058839200622dc3f08e4d00ea01dc73180a5015205c493b8169042a39e42bf85f30bdd0f1e73d8e2107f646dc39087e9109e4e2419d436b890a39c401c848b1cf6144403681b9019e240484a80d11cd6525403a86ab0fc222f4bf34229885201b485384851ce2388428880b10372346c0dd82291cd656448db87e1206e400c1e39095098252548f286ab0d8639a410e900b21520afc3238383078a61642ae8789291208941b543c79c42121473881b900da06ec73591b70fca0fec19683271cde39a40428e79252e388405484851ce200e403a87e710561f8480180b5016e122c03680b10372346c28685051cfa39d40dd8e6b04525f6473382b104560cb41938e6f1cd24264854838321c6059c7318171074317dc2088204845706e4036850d1cfa06ec73585051cea02a42428e71007201d43f3882b0fc202d450890951cc652540c285f70d561b0c1028e69082242147374229885201b40dd848509161444156805b065619ac017909530b208ac114971f291106ee07c904682e74d5473341559052052e3f28e4c8163052c739980b016239e2089c8271cf502e614f8e20816305cc73380b107f6619a058c1551cc206ec0898383005205cc733832904fe48d473480850c8e02e472f81eb029639cc03080b120b5044e0b98e6703760ca405c8e5f03d6052c739858b02aa398408a8113016203f40148d1b2276205c43d83c7205e021404380111cd239d423883d10c8e410c13f86c507421d9a1e3c14b1ce60fec84686611cd60fdc73e41bb82e6399c0a58e73004606e40dd83c701a20fc41fd8e771cd6411c18e8e7d0cc20fde324828d1cf50f1e73783c7029639cc07e80b91cbe06ec89d881710f620440b98e6703d6162c0aa8e61022601840588029205e5c1c0088e6908e20c8c323827f0f160eaa1e3c1bb029639cc07e80b91cbe44ec40b887b02e6399c0f5858b01620a24735846907f6004481741bb82e6399c05c8e5f03d6052c739858b01620e0c41d8e6b1cda0fec14782831c42399401b80750fd6216c83d887b0c8e4d4a0b9c1731cd6052c73981bb1cfa194426e80b91cbe06e41fb83c70cc20e0c1c2840d1cdd13760a58e730172397c07e831b063e39a47378385102644ea1fbc155036239821e3c14b1ce606ec73e86510172397c0f5858b016206a20ddc1731cd6) (q (ReplayFast.packedGroup 6 0x39bc05c8e7300da06e427f850d0a0a39dc73e8e75065a404a114c0b91ce601b40578e2100de064473380b1037208a40b383831cf213fc28685051cee39f473a9013064e39a485490030fc209968db84851ce108a605a80af1c4201bc0c88e6707f605c473c84ff0a1a39dc73e90e50cce39bc4148e6d031e0e8473140b9816206e405c80b5045209942bf816902b605ba05cc1911cce02e473b83a500de0c240578e2107f61f3a1d2c6510749099611480690796140c1328e74879702e473b806f0322399c18483fb03520fe41d2c64d07fa39f2132c0b91cee06e480980b91cee01bc0c88e67061202bc71083fb1e9639f41fe83270c9a39a4805883d200621ec3f0846d001246d2114c06f0322399c18480af1c420fec114864730161f3a114ce5f00de06447338309015e38841fd805f045239f4328850b07f20d247f4900f11c2001c0a69372845302e473b806f0322399c0578e2107fa19341a490691cf102e6232806f0322399c18480af1c420fec0dc97ef017213f473e87cf0c8e193473d82291cd20c9c06780691cbe198c13280871cea1a9c9e9426580be2384813907b20f21f8481a800720de053413442298322399c0578e2100de5fbc73e8465017208a4737832d04ca198c8b98e5e84cb0644733821d010a13f40578e2100de0c241fd805f016206e4470902720f21f8481a857f20de09a40b8814d04c908a60c88e67043a021427e80af1c4201bc18483fb00be02c40dc822911c2409c83c87e1206a15fc837826902e20e14132c1691cbd08a627e80af1c4201bc0c88e6706120fec05881b903d2397c1148269107a400c3f091b520de00240b881690afe4622114c1e91cbe0e0c91c419184520cac73e806f04ca39dc3918501064639a404283291cde0c1403583fb015e38841d28e65043e5f4c7398e79015e388402f80b103da61d44708031111e06421d2c08500be00dc16e821b00ea1f843f49037109e48f482783f1066e0fbc37588e084cb08a41918e69065639f403783fb015e3884be88e7b0e425f64732902d07e21aac356884d1cea1f94b748bf0845301ac0dc82651cee404c73a83a5045239ca1d2c2651cee01ac0dc90c2845339e4281808704ca39dc035806f07f602bc71083cb1cf60ff473e830d045241ec01b83a4845302bc71080b103721f540f681eb1cde397c11481670fc20eba1e5c06f015e38840dc80cf0a2639f4324830d20fa0f261e58e6c84cb01ac037832f015e38840dc97d11cf6033c1e487f91ce6212473e82650a2e09fc73c8e7507061f54c0b858b07ba5a1c002887b0fd6601a1e4c0af1c4239ec03783fb016206e41fb8e730cd614542408e7d1cf239d413d827502de0f243a343f78c8e13e40578e2100de1c941fd81b9109239f428b8e791cea407c812887b11261fac3ff906320de17cc731817104290fc618397fc87974e341e4c1eb1cbd01be735806f07ed0afec1c8e6280df12b403781b90c96193473e8e7305730c84860406f815e3884037806900d601b472f83cb1cce39cc73682951cca086401b80750fc221c4801826b016e1be2052c037212101be25682b91cfa02bc0dc806f214a033c73480a5063e402c73788392006217c45b87e1015e38848378171057e49da037c317015e38840dc80cd09f201bc3e78e731202145473b8e791cea1c7cbee886303ce07b410e8e611cde39a41e8928b04323992037c0af1c4201bc1e542b9815e38840dc81bb064239dc06783f109f2146428b8e731cea39e480f808710f240947f591bf006e39941408e67252e402c7378e690e264a2c1e883cd278906460178421085239c4b5f8e74815f6004be581911cfa019c0578e7701e606e41e48511019e399441097c31cf61c8418283fb232e398c325821904d63ef481a82dd109a39a480e83251cdd0646be18067015e39dc07981b90792144406783fb065e465c73180b106560c9c1968e671cd239bc20897cb1cca0aac41f884105720e0c1c28e5f0322059a1e4c0af1cee03cc8cb8e6300ce06e473983c908d639f428980cf06560c9c1968e671cd239bc8059035109a4f54c10446b9ce602bc73b97c31cf61c84be58493191d0f2607997c31cf6019c0dc864d0c92399c73e832b207902be41097c31cf61c948cb8e63015e397c1e48851112e418c73c43c9a32e398c058901d1cde39b40c8903a815f0c241fd97c31cf6465c73181dd015e39cc27e9704815f0f2405791971cc6077418480632f8639ec39283fb210239e2057d1971cc60774184806307f65f0c73d8087015e003c73a84290a2a05ec3ff88932c3640d42bf912104d50f268cb85fb1cc5044e27e910c817339cc73380b91cca0f2473e97ef1092044a05cc30900ca0fc427c80b103725f8c73e85171cea39e4043841d08d65b5c40088e1204e19347f587e1204a39ec234980f0706220405c446b816206e40f081eb1cc6397c8cb85811c425a1c43c887b1fd61fac837888102e219821e4c32f30125f5a132c32f1cfa145c73a8e79083a021c10b806507e213e405881b904ca087c1138e651cd20c1c16e881309e2200481392a30e4a211c812923d08d211ac357980f0b12161c2c588cb1cbe0f249bf48138faa469a3fcce6b0e4a0fec28c85151cfa39d43fc821f044e39949358e688ff3145473a8e790a3239f41fd80b104fe1f543a398688fab) (ReplayFast.packedGroup 6 0x3de4323865f1cfa39ec390833905b63f0435586f082b702e45f9806e829f02e41c1814f1cce02d40a98e5f00de03440578e2124ee3fda0a7c06f015e3884c0e8e7724e203e41b58e628173056c05c814e82e7086cc19414f82e60644733814f045639ac0a98e5f00de03440578e2100be401c0188005007200dc8068e711cca0e0c1c6414f82a6397c03780d1017e02bc71081b9010a020c0558003001a39a4730807307a21f844069145029d06460a980af1c4249dc0b981531cbe0994331819100dd09960a98e5f00de03440578e21010a020c0558e691cc24e4c7fb422b82a6397c03780f51cc607740c8c0d1015e388402f907482e7054c72f806f01a202bc7108e6f03d2064473580f51cc605e40b99867032301bc06880af1c42017c0a98e5f1cde07a41159027206a23843f081911cce0e1448841918322054c72f8e6f03d202bc710805f00de034411588e10fc2099473882bf006200dc732838d843e01bc05f80bb015e3884058827f0c8e00bcb0f84211cea41f473942bf82a6397c73781e9015e388402f806f01a208ac47087e1071909960578e21007201bc06880af1c4202c40dc83cb00e649c415f422b82a639bc03780d1015e388411584dd1ccd08ae0378e6f0456398c93880af1c42000c0688e6d052239ec39280750fd2213c207422b815e388400181531cbe05e48d141919cde0644733822b04ca39c405880851cd2089c0438e7500de02ecb508e65001a0e0c0a98e5f03d203440578e2124ee09a21c6c0af1c421cbc0374269829e3fd4835426584560034001838302a6397c0f4806f01a202bc71082651cd603d47318179254e01ca132c22b010e39d40428e69001a0e0c0a98e5f03d201bc0578e2104ca49c47318411209109961c181531cbe01bc06880c11a360994406814f02e239b41c5839504d21fa43f5884f112e0a4473d87250ffe148c19c85f309960b6c9fd897f2aba1b14b09876684d302bc1e58e2084cb02bc71087e1079508ae0a98e5f03d201bc06880af1c42017c47087e1104a099411583cb1ce109960a98e5f03d201bc0578e211cee49c407c8e631cd61044743422b82a6397c0f480af1c4201bc06880bb0162346c736838b072a08ac3368e648457087c923419182a6397c73781e900de03440578e2126aa056e40a8153832222c4037815301ea398c07c8e7702b615fcc1a41a983c24a420c8c7e100de054c07a8e6301a202bcc154153815e388473581911ce639e40a987e1111e06a473b84ff0bea0f2c2f88e70835301bc06880af1c4203dcc148e6282a706447398e79015e388473581531cce01bc0688667112606a473b84ff0bea148429285f10ffe49fc3918e711cf639d473e83cb0cb6141a0d4c8b102b606447398e7902a6399c0578e210afe01bc05f80f71cc607842fb822b0bdd064673581531cce0c240ad857f03221f84438900303520e94135801708d906a60ad857f03221f844388e6b02a6399c18480af00de400c0588e7701f613f4234801704d20e0c8718e6c832302bc710806f01a202c40dc8191075e059a0c8ce6b02a6399c0ad857f070639e418480af1c4201bc284819103c2398c9389807122200248c4883c832301bc06880af1c42017c0d483a5032239da0a9c0b10372054ca5b8166832341e4001980682a739ac0ad806f017e02bc7108d1b02be054c739858d0b1e3f6c73c827f1d46191c32f8e7d1cf61434186982f0e425f6a0a9c17100de03440578e2121ea056c0b88e6b0afe01bc06880af1c4202c44388e6d11ce0a0c07d96871cca39d483581530c8e11bc9eb850b1ce239f4b74926f0d8639a20adc0b1037205bcc0d8265032239cc05881b902d201bc057815b074a083407d415b84ca39ac18480af1c42064473980b1037205bc0b4815b00de03443e74265816206e40b782650b9e39ba132c06f032239cc05881b902de05a40ad8171070603440578e2104ca399c18a917b1cca0e5c326838c872f01bc06880af1c420c5407a8e6303be21121c6c2991cf5099605881b9296e05ba0c8c0b1037205bc0b4815b02e20e0c03780d1018202bc7108d1b032239dc93880f91cc60684735839307220e5c1c68e671cde555418481df0c8e5fca0c8c0b1037205bc0b4815b070601bc06880c1015e388468d81911cd603d473181a105120e441cb838d1cce39bcaaa831503be191c42242298b4616a461c4191815e147405881b902d201bc19797c101f501be03780b9879239e2037c2651cee08a405c8e7300da01bc0c88e67061202bc71083fb016206e41f78e6907ba39c401c83cb20f6461c3f08087001e191c80188b11cea5b6c13485150706496473783851cda397c871983687bb0fbc7348229017239cc036806f0322399c18480af1c420fec02f81b907ba409c0438e750a2a033c1938e7d07e2191c8c343f1817239cc0c88e67090e0d243258e7a87df08a403781911cce0c240578e2107f6017c042902707bb02bc710806f0322199c73343cb8072601a132c229017239cc036806f0322399c18480af1c420fec02f81b90a220f2c06783271cd202141ee90270fca09921eec3cb017239cc03685110372033c19697e11cdd0f2e73e80b91ce608a403781911cce0c240578e210916199c73d88e30e42192c37b43a18c96402a114ce7900de0644733830907f602bc710822909ba)))) (q (q (ReplayFast.packedGroup 6 0x80264dc1e32de90ff60348221020a015401783251f8607e48f083cd22060ff40b44c8f83ee49625d9c3270d8647825cec1ed25812e260a0812f27752dee2f0813723d9294e34b96b887e349945d983f1173a294c2d48b7a94a7323c5c48c9b1f9e294a64dd26517660fc42d78b9c991f49945d983f10b462e72624c32f0a3a1cb2505c5d71415307636e918e982b389c29f4bf38d4a53925f8c6d90d325d1a5efc4a3225612825eec87b02252f4e22b85788dd71a843754bbfa4fa1e525d2c78d08fa2e921f8c7c507e12ec62288bab8d4250524bec5d90c0120e63b591ac87e31774300851d15ea0fc42ee86010c0a5be44be887510724fb45d9483992fa1774b7c86050c0220e443ac513032120e62ee8605219e2e2410785a714a50fc65d889070f761ef441c8bb30ee21b9c1f8887495eb150456a4ae788124c3a571c8b31ede0f52564cf491d620b847a84aa784320ba406b803d21352836aeb84bd1d8e033a367c70d23661b3c36b897e93671e2cb0849a38bae06d4a8b49918c3a188416c49138d365caa487c451240924062ef8574907f20fc7418e8491ff03d410a48e7859e08c2471c40315c9232e36c863e91733c6477181791ca122ce194827e913f183c33348838daa3e2235ac6a9110616a435a8af6913b04d48ee46b5910616a42f996b10d6a0f7c564954b15cd220e4418ad90be65e94b5883df2a962bd2441c5f307ca5e92440c3e115e911c6369847090f31dcc43ad27b0e4d218e01f843b2dca02323ebc0650fad08ae115867090bf17840eb485d83ba080242dc1812269214e0bf969090931d8c1b2836325aa4d0a422c7870e2e1eda41fc0891d063b741748ee6907704fc09693ba8d2b0de493143b98d2a0ee205ac5b3113e2284438882908d202d405482008adb14242fb858108d215b42d948398f0e1eea41bd10f0f7520d60fc8329081905560aa9684904f1414933482383a6013c0e8482180aa01440ea481fa3765a1a40ac2731fb1204e21c889c9003042ca3b425d93de09741d247f98d9a0c0428b93128faf5e7c28587d68fab0eecaf247cf93de19023a6c6d705920c023a3c51f0e4d18be46088530e9a18ba397c6db0f963dfa283c13f0a0d1be636e8251289d1bde09f92028de71bf43dc46f18f865d9a375cae3096627bc96a95128d5f1c048a7466dabea0dfa334d2bb0c81199e21c862c8cc711749cd46618c2a1a34a8d42138ee6162466f877717ba1dd466182130bdd162610990cf0eea1ddc5e987710f8a1ee42c48c488be30d1415645ef88fa173e13d940a8b1f0d1c36e90fe8b1b093c8bb45878dc60c0a283c25b2405084e3ba85070426330c23e877717ba1dc4a298aa70b5a16442aa8ca684271c5c38c87770ee2161c4c8959722e211f42c9859103f245cc2b08f770426059a2c3c58722e21dc423e859325be0e7c3b090ac8b0f1c6438b85870eea4bd42c4c40307be30522c3c77518921f143bb9171177e102c4d98f7725ed084e10986028a0f1dcc3bb8bdf19be1f14a4f8c1d18b512b69d184ad0b5a16bc64d44f180d60caca5a44dd8a1e3fb226ad7792ef9053e0a78ea91d2e0b7475044ada746333c9d185ab194911ae2358ab32b122a5a240c3612c7511b62368eb9030638e2236c17d02ee38b2235c46b2b162a32235c5a927dd103e53e8a810b522a1a1fec6232a810fee040830705c23f7a1fcc67d0c1e5aaa1fbc4a709aa4ada1f8cbab0d022ec21f7d33d1c890f762aa965887930d7c0969206875f113cb7d43a58dc2190a1ccc809023d0e5e0819130872b10d4a33438d828653821c2c2330c61065eade819686d71b5c16486cc857f1b54371853e84cb1b8caf3422b8ec61d6c1d441e58dc2094ca1641b989fe07b44704191865a492a0b9c0672bd1056e271941882a713fc06c84cf0b7a069c411881f11061fcc25480090119053e0a78f4505c63caa0a7c2e905c23ca207dc1f72c7102e61909194816313849058021295102be071917480df02e40b98e6700de39bc185986680df05cc733883b01620e0c0b98e6702a6397c0578e2102b6398c0bc80b9016e01bc0688e6b01f60c34183814f1cfa39a473983fd1ede268c33d86470cd239d475b932b2fd502c60b98e6702a6397c0578e2102b6398c0bc80b900de034405881b903ca39ac183830b1cd239bc113906f03221f8487c8e6083cb05cc73380b902a6397c03781e51cd20e6486e41e583ca39bc0b98e6702a6397c0578e2102b6398c0bc806f01a202c40dc82270322398487990ee83cb01bc07c8e7702e6399c0a98e5f015e38840ad8e6302f202e405b80b301a243cc03987e121fa4d3a0c8c3d1246606f42eb97b682e739b405c806f0176429c73b81531cbe02bc710815b1cc605e405b80b301a205cc732803720d61f9c3f5882b112e39e42fc906330ae4c620b9c0b906120a54735415b817201bc07a8e6b061639bc1838e69061a39f41848e67016e053c739815b0fc21bccc18415b80de03d473580b90612399cc099824829f02e41858e6f060e39a41868e7d0612399cbfa8f78817301bc05c814f303a49c20a7c0b9015e056c03780fb1cc6602c73981e5304a054c72f80af1c4205e40ad8e6b029e01bc06880bf037241ac3f087e9206e213c0c88e6927aa05cc73741918fd2213c3f088bd02b639ac0a780b9301639cc03780d11ede) (q (ReplayFast.packedGroup 6 0x24c4497868316d519de2ec8fc70cee532421a89e9125924ee01187c91292248c9a4894900461f24491805d26d2050c49d4949acc601743e490dd026a247a3e4c05d0f361f244a48985004624cc09a96212ce51f2601187c924e6167c49247c98b521f24493493bac4224761ef891c8f9301a4033820f033d008e03480670046006c0b887c9127615a40a3846c92771f2402e891f12761f249a489490b4e25aa4a4c3e500b924ee02e87c90f3659c248fc3e512c91f263cd891f27061e6c3e4891f0b42279a48fc7c924e624562d685a713b11f260348067028611b21d3c1430af21d941be405d8f9201743cd89c880bb0e9c35089bb00ba271448a89bf0d02183c48f80670f9201ac11982a9127618b421a832f0ee601b424d851d2ded24ee3b9805d138a1a047c0491f80ba271434096c4874f01744e28915137e1a043e480c5017601b40358067074e0ac4119832f069a094c4dd8ea7118223b4957872c922b01744e287c9018a02ec036806b00d2019c34b8673211e1b9c158832f069a07944dd890913922454a658988922b1a0c3bb8bbe80bb01744df869100d601b433987c900ce0ac439984a0874f1f240358067055d099e36e8a2280bb1a9c02e87c900d6019c15782b1068e099c036806b14c1099e49d966b0cfe26ec12b910c80bb01744c48267132e256a133c7c900d201ac1d387b526610176b3587c900d6019c02e867b0cfe0abc15889bb068e095c887405d8f922454036806b00d2019c02e86a705621ccc48f82671eca3d847ad8ef51cb207ac2c5850901be41e248fc06b1e7d1f264a48fd1124e1f241dd89c90b5e247a4a4cfd1124e26bc4e29669137e01b403389490d462724353849f086a4bc44dd845513553f464d78fd11389443e49d910d87d2256a884c6e90e4d43f622a8e84935716a44d549af935e27243e4c77f24e61aa41e083bd0f924da24d7d0fd137e1a5c87e89bf0f0e4424036806b00ce19cc99686750dce26ec306936b135e1dd47c19337177d4426036806b0cf61a0c99689baa1fb43f43739109124e1f1486787b7135e1d743e2859f0b4e26ac48f85d92796065430251098b46598287ed6610b46249c03680690b2626bc3b986810f2a242c3ee87c50e4e147430085d90b3e26aa87cc60f0cfa18b27e8c54100ce1a9c7e850f38eca1594878c2cf07b543be02b9534a1d71b5c1648a0507b21d643b187ad0f66286a871c76707a65bba86ec06700d20672193c6c70d9a0c9cb7750cd864a3de2863c4512ec1431608a9516a1871ba4824d0490e4d430620597a2a1671e249ca46f388061bca587d59d162e167c58750a78056008cbb6913722ed23ce26788f2a1471e843d486009d4b428c75680e51d49428e06b80d91e9d0e761ce815f2122614a1f6d78d00220fb2748c081010e3a4284ed87302a1413e2fc904ea137142c2375099810a02040438e9e9e4717642be4eeb9ee615ea3c2d5410f0911ae256846a9daf15bc2b64ed19da23bac79184111dad424e2a88c3a887f15bc021843e9da317dc7684eeb9dd617ec7674bc78f8a2f1a848c7670acb15942b1802ea11b077439c508b88461144b3e84c2a10b14043918524a107147cab0872ca1031f148b7860510ea1802420c7730dd2529483e96c5177e242c42087dd01ca1c9a83ec77323ad41de1b5851714353906197978499df3dd46778cdd0b3a3302187c21d061e0af2718d71d1c82077471850758dae189416386c88f0705f43c1506d85924062834c59f2b9d419e28b933ea0b7020c87850538b06326a827c4fb01c609b48634e3581ba38d48db5049899a1ac2823c76d22b140f609381ce97a301342314bc9873e22ca530cf692d3a3cfa52ecbc917a229842cf8a5c97a316842d68bda9793296c5e485a717a140e61f395ca964f161479b4b23964e2cac33e8b22a0673ec464d502f806a036c0bf8072a05b02141839026a01f1f0cb3d500d8eca15642ad959123e5401e04f86e320953ffe28b93109ffb0b1c312964c9fef057c1db91f69fdb1c348d94febabe200bc312928c9fd3145c2604fe38f121eec91581f3106d3f669af94aa9fa301b42504c35810616f42828c349f97090c128802e9f8f15549104ebf9d7e599c76c4fbd8ec60d94a554fb58b5a58ca18accef0b563302188c31506223cb27cbc33f21653e268f285c69eff1bf48624f798ebe1d643b2987a9ed7043cc2d4f4b8ec61d7c3b292a520864224338413b87ca0fc2095c12b027600ba653c1db194d1b3e30e86ce90eb03dc43a4c1591063052429c1db10a53d2601c81549e8b1424c324f2b81c64f0a794c69729613a1e0ee8e869dcf0214b8d4edd8ba252ca37fc6d10dfd394e0148e529dab1334c284bb18dc62ec275cc4fd22a116262f98588906b0e7c41a46f38f861bca75bc66b30992cde16d8b36817303e405c4a098bbe2822754c3bb2ea93a5e30e97209d0b185cb854e83aeb25dda73ec0332dfd39ee0c696e29cf31e347b54e778a1e484a73ac1772d1939ce2c0968a9ce31b44b3c48458f8a211248bc5d3122d39be36990cc9cdb1e248bf4e6b81025b9a734c1f51fc5399e3c8931e9ccb17748fd4e6386ca57fa730c501298d397e9d990ea9ca70074a034e4584223f1a71cc0dd237d38b60c290329c43176c8364d1b8b8a523a676d36f2c31337e76a82b0998b01547e84ca781aa) (ReplayFast.packedGroup 6 0x112e201844a928b1d9c4a0c01b21bd24d600d9081248524ce386966c9263006cad1492f880a1c543dc492d8da2403a494c70d25d9249e36b87ac924700e406d924c923f06c481e4609858a178c04f891f084a10bc304491f803658dc01783d12c85247600d940113820b142b2491b8c3a1c3436487a325d91fd6b2081d688931124480426981ba09a215dc03d05c6086c04587f50575246600d813f2bed21963e593fe8f9304140b4472dabfa05a2381c4190875017602e837e8cef050c8f987650af110560a183c1a3e61d942bb40c7a42a14fa062c6d70d91030e3b685d921cd02ee374952e80db1c6c3db406ba0061f848da406989fa11a2012c6810049019e2dd84c080bb1d942bd4023849e47ca00dc02300ba1aa434b8a210046017400d869724e627b200dc05d0d2e008c00d85a71259017603680670942030c036806900d6017405d87870cea4d64b3a932f0ce61b9c033851d018a031c4f889eb12aa127c393843511da230497340c7803601b403387750b4e24bc494849f0d06181a062c01b0cee24c2061c06d00d201ac02e87870cea4d643b096751d1e006c033893313ee289c24f84a1086a5ba428e806d00d216942d0892713ce14d42ec89d70b8e27fc1fb84a70b02160c77d405d8046006c4968e8f144216b42d3805d13bd02ee011801b0d4e1c0c747892d1236288202ed34913d9008e02e8e8f00ba10541e08a192a92019c03680230942147424f84350c1e191c00d806b01760ab412783c3130a0f8499989a681770cbc1a38a2b10ca4b4c396405d87820174354954700ba0f0435480230546006c499806900ce02ec2098e3681770f0435486a71456008c14e82a30c8e017406380c50f9202ec38d930b2ce502ee00d893300da01a403380bb023205dc0c18e2b268238ea05dc0c3003602ec10a85dd004601ac034891d1232247c75e8ee11dca3bb40e3803725863a2248fc0690dd2289c36b830321ce071c698491980d2019c48c8e3e923b030c00d80bb042a1774499806d00ce05f448c8e5d0b0a433c4fb491980ce1ba451386d70606439c48ac1c719f11f262c3801b1266191c011805d018e02ec036806b00d2019c3e49361122a3b3c7668e331da63b2c01b92c30ca23a0476d81cd1fc21eb487387b3124e1524768491580da019c0be8e470b0a4e0a3e4c06900ce3ad471981771c51105635083c100ba01b40348067093e1154747841513ee4d64b959546882b279c00d85a112650f061e0801b082a1f2435089288f93105435083c1123a4d2448f44158ee601741e084150f921a043ca890b0fba031c05d806d00ce127c250851d1ee2246448a891d089e152439386e7219e247e2d389ea923b16b44ee491587821dcc20a87c900ba1a043ca890b0fba019c03684a10a3a3dc448c806d00ce01743b986810f2a242c3ee84a10a3a3dc406280bb00d624541a682ad04ae24d248ac06d00ce127c22a80692e564d6448a49198d02006c035806712522464a088253125e0ab41978024882b10541e0801b0d4e246c494891d08aa249c2d489229237246c48ec06d00ce569a3e4c01b00da019c4988a150d42127c22a85ad13c9105603680670d4e127a1e0c67f0c1e529448288c10782105403680672b3e1f2424f849b0d4e275429a891b8b5e249a3e4d4a5120a2304307867f0996199c3e44879828653ca3e4c0c7017601b4033849f09361a9c2a489e51f8e19de2d389f4882b006c036806712621a9c73f849e8783017401194a5120a2304307867f0f26006c03680671d4e18b4119843507820f0c20a832f066a126c28e88790dce1ba433b8919125e4c2c48e46778b5e249c2d387c5219e24544a289f10bb21b5c51144158ee6256a1e0c023294a2414460860f0cfe18b421a806d00ce126c28e83b310f21b9c1e0801b24e64da21e0c78b2485006e01183b7003500963b98024877f1ba41f840258dd22efa00dc949004601741dd891f003601b41df8023053a019c24f867704660eec1e08949123610d4012841523e1009602e967100ba1ddc01287c925060f944ba4025943a4a0c507401b8036008c1dd83bf004a252448d82630dba1f0c8c793389237008c1dd829d267201b403392cc90cb1a0c33e8a208f934bc450a44158ec21d74036806b21590efe1df8941068e26221dfc91b1292008c20a83bf026a0dfc4f3876523e1105648d87c91292008c20a83c113cd105602e806900ce04dcab2819903fa083c493841510ca1f741f289851302420c4af441580ba10541f283eb120e261248dc94900ba031c05d806d00d2019c48d9339026e55942f091ed0332083c2a484a10d2e25924a0c05d12920f9c4a091f10eca47cc49ac3e512691f2601183bb0f920cbc4a4805d00d6019c15686970d4225961f2897912ea2594ac992f0929325242d48927131f083c4c6c5dd2455262603580672b09161e04f85868f9301743e4967092d71144742495b8d0201b403392f12cca5bda4aac67b0d064cbc4f5494980ba1f2401183bb2ce124ee3e29544924b3fd464d491b8776008a3e4c3c1004519de33b806700d2083c0cc805d07ca04d44aa4677924e19dc4c79349131a49942d489948cef249c2d192651329008e02e80230f922524491867707ca0e9c48d46778f36008c4a489330f92248c49d8677124a1dd421a845512524bc449696692cea))) (q (ReplayFast.packedGroup 6 0x47be2058409195547763b689ed1ec146b622b84a3009215f28d5c285093932ae2988545019d254e2e387a90ecd10064a98caa87ff0ffc20080ce813b131c229809d20952bae1f38aea9f431e9c3d08748971305148d545e78bc22e222a3c7cb2792151c2f396f89e531eac3d28740998b33142bd4b259d1608aa2e7c5cf148e169c5b845cf8b3e16b4524455f88f619ca115c22b0abe1a0c33f8c770d0619fc1f295bb0b1a0f9c59243a9888a00ba115c22b0cf6456c3b0827b08fa423c2f78f292cba173c38c95dd1f42033c03d9493093e03e48d6422b8456157c341867f19ae0ea42d38aba999b19fc66651d793e253aa8e1c3e52b750ea611591c30abd08ae11583a8a38f0f9453c422b84562f1c8c8422b8abe19fc341822b238e2aec2d38cd6a38f157c11591c38cfe1a0c1da95bb199b0f9463b49fb88ae27ea5c4c761171215da115c22b07512ac68e18ccd0b4e2ac28e1c5af0b462a8a8bec27b0cf645f415743a98abe1a0c1d491c2a38b504c5be51c384f61e3c590885fa3860f941ef8b4684571e3c13d83b7233e560c33d807f055e3f2cbc1822b278e3e748e2813710bd47163c9855f0d0633ba8e1cc0507c22d6a8ddc3e517152e8e3c891b88abf2e8c3c8855f2373177449a51ad80b20ab28d5c131005d46a63e2949ea34f174449a51a38ba218128d0c5a70b3e2a3a115c78f063e0c84115519f86ca595a5d1cba319a6157c8d185a7156d2e8e8cf868119a2157c63691a1156a0f945d183b32d6a32d62d68cb4a347083c1db807f034204dc2cf8cb6a343083c1db807f034204dc2cf8cb4a33f157c4228bc7232f283c4c65195a8de2dda8c8c7c50bba53acbc389f0a307293c1f28a729cf305047384b2186c250e420196230761157e2af8b21076a2adcbb681430b5a32da13ec27d2c8d0ea63c783b506b219ecbb690a7076645dc13d89f707520eb473c960e9643157c5d3855f2ad9251638c8717019d157e8c183b506b21dbc340976d214e16348bb813f13ee050cac18b21196a464466887910abe0f8c61389450a7d464634085a11569460e8c1917b230646261f283df1685461e0978eeaa2f745ec5ff4aff87c62bfa8c1c6812ee60d8433d827b132a173ca0e94392af2560c29f969903623f2c06785f180fa17c28bec5cf2b0609ec3c7807b00fa38fc1d483ad081245ca8bdc3e116a9173e23d87170b9d45d67319610a2b709eca8f5159886a3f1a29dc7cb0a76176c305514f82863fdc9e55145826a0eec0cd513b813e178c0e951378db64d5a388c5dd041e0744734819a8e1f1c3c38880cea2631c3c98a85152365031e60e876d0bc2031a4d5c7c31355449e37e873e907f20fc0be8e22a24b22fc46b956ea24715ec02e855b0ab2096c124802ea2431ef40f993b4a233037c8df510f8f0e1c343df510d83e205b2879ccdb22dd1fd63fa81d4a1bf336cb9250dd826e17843e2820f03ae182c81f94f2a17f050cb104c4998923e1215bc2b70dd2540ca21952e978f10245e3500d8efe40349f650ad84ea4c9a852c1a1033a081c0b7509583f2166a848c71b0f7d065e14f8196a10755d4b6f508182865db283cc0cb0e350e762f0975c8037006c1ce503d803643ca775c01b1dd5404e00d941ea01f006c848456580361592806c01b21011e1600d87849fd7006c7f54cc5803633127fbc01b20193f2e00d8fca9f2f006c7cb412b803604aa7ecc01b1fb13ef600d8fbc9713006c5c44a0d8036283243ac01b10e9323e00d8c8e9feb006c85f47cf80361f3a424c01b109119b600d866c84bb006c12e4801803620027f0c01b25ed3f4600d93ba9f43006ca51483b803620ea357c01b0d5d3e3600d90129f03006c9234f7780365a820ddc01b0375064600d81909ee7006c9e74f7180365ed27b0c01b2c0527be00d89ee9df7006ca1f4eed803652b2772c01b2e053b8600d970e9db7006ca844ed380365b82383c01b0e0d284600d8a109da3006cb4b4129803604a2767c01b23f11bae00d86ea9d9b006cb1b4ecb803658d275ec01b28913ad600d95aa9d13006cafc4e818036587a73fc01b25d139c600d95e89ccb006caa94e5d803657d2295c01b0a5514ce00d85329c8f006caf74e3f803657c271dc01b25f538de00d90949c67006cac84e2b803653ba714c01b29e1298600d93bc91f7006c47d4a2b80364b52513c01b25c1288600d90a4943b006c92c4a19803649821a0c01b0681285600d91c2941f006c8fa49ff803639924fbc01b226d093600d824c93eb006c7c640cf8036033a4f8c01b1eed00be00d802e93db006c7b949eb8dfa1f0c50d875b0f6d27a63b7872e93cf100c8b849e58dc643b24efc1b528712776311954c93b30d842018ff693af250450d49d59f42220cae049c9ad9a57142e549c58dfa1f0c7f287b70eba1d6c3c585c9246a39c235fc6fd24861afc7f2875d0f1639c491a96cc938308cc95e49bf87225b1a4ddc2b5065e4b5a4d7c74b0ccd26ae37e87b6934f1b8c04f8300932f1f74b9b8728932b09ec74b4989894e48424c2c6d10dfa1f0c9e04981868e24b24bcd5610872129c8f7921092eb006c3c387c528d221148b786e7065a518497b46cfae623a5c2cc86ce92cb1d748b0961292bf1d94ac7495b84660464901495588720fe24a4c01b0aca5a9c01746bf8ba21d843ad85c70d7e490a35ec6bd0f79) (q (ReplayFast.packedGroup 6 0x51cc5bc4b9daf5a48521d3c3e317f90df60a183a706fa2cde22b84451cb92b763c6847d0aaa16421c0c38104aa091456e4b0587ce2c3a579cae506fe04fc400859095cb1d942c8438186f60e0409f8e5c95bb246472e837c95b707e42c94ac5958a0f9c1ef8ada958b2edc1f18adc958714fc534cae5166e2b0c56246698cd22bda465c50d173919a61f18bf68c8b01540174641982e169c53446358eea1ddc5eb444d8ba21d6c33444158bc2050cb1784150aee156c126442d84ae1f52212d0f3035e20da193c53f064e0f7c1f38af2864f2c141f18c0484573f4c1f38bfe8037006c1158455175608ac212801b064e115430d842d048e096422686410456006c216824704b227b422a878b0c6a1d8c4f7965b020a15ec3d287ba8c6b08ac00d842d048e096422689ed08aa186c21283270f161dac3b383610c69113630a958323b910b6115801b08aa186c21283270cf654843208644864f11543c5867b0db23a2c3e1842d2a3a1134c2c955723de1eea00dc78b04561dac33d801b0c2e1b4c9ee8e6f2e5612cc12c832700560d943b3900f0222596c2018fc32cfa4524389845109810c9e36986170ed60c9a00dc22b214e006a240c48107610eaeb11965a80370eac00d46698ec23e24921440b8f8a52721d5c78b2371006e212879308d619a41b2878b076e055c1d584030456393c00d8259048e102c1298634909361643db46698456393c1db801b04b2091c20582530dd61e8ca4e8641880618d6572866888171e2c33d86d90f8621247fa8157233e0eac14091ef2419006e115867b0f161094205801b0ec2393c03f917b076e0abc13b82730c32232c92381572c9e1dac201987b0c8218d473181270336045c0e083009cc73e74093819a8c832eac32048cb8cf61bac51586e10c830d3406080f92319006e33d807f076e0abc139924704ee45ec3b5972b0c821d9c22c801b084e15947d48f9d0335102e36c842d0e1249843e183b70f1619ec46597b30ec6033c20597f69c9f08ac853822b28f21c5c38c8e4f0f8a30044f88fe09c9f10943c9846b1c9e08ac3c5827b0c2a1dac1db8e632b0648ca727c22b28f21c6433d878b04f64cb40f28e8b0c2a1dac9ad95210f561b7c210848922fa19847b082ad076e48c41a680f52436075a5f8cebd03ad10b63e1842c97471c2439f48e3805e27bcaa0442584562fc4727842511c6095c129866891c708ac853822b11c61b8437581631f79238e2128bf11c9e19a692794f8884b08ac5d188e308b2111c71f8f730806499c2128163073e19a2212cf73080610241158e4f17e210944718459088e38fc3b58fbd0f461b8431a91fd1fce56dc3c24fbd8cf63e9c31f4f738456238c22c84471c7e1e2c7de965b1ee53ef63c5926e9ee708ac21288e308b2111c7b98e3f0f160ec4147828904e652743d18fbd23420bf27decfc124b1238e1158bab11c63ef2939c4d50d0248e2938c2b3071e0ab28fec78b0f6e612c8fe4fbd8f163ef4937c16324d61baa7dec78b0cf61914123965b1f7a49ae3d187ba8c8b19143d1949c97e308ac3e190c11cda4984067834b17e1393e727822aa4cf094c572526188121c2cb225259a83a2b92927c68115a546ae22a85d92355186e12b861aa35719ec8d5924f0ae9495691091ab249f15642ad923297571b845d552478cf61d8c1b28a2b0c8148e6bba8cb10b5e2a52212c7910ed619ec30b86d327ba39bc895972b09660c9e9198f771f0210941b083269c9f19ec727523384b2091c017521b821658f28d5c6410c8a1d84b97466988b219ec9ee8a2b13de4d7c118853f1fcd186e33d86410cd2186430d8b889fb31b847ec4cc5817e03342a44b25a356190231ec01d08c22c9433d844d0ed618f43b0875b198948160978578a34319ec15682b3071e3b34821517b80fe0edc159512b8ed6185caf550a784ae45da642c5a90b3e3212840c2d3063650327fac67b145627bc31e42298452312c2cf8c3c964b19ec322863f08c227ba568c45b24365962383c875033108ae33d822b164a2b443e5878b22fe1c1c2a08c011fea1d0c767807d17bd30063c5840b0f751c1e568822b0cf643042a3870695ff4684ba58c9c95df2bbc64f85a715212bbe2d6859f153d2bb62a087cb1f9a25ec89585192e892b465688aed18c60f945cc83e70b1a2c6a576cb2515a208ac33f8aef249e2bb49024ad184561f0c5928ad12102031c57f8b43a31245ea57fc67f0f8630749268b5707c23002568c22b24722bfc568924f23122bb63c5867b0ede0ecc1ac83b5214e45dc49889b3048a3e04215952295a348e41158e6d0f16430457f83e507ce0f7c568858d24662bb2568c7c315a2491c5a14affa47208ac9278afea4732c9433f8aef2471493e3e1949ea49b0f945694aef8cfe08ac592924d1cda43043c583e707be0f94927858d24662bba927c7c3168a491c569524d845639b4592867f0f1643049268b570b1a48cc580cb0107c63002926c7c307d20f845808c01248f47ecab89246a4971b9cb2252478a8a3dc291cc5a30b52327a5ffc3e317fd48ce1b0876f07663eb4b10858d04aa09144fb853f0c461e1290acaab0b522a3a57fcbff07c22d542c68afea4271114738520787be0f9c5774b8787ca2e1a902cb9b07c2308a8fdc67b0dba0d043a451f98aba3b1a8fbd63d2dba128a8fac9ed0ecd) (ReplayFast.packedGroup 6 0x19d253ac275046129864d38587067e0b6251dc4271473015c23149c1941e074248fc787123d268e22b844525ba1dbc59b8e470ae62982193c3272441247e7e891f48cef19dc59b91f2913b187caa643ad86b21e3c1d9827b075a1dbc0b192411c651f564e087d48f9f182c23547c7a44a1d94a5f4661880e1014067461ba12630e2094c3bb1cba04a2193c457088a2e244f693ca84bb0f8c1f48b4684b71eac3b3810921890566193825b003619ec3c9825d02b255ac42f825326be5cac0f28bab0dc21d843b1845514562fac57191c503620f6c176861b00fe049c48f9605055d186e2d68fbc82b30974193801b0cf61a0430d8b7b0cc21be49af8bab1456049c3e3820f02b2493a3e3cbb707ca31942d48c408cc307944c78ac28c371a0412e83270ed6096c00d867b0f260f0c30d91ab0bba198437c86e121cd1be692687c715a5198696581e50cc229a437c83692c12051c22384771346499c75a46f983ca4b2c30a87cf2a42324c37c81ad036a11dc93384330eba19d413c89f116491f3e0f28615088e1be43e7822f036228aa3e7c27505560abc118831b00fa0d3237cd4e72465186e12e832704b62b0c0f28bab08aa49ca12ec32704b619ec30d922f240e1be4130825d162616b4ae48a3a8df30c9c33d9207245e186c340826104ba1be453a83e7147216b458846f98cf60c9c903825706fe04b413087cf145627bc12e827504621be48f7853e8df33e1cb1393e70ce50c9e568832704b61be48fe83e5113a471a37cc32704b62b445bb956b10be309c67491c524b2167c37c4c2784b62b445bb8c271f7a169c8dd922296ef0c9c44ec89d064e453c12d8ad124b23392568cad10d021a0c12d8fa316ee2b443418b59184e18f46348ce90b3e4652634c68315a218f42d39182984f0c9c2ee825b23b92dde3418b4315a30c9c340868315a24a0c613835b244a2ad48a78cb495a30c9c33d8ad11d52093c8a78b770d062bfa5bbc47d0f1a2bcea1d8af295a3096c193868304560d6c91292590d060c9c8a78afe956f09d47e1432784b62adc6348b7715a23aa41934c69956e2ddc12d83271d52217c6748c690b524712634d57d18d133a6a3f91f108ae11142ad8fcb19d12dde9378683156e385c5bb929107ca168c62652918d06168c5c2527daaca58c45b392c917212dde70b8fcf1dbe0f945bb526f956e1a0c754927695a349d41f291fc956f096c93e926f156e16bc5684fa39f4649d2941c6810d065eba937c25b24fa48e412d8add24dd49f693e8683230616bc70b527d84b649f46029238a4ff0914738527d8d0649dc12783a9173949ee626859f187d0ea6011867725ba0d7422b83a8a4ef14fc115526f95621a0c50152678c2a54fc2628b250a2e19ca501d4d1140549662ee91dc913b0eec107889c879321144e4425da6be0f24515825c825304a40148930a49f01fc2ee820f27fa0684923d2372acd48be12b920707760dea911ca790b4e314a90ac1d52bb6404a8eed1dd2509481e3b1835d06be28acaa1520585ea48ba30dc4550c3547f6638867f18ed335e0b596c90ab64f2a669ccd30cfe335a55bd4bd156d41a623b849e9f870b141184ce99f8627b2330c2590cc133968348ca30b5a2a8a52fc787234d296e52f85a90b5e296a568cce50cfe33a236fc6df15a147be3c3942d0f5624d2596cb330b522cb28eec52f231a287a5f6c01b17d219fc5f651d58b52167c5c151c7ab762e9a8d0cb8b0b4e29528cfc75d1269287e8b88a1f219d46362a1847d22e2433c8728592996f32dc2cf8cd2a2fb2e7c8a4c5a916f942b622a8baa9fa719ec3ae943b13d93f0e16290ac9f7b471c52a46f9a376314a31ecb8507ca313212dc63d04b61be4607c5e10286448c22b8445049e391a37cc63d068e3a2c12d86dd00361e4c33d86f9181e2faa7d4c3092d853e263398671090a56c27b9c62b2db12f2e5e58e70981f090c4f69529025e3f2c5e5c4451dd9096e31e867b04b61b741a38bca84b714c42a2854104b618f436e867b068e093c8188303181e1f0c3788a231ef2581a607cc0f080e2872608c47d1dc9303e9ec91d9035a5a64067456183f21eea12dc63d00361e4c33d8c0f0ac2096a607c3470dba07941298bea84b718f433d83470dba096c5e5c7c30e91096e31e867b0b1e3a2c7b9825b181e19fc1f08c111795303e1f08c0e84b719ec31e858f1d16096c7b9cbb70cfe398e5cc8b778b522dda12dc67b0c7a163c298825b1c9f0f941144e29a9022d5a610c3e12445096e60b825a97d75c8c7b782fc8df3026437c4561817a03042a287c323f506de015801d1db638a416081b7019d096e3e186dd0cf60d04767874082c3096c09c9202822f0da42b08161036e045a4b8c8d30d0918f674589710c7a393c2f0854125092a7633f8a9c92e3308436c86eb003a25c43b58bea82b305649fe4c219d16398c8ea8c2115fe19fc5774e639d16393e29f8e4e981f2f2c2d48c0e9c9f08ac33f8b01a40e2c02611d1f9106d30862a0867b1cda151e86791710a8e06443014401a812100260bc4072f4530462d48c10966b1ddc59a4bcb984219fc61146358ee618d24b8c67b179518f636c85e112e2115431e8761240a27ba5e5c2571d11297e52f85ad17952fae5f58a68980b050c7fb952897ff135433f8b9c97af5254b74849e94eb31042d68a74976f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd4e1a98228881f210434b9069005e21045fb8fd11c562ada1a9c77701760564a23947f086a58c446088a925ce55945bd8c3318c631349648c588177103c05d8a3106a62a4c2d48beb155d0d4e05d840f06a528fe29a897c946302ec2078aa106a70d4c53b440f817616b4518840f0b5e2fac6574a31881e02ec60283f107ca17842aa8575086a02ec56e94c918ea4bc4637440f8b5a169c05d8c5119420d4e602813a817702ec2078353017629646028a3e945f1764a64435386a602ec207c79314ba2fac52d43538176169c2d783530bc2301420794c91939103e60285e10176169c2d78353081e30642d38c9c881f2f845ea8add2302567c5f14353977a2fac5e040bb881e0d4c05d8a31145e2fac29f83df2c2d28c6207879306a629ca517c0bb06a63262207c0bb06a6169c2d6840f2b0e0d4c05d83e717d65aba207c5af0b5a0d4c3c9918286a7103c1a980bb180a28b61f383e51459103e05d8353145e0fa46028a4286a702ec2d385af06a6103c51885d9299202ec2d385af06a6103c51883e5229e5402518d5390e9f11549f1440f86a616bc2d380bb081e1764a648af907d230145a7440f8bc246aa1a9cc050e9e30643a785a7081e1e4c1e195b906a51d3e05d8ac2881f16bc2d380bb02b2103c60287770f2a24144608f87218a3f1a303c3e915f1103e62591e32afd0ea621c898886ab29b42d48a7081770d54548840f0bba02ec3bb835525fe17740ac879512161f7448288d9180a2bfc3088b6b1f0610d4119878d04ce0ea42cf843914fd0ea63c98c0519ca056453e90c307522bba207c0bb0c0e1ddc0ac879512161f7448288d911821e4c1aa8c0515222e743088b6b1f0610d4119878d081e10e45328fc3146102ee303877706aa169c2d6874f017617743b793ad23b902ee2ee81590f2a242c3ee890511b22304602876f275a299405d474f952230142d785ad02b21e5448587dd120a23645ce861116d63e0c21a82330f1a29947da8cad21864214658460786aa181c3c98c0514e5181e3c98355180a572c2d685af22d50d563c983c30c0e0d543a78eed0bba456497f85cea2b30f943034eed87ca25a652385a914991d3e3bb81590eda17843a783e512d2293c5c2c6e12ec925a60ac8795120a2364454861116d63e0c21a823329e63f1c91092170f1a5b2452485591496131c52292b7094e160c778474f8eee1e5448288c107ca53ec2aa857508aa10d49738a4e86ab181c1aa874f07ca1f4e5f585ce8e9f16bc2d6835787ca2dd21aac6070bc20d541ab845527be48840a087611dda092c1d24357a99245621aac5e10b4e0564303879307864714adc8c1906a71ddc0ac83e506aa2e141a9915a86ab1ddc0ac8795120a22a466b83e5170a2d844b4896d0c22456c5b58f830e9e0d5c1aa8435008a10dc91092170fa615645c0881d098e129c7bd925d1de147162d787770f2a241446091590aaa15d421a83e525ce2e628acc3e529f5181e8ac87930c0e29ce53695cb0b522fac5384607a2b2290c1a8877702b2181c856915b14e5181e2f08a710b4629bca6493e30c0e29ca8d5d4c9189545662d785ad0f2645648c1d5cb22d72fac61e51598b5e169c856877702b245ac8c1835116aa2d3c8ac8b6aa307456c60c8c4ca2b71e54482861116d623dc21a915aa2d7318c625860727c5456e2a59220a26f050409789eea2531d748b750cd9f0a3a041324c499892161a562c53f1589431621a92e716b1429661684a71875151e73686a70a82151a849c7c3226d4216127834720621b7413386a70606073437892031ef20dfa133c7c304cd3f0e1a386dd0d4e1f0c90795d89d131f0c9b14ca38ebe2b9423a8e5c97d7177497f48418f2631044208beb1889327e7b782a8993b0f945974b0d846610d43c6431d863a09fa548c2570d422a3e3708e888177328c64f8613017641f40128b0d056a0cbc12790d72e9a31fc37090c325ce3272518ca91152a184c05d907d004a28c415a832f049e435cba68a7d0dc2430c9738a8e9f7b32ac3a44fa387ce28b27c9ca4307d228ba744cf9308b23a225f5c6dd068e1a9c5f54f9d97562b0a571c53f15c53e1e57c83e9169d3dfe3e18c1c937741f44dd8024964b034c5924f6b8d2e456a4eac5e313a93d2e07290849d6b1d647a54e9181a644a2055c0ad0155080e07182029ccf15cc90d458f8d4e163a729c5d723fd33a618f8f9c996b1f0c7bf4c698056394a600c7c51801309e0418e9098170f348664c0387363daa504c55914112a9e1848aa68ff31fe43644b898056399a5bbc03325850fee06b83fa968f142c9db4173809a05ca592c03f22d52c4e0f396ac941b1574506491186122442055c0ab26752c0e070981e815f0784057415383ce054a577caef2e11080e0f08202900f060c40347c7a74a08f23c6c9a72b5e56d21d4c3a907760ed4912813506be01fc3e390a487531e4c1d48a650f1a14fc8f196b10cd20f9c1f1948a8f1b0ea42ee878d126919a633483e72f4d2bce1d6917695e31a3ca904a6587521e34127869708fa2bca1d4c3a9180a32621d4ca650f26093c1d4846a95c72b8c58183e318052b8e1f383df15e129965718793229e572c1ef8a650b3e16b45334a6594ca169c6054b1194ee169c6284ae386b61e1c3e288450a7a465a569c279067e0aa204bc6e3012e4ee2568c4330eba) (q (ReplayFast.packedGroup 6 0x32cc660851f19052f06bab8cc0976f0954949431d85660c741574b9da07256fa2cdc4750b352e3e33e8ac0864f27b41934b8594f62dc61ef8a6a96b755d488283d696671e248b04b2f8ec62bac72e4b2d88ee1a5c7124b0d8e1e19ca582c75f0eca4252576ce770939204e2a7881295d712d48b14ae3957a32f42d58cea862b0c545604ac5897a4692549c439198129de3af87651f7129ce7fc859694cb3afc0bf81791d7526ee8678513143d26be29f82cf23b1263eb338e3c92f712d4094496382fa3b8a464d85f20f6034c75648999132192c3268f5c91333cdc3248f40908312ec06747d592821b223cfcf271d320b8c796478da5b64af23a8c219154e07fa273c4e7208d1d2e2c58f5c88671d8c2194711ad8e45ba358c0f70a911aa67ae8f410c9a3da233bc6a90f3d19a63c591a68c331a8422a92548bb723243ca45538b0e269c18d987a8a9b179c3a8453b8b0e4b5c7c28265044201642118f771d9a4e2ca31445b8f16154a216cc31087230f21aac3550b5e16b461e43dd87c20fc21e9ce9d08b504ee19587b88177153440940b18176263c0588ac501763aa409d80b107a60f9459643d3827602c405d8fcf07ca2cbc2d18b32827702c405d8bc10b522eec7e785a3177902c6058813b0176263c57143a78ba2439a1cac5d124550c4e0c5824d8aba1e242ca416191822264316874b0ae104f62eb81b52d6504ee05d8ea9027a02c409d413d827a177497f8160849326bcb4d413d816202ec09e8161816231442d18c67017629cc2cf8c42827b3f3c62185a918cd02c60b08313027a02ec2f18249026a552c126820f03ae02c41ee424d817604f40b082492a960e9a124c313049a05861898bb102c106ce2ed92fe82c30c4c09e81b302b202ec0b08ea902b21ddc33b918882c3027c2f183950ede04d4b15835b02c2480c1248789005e3e0498295b4872b1ddc1f286771f9e178c97f8e6283670e5405d842d03650e561ca81b3027a02ec09a83d3041e46bc058954b07bb0eec38843d3872a02ec0d9877702b21e5448288c10faa49da1cac0bb1d5206ce0d983130bc65dbc05d424dab8229a20d9cac3062609349cc81b302b204f41898395049a14ec1ee81e507a506ce18985e3027a093490f81b3146114ee1ee8c45137611860f28c40849b0c4c05d85e32ede02ec09e831302b21ddc3ca890511b2230412684610c222dac58692bc88c316a463143d38eee1e5448183d3137616a4632424d9f9e093461f445b8f12308a1cac395062602ec29d8ac2872b0e5405d897b06250e560ac80bb027a0c4c3bb8fcf0a761e544828edf11820e5497340b1a33a02c4aef44378ed65d921e9cc4516b6317c3c68c76862702ec4c78313027a02ec29f83a79f9e0d4e33485a9074e0f7c575431381763aa43bb80bb027a3f3c0ac83d30f2a241446c88a905b60f941ef84370626116c0f28bb70c260d4c2d48b41171e153c253951511ee500c35b43538c262dcc25392d90d620d4c8be443796be16a45b243138eee1e5448288c1062616a4a6d8e1686270f7c1f287770f2a241446c8963232a2cec3088b6b1f06011421b8e9d06262dca1e9c0bb027a3f3c3bb815910821e5422d81e512060f4c2d48b530c3231921e9c90511b23f3c5a68461214a31041f092d917ee0f4c62248418eee3b7c3ca8611120a230412685a90cce30c2126c6111f0608cc5b58435258e09322a9c7c30f750c4e253855306251e36309854f299d186630994cf0a9e315a22dd5f3292a4f421e9c6e11cda305c3c4957108b6097c125876b06823af40678ecb01261864aa681cf07a60bfa22dc3412e72033a1a9c6e7216509365a683e1108104f605d835308b6093409e85db041e04d40e89237228904f60ac842d027a2c143bb813d080219de3088f8304662dac21a8795120a23643c6424d94ee02ec22d8a6514ee0d4c582867708b6093405d467794ee116c1a980bb0cee299610785dd026a46bc54981d08cef2c143bb815914ca19dc119928694cb1ddc53284008627476cad491cf06265492557c75f2112302c3dc4a93aca6570a09ec13d075d29de05d8ea908b5299609e815928fe47c433b8435088a01642ad8b6b005e296493b445b94ca29dc05d8aaf08b62a4a557cb7b14f92a8664085a318fd14ee107853a92f71a64228853712f529de1a980bb14ee0f94549c98f14fb47545b885a316e929de1a980bb14e61ddc0ac8795120a22a409b85e10afa10d45b583e50c7a49f470b4a73826e493a532c3e506a5296eb6d849a8c37568430d4a59849219b2382c6a715d915e6308862d1e4a1f62207c6111c11093609e845523da15e498b87ab0ec2156c126864286a70d4c05d840f0e0a17741078a5b0ed604d42cf8b4f07d22e1457c470588b617741078a5b08c304d40938a312a19116e2ee820f23e204dc0eb81d129e648dc230845b033227b4b29870526bd103e1a985dd0176083c0ac87770f2a241446088a914b2103c52d87770f2a241446c88c1026a49ec2cf861125ce4af421c8c2f161a3e1a207c15901760d4c3bb8795120a23044548a59187e1ddc3ca890511824af497384350bba083c2078a5b83a248dc9fe440f846604cc09a8127169a54341f0807f081d29662ee820f23e204dc904854b03ae0744a7981a3086a4b9c62c8f7b186613a4aef43a7874e2bf2518c6e10dd5) (ReplayFast.packedGroup 6 0xa741e082a306061eac96882b5077a27a41dd8375004607ec33d8129144621064208a1f15712106ae695cb15de30ac37483df10823f22511d579058227c49424a1f997228362d08cd493d32a441e049bb997216ac67340bb950e2a9454b8abf01762ae21e0c6a7078126ce881905d0192032c84845478f8a45c44dd8e4525c50f0609481fb077a0f0429f8c06878307ec3b797650d421b9202ec29d24060ecc1dd837f0eca1d7c1af83c100ba09042ca405d87660ef41dd81fb053a480c2a3837f0ebe0d7c02e846b07831f142ee842506bb25cc0e8405d853a0dfc1ae920305460f04ba68b37155e1e9402e4241a10640ec120497b881a1eea4b9c83703e61eea2a3c29d06f7480c18e4359943e45c4065911083f70a9c151829d07661dbc1bd86d718ae0f1c16382c32eca024c04c854706ea071c0e681c3025a24641338a23128227741ac85492d9607ec2158be08a8f0ef4151829d06f60ecc1bf8c5705860f1c04986d70ec602643368359019e0d7c3b7976507763aec2a3846a9083302421c8c128d971f1421296cc86f70ef414e831d24060d6c8f982910dee04b44a088e712321dbc4ee83bb08d655e43e2837b07b60f540df840513e24b8a1bdc2cd23ad0d4e66d87be863b0ef411dc129180d04d636486cb0c461302094c1351366163405886d702523fb411d8be32e6108ee34b8128827304e414483c682731c3483a861d0f0e1dbc09c8375009e403a09cc70d2e7a0dfc3b2910f25da48d43d285c8825304d42c680b1049e0d4c4d9837b259e0d744b98139025225ec597884105da0c74221823b091613ba420c973136601fc420497392e60d4a4d9c353077625ce3b781350b1a02c436b90ed049e24c604b809f0b0e269c19f82c71262246425a84432b6924c62f1921527391ebe0178801020a16521a9c7af026a093c1a9837b259e04fc6514841826a1634058824f193e315a3d7c1350b1a1dbc05886d72eca1e4c12783532bda5794235431d80fe0c721a9c1350b1a02c4127835309770d6c9018a0503861d321a9c1350b1a02c41a982670dfa0d1c3538f2886a704d42c680b1049e1dbc1a984bb06ea04fc09689dd12822464a4482c7264e189e1448c5689770d4c1dd81350b1a1dbc05886d72eca093c1bf876306be12ec15082a3067e0d1450680fb8dae03ec17687f90d9a166457640fb8fea1e945998f9701f65c9225dc135049e0dfc3b187650b1a1e243b780b10dae5d941818c5701260264161866d06b212ec06745478eca1e2425dc4750b2a2c14120908286a704d42c6876f01621b5cbb2879307760d4c235435989761c4c3634353981e04d20fdc7af0f621b1c0fd884084831e94b924135826a429c09a8257045747ac0584145884e4e4209ac1451d1608ac09a814512e604d41a98791028a09041ac822b0ede5db409689310db614dc221930514c50d4e09a822b2d6a051412081350f2627a41da846a848304d411596b5028a09042a38352848304d43c5824104aa09145db835904561dbc4d983b52eda04b43138a3b1846548a4d9c241176e04d41ac822b0ede0a1c1da86278f1626cc313917497cb1abc3644bb7828a04d43c589aa848345dc09ac1450f2602c437e86d1026a33ac6404145828a08acb5a8240875712542ba43778d2e2652120c14506b208ac8e68241193205141ac822b06f609143c5876f07021e14215945084830ed40a241978f165664a1c840313ba0eaa0a2c22b0f261dbc058813506b63eb411990bf070248944ee8ca115fe2bbc62f8635220104d60a280b104561dbc48d8cb3026a0df47124135a45257941bb81352bca083c0cb8bb70481296e52d84ec92371e1c386861d123643a20a2c793190205141a9491b92fe246a4d1cbe90d022f9243cd1fd0d061a04636414584560df2098c5550ede0dd409881451c5d08ae67283b3016221e41158c77134508ae67288791d5a1e4c640822a9603014c0de422b886a08ac9788b009d7721e40a18445166e38cc1bf4eada29e3392731d19f244138be4a0948899d71a9c4324ce587661e4c67283bb19d638963e285dd1fc63262675c79306a633961dd8c810bba4bfc64c4cbd827e04b44a0837906b61dbc3c3870d14ca10aca2e82910cdd1af635e83d499671b548764ca18c461e1c386842b28ba0a1c3374c819942480c631835b244a32b46404cb1836253d2640c35b1901318e12a824518c532be2d68a7899430d6c0a19225194232b61f396b099430d6c0a18c81a44a0d5263fd66f036a40f43b34c77853a0a0c74b42d381920b4cbc44c2987be30a2637c87923e6111422b927e985731ec1ef8c2a98cb30a41ef8c72956f188455b4c63a42621e21e0c7ab07812996532891898231a5c6084a658c3a299262fcaff0d06339262ccce52b99315e36b974c94cb09d4473498f94ca263c7174c07980e5ea2611c42b1f5655522b2c5650b910dde12a824f0bba1d943af835f06ee308ca8b81bd837a1fd2619cf2102f63bd2120d1af240a0284b298240837b028405e81bc980f0f8c1f38c06832f177409a95e5041e065a611d19d070210a42c84a61836a175c2b184bf0b99146e25d851a8867093c5304241817e337a11dc7650865001e11d80070481265e33e8996980b06f43fa962903a52f8e214838095a300dc88c461f8c3e2b4205cc0b905612f86213849a97ab))) (q (ReplayFast.packedGroup 6 0x57b4ae58b8507be298c60d40978f8a24a2011c3bb0046025c90e846a812f04a4011876f2eca1b8c60340238776025c011835f06f5008e04b83bb0476008c235409780ba0ecc3c388450bba1f1407d809706be0dd419384250fea270404c8719165a397204bc0fb0776008cae5812907762e1409483bb00ba0ecc3b787c50bba03ec41c824f012e008c1bf8787025a28ec2ee88450f0e1f1421289c90f8a177441c8c65108a13143c3871118560f7c60d8c13183e30245dc84a708723be207dc05d07663a2c3e2876f2eca17743c3891b0dca095c57880fb06be0dd4212953681f701741d98e8b0ede5d9448d86e5082a095c57886150f0e0dfc130825b037a051204bc05d07661e1c36b870d2e7a025c8d986970272617204bc6970d9d0176ab4809700ba45dc1d9858d06b61dbc91281970701017602e876f1eda025c1ad805d0ede03ec3c485e3244a55e4169824f0a0e027c2c389a7244e480c3a6962b1f2e0b1430489b32a7a3eaa169c05d0bc603ec04b82d325fe14fa169c35b244a178c3b786d51966277444182d31c6627dc65842d3a4061bdc0968919135e0b3c3d987d484cf1574a4440fb812e0d6c02e85e32af203ec1278507013e161c4d3962b1f2e0b1429490cc81f7025c07d95c100b9095604f874c81f7025c3b7805d19660d6c912846b06b631ba04bc25500ba178c3b790930f12099c11d858d049e10cc04b809f0b0e269c2a980fb005200b419f855d200e301406594550e3609943df848515b5095612a805d0ede08ec75486e321da11aa133c05d0ede32cc11d824f1d5224c212ac12900ba050c7fb86631412391c1278c06835f4c0c27a405daad201741339621025a3eb412a824506b6489491383810ede55e40cb816705a61e240d742d384ce0d6c912805d244e42fc5ce4267aad20174098c267259e04fc913824f2bda04a41698ca302610b4e3af91b882634eac1ef813084cf04a4ab48c0684631ad458f416582ca27c2098cc1b184a167460941179526325a05dc5170f6d01763b783b3077602ec3c48117049e01741ad920316b61bdc0988919035f2004a9e4131aaf21e2416283db03860bec18082891f2e1e8c9938fee80bb04a41de805d022e0ecc05d83bb0ede04c460781af16e20f7cbd54131a75e151a07dc7c506b1017608b824f0976045c05d876f01f6017408b86d7049e02ec1d983bb0ede0dfc1af85d72eca09048fc8ac51f2e04c202ec11701761dbc02e80fb86ea27741ba824f027e04b448c8941058e189c118405d822e1b5c12780bb00ba0ecc1dd876f06fe1d8c1af835d2eca090409882a101f504c6127837f0eca1e241e380990b3619b208bc31d06b602ec1d981172af214fc09889ff219d04c62a3853e822f1dbc09483b3077a0eec05d831d06b6045c1bc813117d627745ad813f025a24644a082cf11ce0f6c144828f038632b4583883f14f5045e18e835b076602ec3c49203048a045c169853f0f8a45c42a38e450a7a099a08bc31d24060954122835b01761e241dd876f13ba3bec719811705f206c4a5d83db0f561e944c186c527810be63b08789219e45c43608e5f0b2906be53d8c470b5631aa05dc0bb035e0ef40a183bb08d502ee05d81af06ea0be42ee8a2307b606fc91542f9835e050c1dd83bd173902ee0d7814307760ef423581af076606f409483bd063a0eec0d7814306f2017454795cb18520ef41dd81af02860ecc094811906f2017418e8a8f0ede4ebcbb286d714ba2bbc3bd95cd0bba1f141ba867d0c1e02ec4208c2b05f20ad437492d1065e0a8439488ed11de230446690f90ca610d4232849e837b17743e28395037e25cc3ae85c8835f0eec1de81af049e0dfc1af81bd06f73aec235435d868e1b74818892d0de23de20dec1af049e0dfc1af875f24060ecc3e285dd064e43cc1ae41af877606f40d7831d06b655720d7c1bd076606bc901832706fd06be0de938b0ede5d942eb805d048a095c12a82951292159437281af07810c9e9c587650ebe1b2a0dec3bb077a06f41bd8c6308d506f602e81bd06b6480cabc8295064e0f062a089ff0e850c9e0de920304ae177412a9517036238cc3b797650f8a1b9419391af2e2a4b8a193c35b2af208441938405019e27c438984730a350c9e1ad876f2eca1f1435e41bd8bba01741e0824504ae095414d9517037a00ac193846322150f062ee805d06fe1d7c1af90f30fea545ca9b96530042442a09dc27f116604ea133c53325c507ee7c7873e80bb0ecc1dd83bd02520a7415181fb00ba0dd41e0802304ce11342a38a91062a0f4c5438abd29aa2a5c55f8ab90dd225521e9c1fb077a04a41d9829d054601741e08267089a0f4c0e181cd243e151c1dd8375004619ec548831513d20f6c6328cbf15c61ba4bd583df186e311c1d48c6087a70ecc02e837507820ef41dd8023053a0a8c133844d152204a40fd8547023219ec96883030f460f4c4f48a87152e2afc55c8813155127a615a867b062a26ec5718cbf2a061ba446c8fc911da44245ea84390b563222133c2670dba2f3a226c9e900ba04fc1de83bb07820dd4011811903f60a4414e867b02521dbcae68a1f038e070c0e6846b0f8a5d9417983db017611341188564817702ecae58c2915de1f3c307851d18561ba4a0d83df198e298e2d08c12943f0ef41dd83c100ba0dd4011846b00ba) (q (ReplayFast.packedGroup 6 0x1cfa40ace8523d644ac22392328e7f1b44357873e86c71d941b189fb1795204e1ef83e116b9200631181b112823f2c04c874c8ff31a9c7de47f58faa2f2a388c3630e211f560a08bd28f571d843b2917482c7058c7f5478f8aa222aa22ec4491ce211740a0857c8f032ed433e8bae87c71e0456c83e316911e061f488808ef731f41f28bb48ef32e849d38b7e8e870d8420191e88e23090c7fe46cf990a2a82362c05504c519b62d38b4e8cc70d8c40a46578faa1b3428b81908c4f3924381458d80b62f2a277c2c52e310d6636b85e1026e51fcb1891f108ae11143b0855b13da189c1ac43ad81320eb203dc75923cd016e04c825100f6115c0a0805a897700a41b182732c2112d62ee95ac88631f0c89341298252163405841ab8bc6026ca154129825202c436a84bb086212ec09480b1035614d40118f8504ca12c42778209096913be04f85e3245a198c0e944bb81621b5425d80c3025112ee0d5802302522fac25d44b78bc6026ca1444318eda11242778f951f0a099421884b71ce2090c312835889df1124916866d025e39c47e582c7134d12d65078f9705864b5a1d7c263044244ba19fc1b107b506ae094820f0f8a3882094c6c501620ebc0588023025206ac362809f0d06178c19f82512c7e576c367885e867f02c401181290d061b1404f874d10bd06ae058802302521b14341867b0e22187419f858703560a2474b433f813e090c42f906d06d60cfc25a41ab80fe027c4d3858715a613bc16384b504ca56d429490110886114c0d544b5813e12c425a8ebd1f2e195c0d5c1ab005d1c4631491c310f11bee25a802e8d8b008c09486832ad504a609480b10d8a0ebe22485e3089e21641d786f30282269c16389ec8d8b1b141aac35507ca190237bcc211c511bce1218251230e3f2a367c2c920da12bc50c8eda8ca7415473e41298ca61b148a981288cbb19743d985708ca7194c362c171099602c4367809f0d8a559437846c585b641b43a6829505320a5c36246f18de216ae2d48ce3286a16aa378d3e9286616aa372c22907ca29f2367d5650d9753842d4950c8d8b39649558eae8d7b175c9c589488d2314e47eb466d828255ea331c1072c7919769d89257059e00ba32bc1332af5194e3c996b107d219064b485ad0b5e2dd231fc1052489189e36b82490fea0bc436686c90a2e584a2b8c5711d99187e82e93b303a1173e24885748b572d042d48b3a8b1b1bf48504571859e3b6a2b3c6fd1159154e3e185528acb1f8c03b43bb8ec20eea2afc7c518021e2c12287b68aa71b449544547887215c229ec78b0de514ce36880c9064a2f92094c1290a570fa4a7d451b8036268a283c905121623643ee904889eb09ec277c07f2e5912f638690ce8977571c1f485ce895f188c57544498ab21122240c05f124511963b6891e813b008404e444d80464472219c1e718690c6618c88ca882b038c64843818f162c820b9c44502e509261b590770981066e46084390491055e0cd815708aa0e020abc19b175610cc0cd86e1082a08ac3c9844708b247ac71f86a10dd65ca49af8761209a055c23581631f4d10ce0cd86e1045650e40d886ea8337105401191eb1585055e1db812702ae43240e0819a8857008c5614425813258b220ac5dd0f8a20e4115802307a71f14a4f8a6887930e4c15943c7897a245a1e0d5cb07ca173a1dec4030f750eee4b286c6876b39a424043b38c86125431f43ad8bc200740a087f4874f11642238ecc874b008c53443898d425ca21c0c5e1074a44dc9bd437f8db21dac8f3413190ae04c21bdc6fd2cf90dd63b583a686bf1b4437d869110c90d760f58cec86b7024ca354359858e1fe2193c65726b10c7632e96a285f338dc25042d382525282165d0a920520c3a130c7170abd096e89292bc84af30dc63d84a718c1093e4109516848b1c5438980ce8483050c8918457088a2964017423b80a24812117c6e9028b129ca0d41398272190207dc0fb191104fea4c8cb8827316bc2d18a668263160c1c4412d825a2f6c3bc8bee825b1dec3be8cd8825304a42d785a3146504a651a85a7162d03ee2ce8c8680bb14d47c7402380ba008c1ad80fb07661e3c13d94cb1faa45dc08283ad076a584207dc02306b601743b780fb113a04a41278ab71232480a094c76f00ba008c1ad80fb113a0e04abc812924061bdc532883b123214fc53a82cb22e221143e297651c8a0f447f092b10a56482a094c02307020d6c02e8e3318ee539a07dc05d0f0e008c1ad876f01f620ec09f9579025251040da85d718fe403c2028245156e14fc25783c882531dbc011805d0f0e0d6c07d883b0ece04b40a181450ace10ac09492270d2e42bc24f41298262008c094853e8263008c1ad805d0ede32f46508fac82531dbc011835b00ba1e1c981802d2af23a2c3e297650a7a04c412b8ca1025104c6011835b00ba1e1c3e2853d0ede5d9474595791f5a2bc465e8129845e1b940e1852b09dd03ee02e878700460d6c3b79621240609141278c77053a0a0c64981b11c663e0421593030c3d008e02e812901f6008c579805c81f703ec098805d00461dbc09c8375113a04b409f891904ea30420dec5e3200d04e602e8023027208ec127837f06be090453b41978fea2c04a9b413997d6008e02e802302530ef43c040fb82523aa46034023804604a411d824f1d52) (ReplayFast.packedGroup 6 0xcc8af8f39021a02340b884cb09a6059cb118f3507465c7c1128f768023099c79b80651e7a03cc79d80eb01d23cc478c80111e72021c0b78f41061a1c8c20a416f9e72039c72880f31e763cf4136816f1e6909b627f803923a105be79c841d01d23c640f080eb1e6201940798f3b09fe03440b78f2d205a40942c0846882df014c79c80e91e3203ac79880e71ca203cc79d816f040a0bc488b891e840b3944c088f2682df107404381e100ca03cc79d84ff01a2030405e80bf1b5e1f843f387eb10e209b4581882b112e407c2348f330a4a191c2bf858b0e3a0ccc38d8ee3040a1ed436081710e5900460748f1903c203ac798806501e63cec27f80d100221f843f587e510e2225c816816f0a423d2c79684170996419c7a0401181d23c640f080eb1e6201940798f3b09fe03446d780110a4214943ff8f4b09961c7479f8f410c8a3cb481683fd204a05ba322d06727a6196498143fd81d23c64073965f1ca105be0798f3b01d63cc47a58f4109fe034429084cb23ca149438e80e91e3207840738e51018202f46d7846911f215fc2c586471dc64f4c7968ee7116e17b42dd961309821d9c015878b02dd00460748f1901ce394403280f31e7613fc0688893111e40941fe80af1006416c008817111723c14234857f2c450ff60758f31018236bc185830d060e3ccc7a08f2d0d860ff426187b526050ff60738e5101e628ec79d426781e63cec79e84ff14ba0ff479c84290c8a3a6407380eb1ca23cc4186830704ce3d04796889320ce1f9451dc4e314c5191679e8a5d07fa3ce40798f3b09fe19143f887f70fca225c1338f3101ea03c453a46459e7a29741fe8f39085228ec72880f101de3cc478c830d060e3d0479690670d86132c64692eb1f8a17547938ec12e2208843224a3b87fa3ce40798f3b09fe29dc79880f5147529de133889314cf1f9473e4a3b87fa3ce405980f31e7613fc0688a3b0fc21fac45888970a42132c2cc85bb0bd928ee5338f1887fb03cc79d84ff1476224c44887e50fde0ff479880eb01ea03c474c8a759e323944533c0331c990ff60798f3b06160c1c79983fd1d32451c79a8e7d14cb122472843fd9e5a03cc79d8daf01ce03a47288f1900f26044817817111723c9c76082f107f9298e1e58f34947703cc79d80d10a42133c2668e991e6a03ac51d8f3094bb03cc79d8f3d09fe01f474c80e701d603a47288f3114ba1ffc1338f3f1e72121c4668f3494bb394478c80f31e7603440c2880284cf03cc79d80d10a42132c133480380be224c44787e5015e000c03942678b3203cc79d8daf1e961ffc7a08f3f0cb6479413396da80fb03cc79d8f3d09fe0344040807d1dc601840f588e11006223c45d85210996133c79c85990b76160c2f5407d81e63cec79e84ff01a2030405f807d1e3203bcc2a8e511e6200cc03a93190fd6134c44b8f3514771ffc4dbc4871e7d03e6728803301e63cec27f8cc880fb02040798f3b1e7a13fc07c807d015d03e60798f3b01a21f84447852109a63cd42448e51006626da03ec05f00fa3942079c0ed01e63a647288a3b01f2457a51ac91f1e5903e63f187ef146a3d040798e5101da3a6401980f91e62034452e808b21a63a4416d8f2717663cb252ec0f301f23ce452e914b1e6d29763f088712d0e29662c08f3c947703cc72880f7030a3c6251ac0f91e620c340798e5100be03b474c8033010203dc78c80d11c9a1f8479e850d03c22382519c7c91d8128ae78c8e51117205fc8818ec09447352c3d64a1f8ed21f0460a49f7836a43aa4f4c25302ad278672d90ab1d61271663c89c493bb0b1416795c093931b8c71b84b7219927160118bae82c715540b192e48e973d9c3a58ef6936716044d949c187ca008c1f849b39ce621dc45185b68f031e045d445bf8aa216fa4d7c79300360f0a4d1c08522b9265e06d905720e11bbe37784aa93071c7c291497393de5d82134c0ff04d125a64f085992899238e3b588e2926302c4a17907c925321146008bc7019d243e12f824b005d1b6e0b48e7f02cd03ee07d8c828d7b0164419824b0d790e1e7f283870986145c43046d986124db234cc1d703a6041cb6e41978bc24824a9494f30ab6065a0fdc1f90f9106ae72b85bd1c85012e110804b0db614dc0d5891f121e1a6430b908080971a9c36c891f00960164b5b89290db2247c02a80511262394c01081fa8e7f14c439f41fb8f8607ec4c2494980465442498d28b125a0b5a36cc76b0db2479c34c8221125239bc2238a2b12625c542a2853112920e9c0d88a2703a64e2c3d281fb125a1ccc4f0495582f605f472549499262088434c89291cde0164afd86bd1f2124c649486990db210c2494c53f05ad07ee36886c303f5248e5168f92923f088401182629237246c2eb89c49237261436884310a1e24b407c86fd1f1e04d4016831b14420b442038fe49117222c8d349198eb20f6a48bc6e9132d044e2698f9b022523be05f80bd0819239e06b902c919b13ec2669064919700d48df48ad901a21c42c585092f164e3a44ec03900e6416406d8f1a849f450412748818a1a142c7ac43b98f820ee243cc10507dd2196bbd8a3c8f571d743d5401d80520074131485f9e6e142479e4857942a0c0a420c761284e27b2095d71708ea04aa409c8131f162d2241fc769107d16fe2f285be907f1f04713483b9956)))) (q (q (ReplayFast.packedGroup 6 0x3cc439280f90996043c0b4802902e64342087ce99002e3cd479880e7092a3cfc39284891e6e13f4760803b01f2132c155857f23823ce421193812f3103e606c9045011903ce2448eb31cce4f92073c0171e6a008c74c80d9017a3c640b88daf1ca20aa41588033300e016431c87e30fde258c0c18ec11d663fe473387912cee113200bce99002e39441e580e70fc5005e74c8017091e253479b40179d32134c01f80d91e7e03cc14b8f270c56005c7a0871f0296224c43588d1088216b434540179e7e05c40798e99052e3c9c07c862b0046134c01f851d1b5e043c418886b087a610c2208417002e106479c8569047a08fc79b879f02364dc4760919323ed043e3f8914681f302f478c8f3f0c56134c01f91470fe220c443581bf087a11047608017023608fa079cf3f1d32134c06c8f310e4a03cc29184ff1e7903ce44880e78fde451a05ec0bd07f903462698862817b02f40c08ec0817b36bc0b881851ca2008c08296dd017a3cdc0fe8f3d01a2124c24a8e671e763cfc30185f90b0205cc07387890b21039e0b584bb268e006c7d240d1820a05c40c28e5100465b742f093e303f605acaf08574817b1784244857527c61eacaa8407d8046051a008c05f03c213fc81687e520e100060008e9901d63cc40738e511e7a03e478c81e101e63cec2fc84ff01a201f4414882d10561f9444b8ee70ffe3cb479f8011113a41ac0398f351e4e00c431c82f1123d004600880011d32039c72880eb1e6203cc79d8f3d09fe03e478c81e100fa20ac7738f2d045a02f405f817114560d8404982d080fb000474c82e501d63cc40738f3d01f23c640f080f31e7617e400880d1017a080c100841102e23ccc1cd8a2a80033cf407c8f1901e63cec2fc84ff01a2020403e85211122223c44a87ef1056080c0468001007a00cc0578f271ca20a5c7988331012101f60798f3b09a63cd403e80f31e76030426584cf26223ce207ccf3d0022030405e80bf142a03d474c8f3101f23b04087881d02260b6c17083a31e5a3c140f3822d05a2040488f4113821e1fc405e80bf0182285474c80ef1ca200cc03e80f31e7603448cd88f3011e3cd479c84cb2621043e07c8ec1017a02fc0608a151d3203bc72887e50306457a07ccf3d037e3c140f3801101f2088c05e80bf0182285474c808101de394401980f51e6203cc79d8f3d09fe39f446487e306160c3418387ef1e663d047968c0b079a0b4436182db11e63ce207cc0bd017e030450a8e99010203bc728803301ea3cc40798f3b1e7a13fc0688f271cfa232417487e3061a0c1c3f78f411e5a23cc047826d1e7101f62dd80f31e763cf42fa810f1e3203bc32c8e991e7a0894059807d01f23cdc0898f38844b03cc79d8f3d09fe196474c810f1e3203bc72880f51e6217b400885eb0afe1cb47718c031e660c2c11245ed94ce22d2087c0f31e763cf427f801101a202f42fc81e10bda3ccc0878ee30e5a17ac45d882d02f60802396c5831e791bbe26994e3228d17b679e80f31e7617b410184111e6203c4b428e508bdb3cf40f080f31e7617e427f8825116217b2360c0651e6d19660798f3b1e7a13fc00880d1017a039c07580e91ca23cc478c805f0bf20b940878f3308220c2c10188250372180c4dc410f821e0784601839b0afe059c2f58171117620b410042e581e63cec79e80e91e3217e407380d11dc622e442e88290fca0b92322c1031dc5162e4298f04874700443b1875f0eca02fc6d782db05c20e8a254c1bf1e310ff60bd8ee28747438c79642e5a0e23942133c183037e3b02112ce5100660204068907a840b39343f3882b21c1077e20881df1c5905be2448f36829714044c1401181e63cec79e85f51e7a099c79b80111d32052c78c80ef022603e479c411381de3944019811301e63cec27f931901ea3cc40778e51010201940798f3b09fe034406080bd1b5e132c269826d23ca3cd4796842326220c1c26186ab02de210c81088470fca1fec983915f040a079c771817100b23c1408686da82df0b841838065057a48f410b8f271eee299c47381e703d63c140868ee28297020403280f31e7613fc06881e102de10540579027111e052c2908e5109a603c479a8f310e4a125479f416f822603cc79d84ff02de39440788f3106160c1c7998f2d044a224c448902510fe1fbc1728f39083a133cb4388270952162c78285bb1dc60f4473442e581e63cec06880bf0d8609b49758f2723c20b6c048426d8996134c83384231e6908960798f3b01a236bc29085250ffe132c267871d1e7e191479c416f822603cc79d84ff01a200cc0a587f11126148426584cf09a63ce479a842320ce0b94796414b8066052a089c06501e63cec27f80d11e8205bc79880f501e23c6472881131e7210742678521209e224c448826d10fe1bba089cf4102de3cc40788e5101ea3c6403280f31e7602f4112811320c6224c44787e51162457c0d48171117205fc2bf8a32822705bc79880f51e3207840788e5101e63cec27f80d101821bb40898f3504da224c45a85210bda132c2dd931084db02f481287e521363d148af857f1dc605c40bf8a32844b39440198f19010203cc79d80af0fc239320b7c08100ca03cc79d84ff01a2030405e8daf061a1c8c7a58415112622444478f190fca1fbc47081b920b603bc10281eb1e663c1472880f91dc6) (q (ReplayFast.packedGroup 6 0x5c2b98495090e394479b824d1d32071c78c91f10bf6296454d424d94b2005c8af823f847e1f9a05ec06100323cec2b480170afe02f479b93e3092a3944843823f914607ec2d9423b9d7200fc2698626817b121c9f14061826e3cfc00c8f3b002e02f411d8455047e0934244879b00c207ec5558ab30d063a2c55840619e7e005c5ef806101963cf43e485831dc5093679f80191e76005c79b8a5914fe2a6c28f8aa31f3e2a94030939702b108feb5d8019017a08ec222845500ae3cfc79d8017025e099c250952b047e093479c84cf1d32071c78c85fb15562ab433f8ab2849b36bc2cc949523f2250436d824c84cf04bcb5d857f003202f411d844508aa015c79f8f3b0ad2005c2448ee51e6e08fc1338f3927a2130426380cb1fd6440c2c94267802e5a1c26788771d32093e45181c70b6617ec78c423f95062a1c33f8a8484773cec00b8f35242e12642cc8f39099a2a040fdc5f51e7902f679f80191e76005c6d785df10b2454c22786df235a1d744f68f3509461e740118f8505a602f4793829704423cc4796872505c23a640e38f1922ae44b205ec62b1406219202ec05d2f022ae202ec67f171d006609b80bd03f63ce411d92171e6a00642b4801700ba1e6c11f824f1d32134454085a3150d093e00b801903f63ce405e9217047615a402e823f000236bc02781cd241615d47bf87ab0a9255442888b271dc508fea748a9884773cd420d8569002e15fc8c081cd1d3200fc268843b10ce21bc43887eb2d0e457c116cf37044b1234728405d9e721e6c11284970916394402e8f36844b005c0008f3f1cde261474b854900c21444111cf3d0407160479b41fb8032143c05e9217098200b401088fa817b00640008573090a3cdc2488f3f017a3e44b74850f0a92296476380958e3a1aac79b8001019e1abc1828f411132142c04a40bd892639442428f370ad23ce402ecf3d083a005c2c0856d02163c640e38e988033006405e8f3709ce144422485df1e6a24043b08555091a120c2458e511f1200e43ae85550eca1d84265856903f63c64726805d0fc6137c4348f39083610ea0fdc00103221eea05ec569002e02f478c844f1e6a10642b68f3c82d7326c78240bd8032139c05e41138b0a042ea11915e817b005c79a89010aaa06fc7598f3d1e0a3b8c2c190331ce5006609b87a300323c6422780171b5e3cd4480875d0ec21d942aa810b0f5605ac771805d1ca2012424b848d12e63cfc3ce8f370cea1614030ca9f153a2a9202ec5290bbe132c2b48daf007239343f188690e0610ec79b841b0916555479c8f89291a1b0cb9d4019a2a63acc7718017037e3cf478285831936008c4078a4910360f8492e4017817a3c6400c8e5103063b040df80611e6202f478c80191ca2258c0f880171e76080c297800103f6287479683071e7a17cc0c18ec11d6615fc7fc81131d32034c02f81711b5e3c149fb84331e722e2402e41fb802e3cec05e8f1904063cf429a85f300c23cc400c8e5112c6060c7608eb30afe3fe40898e9901a6017c79995e12bc60c2c0fd4203800205c405e8f19003239448cc896280c302f478c80191ca2258c0f880171e76000403085350a5e288450c80bd1e323cf42f980191ca2258c0c18ec11d6615fc7fc81131d32034c02f8f332bc2578c18881fb84ce5b342cc8f0508663ce2030c0bd1e320064728896302e24c0200cc0171e76124c79a80191d8215bc0fd8f23017a3c641048f3d0be6000424b848d0a823cfc79b84190b0239cc439887710d2228c94e843f0b6205648208683161a32ea00cc0171e7602f478c81fb1e7a17f40b884931e6a01240df848d0a6a008c7828f3703ce39cc00c88732dba521440d80fd2e223e3c03081a683f7005c79d8171092607ec7608049091a008c79b80192dba04142c9879b0959006605e8f19037e3c1479a841900ca044c74c803f01022f2c9f182171d663cf47718e73020600620fdc0bd1e3205dc73d8ee2824708ec1574113822602f478c81c1038e3b040e5817102ee5b7c7714113817a3c640e38ec10396070400b8f3b1b5e17fc86d8f95049e060c7288047092e48c415540e78a2e3ce2030c5bd1e7101360328495053e3cd47938419008615bc75c887310d23fc43e8843f046a048a00bc0170a3a02f478c804d038e3b040bb8ee303964a1473d404d802e02f478c8113038e3b0200bc0e7002e258c7284017817a3c640fd81f31e663cf40f78f0501ce3b8c030804d002e3cd474c80d9010205c424a82971e7e008c793848902ee160c79b82031d82399c01e80cb01b23b1c8e082bb1e723cb4211866483f7013428e80bd1e3205c40fd42039e82226438f831883f753ac47f41738642145c39e411383063942087ce51006615fc21184211e72470479b40e7809a147405e8f1902e253ac980404d9e62005c79a80e7092a0aac0268ee3017a3c6400b8f3502ee3b042448f370b0a13f40328171092a3cfc39280231d3206fc78281e307f63cb41108173290a043c5e884cb121a03e2087c0231cce18dcb95804b021e48e43cd8314821f19dc9f28c58809b005c79a80e7000205c424a8f3f055602f478c804d004607c4079810f0c7618dc123972b1fea04340898214829748e418a411388a21774a8b410f9d3205c405e8f19002e3cd401180e7092a3cfc0798ec1007607c42448f3709fa) (ReplayFast.packedGroup 6 0x38600b8321065a3cc479980e12171039e0028ec10202142400b8581162616ec7c88f3501af39cca9d913481434fdcb66848309161d74338407d8b7a069a032c0010a4a1ffc38f8f3105723d02027c48d1e6d006601c8e4c800b035c0738f3500fa3a640e38f1903863c140ed80050be6005c00c8e510072036c89e4019891a001479b853501ce3cd420c806500fa3a640e38f1903863c140ed8083009e001400b80010142006417a928f1e4e3cb479e8045043639cc2b688730ad21f441338644803317cc00b8f3101c2080441490250031039e03e8e99038e3c640e18f0503b6001406b848501ce03ce2498e5081cf17cc00b80db040220a441587e501ce41ac79340e7a07e5ee41788f311e5a217c77340d780fa3a640e38603000902f6069801722be02a43f3407d80fa3c6405e8e51002e457c3f3882b2d0a3cf203ec0bd1ca200cc03e8f3500ae001400b820f037e082478280d71dc604147fc8eb30afe4fdc0738f3b021e06a426584cf1e72131c2cc816327ca051c4fa8a3881cf034c02f85f3002e3e4479e8f39021610cc79b83050a22283a06bc01703c6035c79e9053101e206cb7985bb0b7a3e4479c40d79ca2034c02f80810be63cec06b8f3f01e6039c27e84871e6d03ce72880170fc2457a073c1e3002e203440c88e1200a497418283f507060f142068f3281af078c01980d3002e06a48af84cb099e1f843f58f391032225cb7985bb26223ffc27c8f410e3e149205ec07d1e6a001400b80bd01ae3cec0a88f19041e06fc24a8f0509123cfc79b84fd01e63b8c2c281e302060fb47d9909d060a470444c80e7141d03ce01180f282a3035c00281fd0c05035e03e84931e6902f606c84931e7501f604480050be6005c000807d01b2034c06b80d51e7639447988f19041e082424b82971e7a14bc2468f3f1e4e288479b862b0f3e26cc7cb801b045628da03ec435000a17746d7807d1dc602f40a88e5104ce06247e38cd70f5615d20a8cf05007e00142f98017035245b4592915f09963cec79c87e70a1e20ac6538f191ff23acc3c8971f27ee16642c840bd80fa3b8c21a8005037e3c640a8826703123f1cb1140a9905608040f08f3c80fb1cb401f801700fa21dc3f98019228e023479b8f3b0996134479c85990b7602a478281e3072d02a60df8f3d1e323d24112407d800a17cc00b8faf1056326c42e84a91e0900667398f3c800b005c00c800500fa3cd405e81930996138474c803f0352394424682671e6e3b8c054808d0fda22b479e40a9800a005c0c984cb017a138474c807d1e6a00fc0d48e51091a3cdc00c82671dc6161405480d522a23c6443b81bf1f5e05aa0d4d15f01a645a20c9c005017a143c00b80010a9206a474c8193092e1cec7288f3121560b6c11d4193800a02f428780010a9200641168f1903923e7c126848d032611acb8f93e4849b143c00085491b5e4d4211dc2e905c23c9c0258f2c845b01f479a8019000a02f428780010a9208b424f8f9f04ce08ecb8f8fb6847700640aa422d891a05460a88e50839b29f43bc41a98e3a001405e850f00fa3cd46d7804f039a5c4c0e381c309d60b6c78c87350f5a1cdc78281db1e7e1cc479880831e8203841868e350fae08b20aac07f08d502f600c80bd04ce01f40d48e991ca2055479a41a9803202f4133807d1ca23cd479c8017164905560e38f1902a33d2479e4149860a033a05ecf39000a3b8c0a4848b092e3cdc7288585017905267718005029215fc2c28f37091a394479c807d1e6a006400b8b251d32071c0cf890908d505267718f3900fa3cd400280170292123479b968710e621dc3f78faf19363c140df81c31e323a6401f80d526f905267718f391ca202f603e8f350072005c5928e99038e070c78c8f05124a393203ec0050032005c02b8493090a12447288f3700fa3b8c2c280bd1e72042cb438e9910ee3ebc0e1816a817b394479b8ee30b0a02f479f80012dd2108c28784630a920e1c7cf809503e62b6c0cf846a80fb001402b80190002041403e96e909b6108c28789410a92118c1c3853322e501f600c800500fa3c642428f371e72124c7288f3d0b025bc4b42407d820a015c0c3807c800b001479e406190e22034234801502a1001679d8019000a3b8c1338e510292018478c4149800200147718187233101860f0913e800b3cec00b81eb0b060524728823b101a01840a88f19000a05520a4c58302923cec2fa81a91e6a005c2448f370b26093454d81931e3108ee00b823a80c3005c406905300c108ee06f90f483533cec00c8f3d04763c640d48ee304ce3d2472841a98bea160c0d480e3002e22ec416885c8477018479e8f3b04763b8c2c184ff0bea10d400c801703ce414c12788171f5e3cdc45288bb0fce16dc2f590590b7616f47288f390326123c6468a9b1e7e56047378bfe84770064133823b1ca1099e0828049031201f2127d0331d71093607185f9115a08fe412885c8477005c0e3916d1d3102f600b84e909b63a640858f3880c306fc782401980323cec2b48061017a093479a9217049e3cdc52c823b047e3a62127c017091e394482c87eb112e07ec4668f392db6166432d84cb1e821404832423f849a3cd403080191e7615a400b824f1e6e123c728823f20b1093e1268f3500323cec2b480171d72093c43b424d817a018400c8f3b0ad2))) (q (ReplayFast.packedGroup 6 0x1476085f701e602f601a8204816b017c06d88f1003102a60808f0481431334ba0404f87be5bb201dc5bb0991002e01d80a10016122479a400b814210a428a800b1e0a3cf40f380051d8204040278e99002e010c2b79135100a202c40c886f114a069c2dd84c1191a132c2708f3b0bea16cc22085b90afe04a41bb96da81433cf479b858110be00ec0028ec100163c14080804f1d32005c06b8f35023a138c2498f3b0bea2c4c24a85bb1e7e3ffc44c8673153e577c665403b9e7a002c782804f1d3212940008daf1ca200ec06a80dd01b63cec7988f190a1e13840508f370396039c39b96808017002c79e400d848a275a005c0bd1e76013c74c84a5000a3b0400b85f501aa070478c81e1016a038c1008829104a20b440888a1112e39d477181f5021a002c79a84e320c6003428a86c10151003600080cf01a2130a005c0e30bea005c0f08201105a225c41488a11012209425280051d82000442d9063001600340548149015d035672880df007502f605e85c51d8e00047c680bd009e3a6479e84e10a1e12940e0938b1e32078405a84c301a2394406d803a81a31aac18280472ca600bc16d82c3042e41d479682bd2ba6038205ac5f7000a3b0400b8417084610a479a8f370ade160405a40bd809e3a6479e84e10a1e001476080172626166426081c11e6a3cdc20b8ed71e31013e05e8f19009e3cf205ec4a501a202f479e40d181a2123400a40d19e6e00147608017002a124c24b8f351e7e15bc0688ee3031a3cf42c08e7310e621dc7f888a325de16d4782801b2ae9034679b80051d823cf473a8fb11ce5013e25280bd002e03540f085f7002a080424988291e6a4094739804e817b3944069803a81431384245848d1ca203740918f3080773ce40028ec11ca200d402f8017000200ec79d85f509fe01cc8b387e10fce1fac438880d117a228c44b8e750a423b8c26580a901423cd42b78e730b663cdc2bf94950b325b6c35585bb0946191c32d80951e82033c18296d0815322c443884ff0bea3ce400b85150a2e3cdc7a085810e3e426c32780690b6e1bb43ca85e9083e416c45340a180763cec2fa8e5109fe005c0028ec1006a01cc3f588970a42132c98885bb00cb394479d80051d82005c01a80730fc2203473a8ee3012a1fac44b88b10bea13fc0328f370b0217a2032c065136d02560028ec103e207d42c58f18807700147608e51006a005c000850f007602842a480730fc221c440688bd1cea3b8c05496e9090a124479b885f1e7e160404a846f03b207e444c87fd1e661b0c18840a98a1e00042a480051d82005c79a856f1ce63cdca4a8599241202a478c81a10bee2a32054c6ab0e3a000439e83050e023d0428686f4814300147608035002e028201dc0051d82394401a80170076028626584e103523a6201dc5f30a1e00147608e51006a005c00080730fc21f9c438880d1162228c73a8ee300763cd42b78e730b6616e479b857f292a1664214848b2db616ec79f861d003648dc78280a12d9a214c387955104163c6201dc5f31ca23e442dd80051d8200d400b800109223cfc2428f3710be16045a385eb1e8207b48728f32802b054401d82b100763cc40a88e5101a2005402c80170c7242ac16d82e1146900ee0a8816305b63944068801500b20014760810f01fe3b8c00580fd01523cec06c803b002e00040d4915f099e1f9479c8e8104423cf479684ff017a3c640b98ce91e823ccc0f689a282a300540028ec1021e03fc77181011e0a03f40548f3b053e3cfc00b82971e621c940fa807f2c46059cb5d801b15810056054808900023c9c00a82db0f3e0ba4798831b069900560a880051d82043c0808f0501fe3b8c00a80d11e76036401d808b0fe24094244807f1e6e588c2bf806882a305440b1ce51002e42aa0a8c1511ca20014760810f01fe3b8c0808f0503ea005479d80d90076022400b80010f3e288403987e10fc621c43f792691e72145479b8f3d0b0201a2087c0051d8200ec00b81631ca2043c8af416381a2122479d80051d8200ec00b8f3702c6047c40588a51e7a16042fa85b282c73cec0b180d1084605bc2658569092a07ec79f8bd103121c7c3928f411e62145c261829727b9062679d8f3709fa03640028ec10076005c2928893112220243f7914282df3cec79b84fd01b20014760803b011a1fdc44b816b83f614820b1cf3b01b20014760803b002e3ce4267808d0fe2202408f80d1002e0014760803b1e763ce426781a91ca2036404687f7112e13ec290859d238205ba087c10f2155034679d8f35002e001476091470fe2202406c856f226a005406840a99e7603640028ec10076005c0548f350ade451c06887f1002a0e62054c0a90e3a3cec0028ec10076005c79e85f509fe459c53240a98e3a3cec06c80051d8200ec79b80a91e323cec79b84fd0e3a005c79e85f522ce1494728888f115a3b8c56a8e7a8153036400b85fb1e5602a444a41519ca23c9c00b95b31e61047600293810002138c211883300a6118c08e85d702a10476000800500a6138c2118463023a3cec4198f3d0bea13fc0a88f3d0dc215fc0028ec1002e36bc2dd855d23f24e2c2e4835d121e27bc0e08ee30766068436d4151a822056a08ec4e300a6108c7c896e90922482423186bd27b902f62fc80bc821f1f8c7f883e90239042e002902f1d81) (q (ReplayFast.packedGroup 6 0x31405889c5021e002c24b846d13c21ba456040efa4861d743e280ee82c71f140b1925b1432059c921875d1db9059e28b8f4282c703d43e285d122de1ef43ae83210b8e145c0b340158ba2222c107801481df3b74067401582c64fb43e287bd24861d74b6692352cfa02c44e290cf2db6008c1e1816f02d603bc80983290d4200520b5c7c502c61ef4921875d2d9a4fb401183c3246a59f405889c5219e48dcb6d837f0ba205ac768846d0652101441c8a3d14f629ac55f8ac111320ada0b7c0cd036a44820b5c1630f8a1ef4921875d2d9a48d486796db036a4484066908b2849058e1bf851702c61c6c35d837482cf404c0c891292d99058e3e285d110722f9c38a802302a302c4a884149877e2ed20a2c02328c9047601193e1016903461f28023016902f613d8b20816b02f405a8a4e817b02f434f8a56817b02f408e87d2817b047432040b5816a499452b40b58f2602d40588149017a290205ac0b501a229544f58a4081a305443c98129148a295c26580d114a2058c97884350872291c9f194fa81a3295c0688a470b52167c5268a49097a0522068ca571486034452585d3148228b40da943913ee02c2068c167149a147c52b8683148605140688a412cda28b20a2c6e70e1a0fc4308814482cf1db452187c5029217644938a2c82c7290c51687c5148a499452b81490dae4bc421c918f148d05465218fa30e86290205ec403120e295c05e8a5101a21b9c2018fdd14aa29340ac83f11586507409182b5086a096cab7823311b223b462487471489052652b80b123522902068c0b10292034449d41498162293432094f70a9a290205eca57294a242c3ee890511b20fc430881590ee63e0c11980e7016a02f4012907d2d520cbc15a90d7148902f652a80bd148a10e47bf8a4682471d0ca0e959507e104763a7861929f5044e9d08a46821f02c4a4383f0821b257c1ed410b93ba038616089c881ab03548be80e12ad61b8421b80e081e7185c1b5824b04be5d4425f802e81c303545be80e10b3e2e2a070cba702162eb4a528ba701c22e7c079810b175a183c06a8b7d120a230433381b316d9042e0708b9f01aa2df408585ad14a9042e8c68a5281e703845cf8159097a49d2070d14901ab03545cf80e117163f3c2d78a5481c303542d18b9e81ab03542ec80e1174e30645ec91a1257e437421a835901cf0fc4071c15916d503865178b7b234103563b680d51c4e2b5c4ea825c81af1b9c12d40d581aa1f145cf9153159503563e2917c817b295405e87c321f503462018a40817b290c1a38a2c816b28b452140a98ee6176c32a4021805a008413140a1a4ea1e0204ac09905fd019661e802306ad01362eb89f6802f005c5074043906e10243dd4017a4860cb48b740158086002eb4e86a8800b02fc1908dfc80033cf40268f35002a121479d800b1e7200142678e9900023c640e08f050086394406f85bd00c9001600b80431ca200147608035002a013479a84851e76037c03987eb112e002c79c84fb02d501360028ec10086394401a80170aca0014760856f002e010c728800b1e72106c01a80011e3221a47f8843b09a23a640e080a92269010e00a8489009a3cec00a800b1e72001476080171e6a010c20d84cd0ade10ec433886d10fa228c76a86ab091e3cfc0ac81fb0b710136246801580023c640058f39000a3b0400b8f370a0602541118015009a06342498f3529e615bc8a88497151221cc79f96bb1fe22a5c89a801b01fa4362026ce51000a3b0401a822300163ce479b801728d900561118f3700163ce40028ec1002e3cecb43887b0fd600549298e50802b002c79c82231e6e5a1c812889310ee228c439886910fe000478c80b50be6001476080151d320704782810103963cec04a841d0a06021c00b87db014216cc2db804d1e6a15a479f87ff02b2006c79886ab21b20a5c255815700564d1205ac0011e323cec04a80bd01be02d205ec00b1e72088c79b968710f61fac0008f19012a00147608017249202d673d8e50812b3cdc77185851dc6002c79c8f37012a5a1a053c3d1203502560028ec101fe005c43b8faf271e3cf2030cee300163ce479b80951e6a134474c80051d8203fc0058f390a06000478c801703823c140f18585226a018440240959dc6025479d8f37014e3a64079800b1e72005c08940a79dc6025479d84cb00163ce479b850300023c640028ec1002e36bc0e08f0503c6029c79884931ca200d406e858500e601843f040a78396014c74a87371f2a553c249819c812b002c79c80011e32133c74c81c11e0a078c0028ec101fe002c79c8095101e206c0d385bd1e7902560f180051d823cdc00b85852c31000679e80011e7617e4071800b1e7214140028ec1012a3cd4021841b099a1484449886b2cfd025604a8f3700023cf479d85f903c200147608489017a394204ac0011e7a3cec0f0800b1e72005c20e858100d221dc41587388003002c79c808701a23cd479e850503c2000405a8e51000a3b042b7841b002e12342b68f3680033cf405380011ca212341014001814e0c1479e80d50406001476080010a2239d477180cf00163ce40fa969f0129029e05380d71ca2001476080d11e6a010c79e801700e61f9c45185f724a1035e0058f3901a23cd420d8f3d000a3b0400b848d1dae3cda06acfaf0fce042a068cf3d03c2) (ReplayFast.packedGroup 6 0x454c09585552a5204bc017829707ca0f7c05e825d16862ea40588e9d04bd09760b1829f102627145b7851f1d3a0fe412e8148853f02c4978825f009a2d1214bc27d00464f8c22a8435053e204c5a1829725e22d5a14fc12b27c61154011827d08ae111421a91531ce23a7412e80b118f627143bd8c3718e63184374867d13110a5e4098b4325e2308213ec7c124bd09b6011976284bf00b412ec6d70c4a0b1c12e4167805e38acb99412b84be4e040b3812a84bf4d1c3c885550eda4e048f1812f0faa4f8c222802f18324a94a0e825f102616bc520425f99c602f212ec6c91fd21b3212dd381251a18943118e78849f1224b52423b92aa08ea125c24b049e11c40118f9c849f091c011824f0496096c12c876b2bd61e2c471802f0eca0e6c2cd424f849e092c011825b8c2e3e72127c24b0f1649ac986424d89de14fa125c69f049a008c3c5876b0f761e8c35086eb096657ac31b81570495093622c84471c7e1dac201824d2bd6093c3c242558f864832127d651146220547f3424d8806008c34f863702ae204a125c3a71025090669e87ac847738f40c28ed8845b10d4a60422b94321eea09cc0e30f8a038c2ee975d0271038e07180230dc9038e0588139026e008c56180e313d208aa071c023158604e4071823b169e0f7c1168b3c847704e41f083e517f208b6a7991f108ae27b4162941c81c7168c3ba80bd07ca319ca79843501c508ae70b85a30c7904e609c822b045a08ec01180b116b2089c5a1423b8f8a1764011883907a602c2116c0230f26280ca7d815707d2094c16941398272008c1f883e5162104e6011822d016208ac09c83e507be02d42d38227167904e60ac822b027208b411d8775004602c45a783e1044e2fe211dc0230bb218443ca8f83120a240c460857906de19b405a422d827208b438e8629045656e4ad241398f2608ec01194fb016208ac09c822787025074113858c845b08ac1168ab11efe08b43c9823b85a6008c295422d8c221e4c11581590bb208b45ec87951f06241448188c10af20dbc0118162845b02c4600878b1cc908ae0118793078104e61f081388447008c05e420b8416088a112d4750141088e01180a128ea271433e80230ef5082e10180230142046c10281190bc23a4c105822319a61a0466842238b4e080a105c02301421a0c666414d829a1a0c1058bec829b088c28d814d19a1088e33f86810a36082e0a68cd2840b2f04bad97708407017455d8ab504031a0c4e241fd8cc20f520fdc3e5017904360da810c83f30c1c10d926c83df06c4257888312821b5476d87b30d9107b61c890d5137d078601183c2839739b48609261019d072600d87948367008c52041a98c5e24120b0c8c102c2256c31941a78bba20e206cc0d924d1064e2f0845c831b1a0c3934189876e13d20b9c5e1048104563ae811482df188413e416b8da210c20b3c3b70cc504b631a812c82c703545da4115822a0d4a091d7ad1375043e30784391c1101ae01b806b0db103be30992b8817b02f43e080ef0d262e6a05ec0ef1736059c1f88123173e043c5a994e11742056405880bd02c5059ea7080ef173624cca1b410fa86e043ca70810ba83a50e41b095790362042a087c10f1732059c0948ba082cf20fca70416383ca2e62091c0ef1d162e6a087c0ef17360794a7040ef81de19eca70810f17421a040ac8981173d043eab080ef821e1dfc07786a3173d043ea708ba10ee6048c0328795120a23040878b65113e27a45cc410f97421dcc3ca8905118203bc5cf94e10dba2ec404f8b99068e0c0c0948233021d048e0778b9f1efe5382087c78b257a26ac1f840efa4ca2e840778b9913d25382077d4e1286e49945d092f1294a410421a8905121608cc46080ef16ca227c03293e328fe53ea077c6e304aa245c1f840e78f821dfc1de40bd96ca03bc3748b9b07721ba45cd86ab1742043c5c187750b3e039c032843528fe1e2c05e9436821f1ba45cd86e708fa043c03285ad28a62932087c47d0eda19e42aa87f481df03bc2f093470eda2e8408787710eea1dcc5c18b9b0aaa179c1b18766821f184435587950a0e039a077c06507ce10e45678123286d009e36e867b174647ea00bc02316820f945fe400b94be0e543e285d1001606fcb6685cb0eba02ec00b40158036028400a80271389018651e8ad902362c52013c11b00b9005600d9770801719a42e8900d00161afc05885d10be6008c4e2801503e60184867924301de1d743a985c72d9a009cb6d925b081a0334194820f03820f0c00088812d3a1cbc39a865129223a947ab8eab0dde3d52030c01500c2002a077c0230d7e02c42e890cf24861d743a985c72d9a009cb6d9237246a496c10783c303824ebc3a58ac9163101860f989fe802b002c3e287bd0e121c2c507400b802a1f142e881630016241c8b787bd22e21d7437385c72d9a1294b6d923703de084412284f10162271408796e901de059c33d849f0a6a01fc645805d00c2193476181771ddd059e28e80b1138a059c7a98497055206742368233157e1e3455c41678162264c5fa9279283503be4838023041e0f0a005c7c50ba25be40f9800b03220cb428b8f430819002e0f992430eba5b3491a80ef0652101410781c10016043e3e285d10c01002e921875d2d9a4fb401190cf246e17442e396db0eb629a41e1800105b6))))) (q (q (q (ReplayFast.packedGroup 6 0x18540518159010e021434690c704c25164a2d8f4c822b028c0ac80850d1a51647a340c98d1a3d1a056c3e500f502ae172807a80a30f9449b400f80f60f941144003814602c40e4877302720d2418892010006112c051824b05e5000e05180b103921dcc1a4800304f6028c058813903921dcc3ba8383010e02140078e690636323477480ab1e5d003e05180b10706003c0568083010e02040428e8d1e1e3c0c0ad8c8d09ba09bc7858f0d1e222f7441e4003814602c43c5904300060144064840907690146734904305b23de40148cdb0761000e8218051014602c40e48773069204e41c1811505aa26440018c8d28be515a001c2db001e000c0568083010e3c0478387c704dd045605180b103921dcc1a4813908121c648e44051814602c40e48773069204e43c580510442410c16b90012112406c17880c9019a0ed46138c8d118e515a028c0a3016207243b9834902b204e40438085062a1e8418c8e69063611fc6468f4d21320c9c32d8051022a3d8218dce690b250c6605181590106021418c4315814605640418085062a0c66784829d1e250c5605180b1027207243b983490f1639a486f847d2d490c4605182f597d604e2179c92b0b5e2802176c08701021362155c8a90106021c11482ed07c20aaa176c8a9133a0f8411442aba396267a114c083010e08a2124c8a9110e021c04082ab13fa002c2ea82488557020c04391cb0b8615444f1825d13e5092650391d313a508a64b391cb12dd01ee15593f105da241446c88a9045201ec4e380a30106021c011824906c21d0ca0e89df138624c416289b523b60d248e589bd135a210491f42ed814608a400d87950eea26c45f5812b137216a44d6422985564fc41b680a3016208a44de941727e508a6051898b0eee02c403d89c70106021c3418795120a22a4124804d136a472c2e189ad0aa209744d8407b81460bb4011895d00f602c41f4893d068e15042a9407b8046257417687cb0bba08a436883e9127a249c03d8755068e092437f906d23d2024c1ff422980462574176837f137a1f2c2f98083010e270c1f491db127a237c60e88af135a472c11442ed93720bcc05182ed124216a409c8fcf13590bce05182f3137a005c011895d07c214f44cc42f385560f844cc941727e10bb62d780a285a7008c49b42b78046259a14fc99b282e273a051c0a3053e028c1f289ca81470adc01180a305a60b961f393f1126d0b4e051893d00460fa44ae424993320f844ae40a789c2482a051c2bb143e028c04080870492021474f82c50592309c0538906849309240519505098a41b41648e6b035a3e5a168c3dd134909263b480230f820922051c0a30577008c9fa895d07be25620e2c9a107c225da051c7c1038a024c04c809f05b61da4051800f000602b40418087010a0af416895071e1e0bcc17882ed05765a547808f150c523bfc11e8831109a104c19b42bb838a0b4401182bb057226f2168c09912390aee04c8093057a1f0404f87690106021c04295071e1e0bcc8c7969505750af650282c906d20f64203800c8577020c04380852a0e3c3c77f82ed1e2a104c4d489b5135a25e44e142b987ca25da155c02312b907163e081c50ed20aac3d642b780460bdc9cf42ab80460bda14fc023130d092617b9334845326d400589b882e71d842ad85570ab2097c12483ad005d005e0628017045205cc00b80b102520a7c2d185a715fa0d6453841fb87c22d3a0b9c0c5002e08a400b80c5016204a414f8af906b229bc2d78c4a802f031409480b1053e1e4c155801702e62b7c1ac81e106fa32720b9c017025202c4155879302e60d640f0837d0b4607ea0b9c29f0b462b8200bc2b7002e008ca7040178572005c0d882b7055605cc0fd42b9856e02c4155801705760ae42f08129071a545a15cc2c905710ade155801701620af415b82ab002e0314094829f0362168c584817307ca2d8215bc5a3056d0af615c82cf17960aee2f081410faa115c3b2947f29e90ae61ed82b90eca1f5215cc3db06ce2f2a15bc0c5053e0adc0119572856f1ddc15580170bc21db4062812901621e4c36b8359059201340f0825f06fa0adc74491ba856f1a0c28f96f7065e02545e54017855603140588129053e1e4c00b83df15d20d640f0837d07ca2cf200bc3df0b46005a155c0c500460f9409480bd0d960aac2d18b6085570f9405885a927f224cc4f582b682c310e42d480bd02c2005a102c02327f1031609480b100465cd4155825d018a02f410283e5085908169789154818b02c41558cb504ba5cd401180c5056e0f840588cb5057216a405886290f262f34622820517ee310428f90411c825bda15cc023016232d41f282b781621e4c59a81632b76147c2d496f716f22d34197904104660f7c9858b3a818b02c409482ab196a09743c986292e6a008c64582b716962d7c59a816316d21e543079041120a242c11987dd07be2ce474e82c926162d8c197854f0e5223dc373834f018a20041ed42b78556097409483e50b5230b2155c0b12e6a0adc01182aa856f04a414f8b0b163a4bc421a843927c60192155c6f925e216a421a93e32a190a7e1f48023053e16bc05a85a905b60aac7e7950c8557008c14f85a329fd0a7e01187de852f351c69d87231a99097656e825c84fb417c181425d98323dfc13e802327c6115c2228455086a) (q (ReplayFast.packedGroup 6 0x8cc39392bd02bd02a60738c470046543405489e9187d02a6123838301e63114307867d00462d340738c47025641041f4890b0fba0924054944b0e4e039436c83091f7509260118b4d01e6311412383e915ee1ba462187432f61039e12380e70409091e1239265188d091e04b802313d2543204bd265188e30fc0798c450d062eec3bb87951206005c011800b17d62d3430d83510fb2183c04b8c4082bf1b9cb368c428097012c61f8247049503ce0af8c47009630fc123801724c209240118b4d046e2bdc36e806501e6168c61c415f8f86091c0328bf302bd012e34d804b1d1e311a025c9e90095092612382490497005c62380652aee2fccaad424984921e6462342499d16410462042478b1e072601184b882bf29b492f955881ab45fc3e180cf1d9e1d0418f87b8809703541bd804b2df904ae095813903921dd40af83e907c20f9457c874317f1057e0e4812b02721dd40118b4f2a020f7c3a18b3c825704ac0118beb06aa057c124802303921dcc123802303921dcc26a89d90ded09267be92c4848f279c37b400380061202057c003015d06e600181b88453000cc2f422780061052111c0031ff5084e001907a8397000c73041c580061f320c6c0030ff5062600188e082b7000c813414580063f7a08ac0032011030e36b85dd13a21eda055c0232a19009601280ab004a030caaf814481e71f0c0e590c106961fe206ac37f085503260198fa88187030c011852d09c9030e06180c88157008c05540c98046537a061c0c3004602c44f580aa8187008ca4f87c3015751ec5ca40258156030c4f480ab01860094064858928fa1a0c3ca8905118214b406a823320824af41f28c5d1266316a06ac7c50b121774079876d04ba249c05880d5044d03ce2ee858901aa4bfc54540bf817e030471d40d58d061e5448587dd0f8a12d48c8851d2dee063419786e715ce02c4161910681930094a3e8025002e032406a80f30e860452079c0f3022b0f945fd40f3802e50741b09439058a06c41f28c5d0b5224c461d8c5b00b61192056d43906c202b206ad4d7004903261f08024818749940a240adaaf206c44e440ab81560fa401240ab95f600960119265172e02ac5a88025065e0cd456689e9172202b400b80b10f8a2fac36b80c8815b02ac056802313d22e445a880c3172652949788905121623643ee80d501e60fc206ad07d2d520ad486b8b62818702b40118697031209ec05a85f1125216bc05e40ad804627a45c8823320822e4c34b80972b0626547e581391ed611f4b2e4097802e025c05840ab80460564341868101562e445c992cb0f0e25a2012d26500462e5c01287770eea1dcc1098b3117022e4c7b5827b0ec6549c2d780b4804b008c5a89265172e2efc37380ad01620fc43c5802517261a5c13d85ef0ce251e43068b911f0608cc0c483df16422cfa056c02324ca2e5cb7b8bbf0dce2d440568b9101862b3436b80d516c604a4079c74329050356011851f017a1f1486780c9a31e2e042cf8b728187008ca7640ada8225372055c02302b21a043868b928147028c17182e91b81028e6ca82e11b2d021e0208d3c810b07c4770408387060782040c69506f244e203dc20302962ffc091867d138901460288f510e4a3d8a028c71f0e423d3a007caff19a9000e051800f120a01440e4877306920ddc0014051801e241400180a3057601ec02887770f2a19ec340834902b60204499973108fa43f404b8b0e8103056c03d80a300a2003c48287770f2a1a041a486830576000c499894a80f70204028c07b00460142040c0a3001e24143bb87950cf6000c0408567125a0d1c48d40818146003c4828081069252940018023142e0354a08895081030aec0018e8b004624ccab5405187ca255a007c023015602b400780a30046014405e825d0b4625b2028c0030dae030a007c00f00a2032445480030146020c0438081010a472c0798115038a27e401182ab059204a400d809f25ae3a841518e9a838b000cb9382ba822b021c04188a92396000c4e6802312c20f84026899a81e703245d880230c52000c4b083e1053d0326064807b07ce24fc1698087010622a48e5894700060f84b93893880a30454079807b02b6008c02840f3810e020c454800f239603cc00180a302ae27e40268023038903ce265807b00460f94454800300f625dc11483df01e625620adc3e700f5045644382ed001d03264a183e9056d003e03d83e5056d000e1888003001e281a001c003014605648ed88db11864b9c09c843506224f8c051807b07ca0adc2d48222801f028c05881390b5204ac4f14003814602c404380850046000c48288d9001e0d24064840302b60b42064c0c90ed6003c1a48003120a236444380a300f6021408a83e720fa253c9f5824921ce281c8ef8bb113a5045608a8087010a28940adc6130d6d0456051845b0161032600783490006241446c8023014602c404380851426071483e86130806285c92586b8801f000c482807b00460ae405180b1022a0324a1c80a301620d8491f88a90046102c0da853f049a210400740c9814605640588087010a032491f947902ae1a3c12c824721123d3468d8f12819303243478eb48193028c058836502b2021c04280c90716055c3479233211e10a47a640c98146056404280c8822b028c05884090806008c17b8115071e) (ReplayFast.packedGroup 6 0x4c43a987a7000a342405d80db023a41bc00d81590fce05b4898882b1ab63e5c5168e86800b00143aa87530516563485e40bb9b0a1ea43d087a71a1204d40bf87c90481010e3aa875301ea010c06081530176191c23d8de30cea5014140828b0a26145c6cc8d091bce2b446f240bb81ea010c0e78769018237ac05d815902a613e406689c502c20004140828b1b3234240d28cab042a379c2f9981101be41fc11241a582621ea43b587a10ed21e9c3b780a1041609040e381bf1d6634946b98d5b03c6040c73e87e1103206920b0c64d0c96378c28c8dec82a7058406740c18ea61e84065822a81771d543d396250ed2073c0218deb01ea04c43d4876b0ea61e840678253226203041058de91bce09040e381bf1d6634946b98d5b0206054c05d8de48087073c3b4828903c2010c07a87530eb223fca18824903e60ec2021c1cf051208243b481e102621ea43a987a1164208ac3dd8043224214bcbdd42258ed227143b5876f0a4a1c7433e822484b31da43b6846a84af02bc3f041099a2e4aac69640c18196030406687550f4e06ec08442538196030439f41cf8262073c06587530f42094c7e681bb0f6d094e3a987a108f611cc42441cf8eda02640e74245802e2d620e7c1cf1f2e02b2102c3b71bd1073e0d387690ede03ac2038812834f1d4c3d087ba826b04d46ad40058eaa1d4c066800483371d4c3d087b682c31d4c3d0831f06421ee20abc7a90f425dfc302415187d22c8a09acd0902f23612098c76901d61d643b788132a2255e4ba48f96822308648bc911a82133e3436340eb8eda026205fcda7052a37aa056c76f0ed25442055cd031a1e194468c4099817e02b405880eb0156005c04c802312d62d62079c36721e103ae05680b101e61b4c075802b0dd503ae08780ab015a02c405f809902a204c47cc80f30ed6185c12c8157026a1b4c3c98ecd246638ac77d840702121d9ca8b81110f4a25941dd8fed0e2609140b0965301d603a40cd819903c1066e3508cde82c3073c75e846a82af2984715900e82a302b40558017017e0264011815716b104d6066892f0e2a5a643d18134826302b405880bf036203cc36986ea81e702b40558017017e04c404cc0b1001b0b2436b8099060241b41a28251001902660498099001b0af40d881ad001902b605680bf0e8602ac01186ca817f081405580230b5502b605689e9017d02b605580230de20f14a0e84032872277c15a81a3015a03cc70b85a9232903ce095890511b202ac011815101520f941f8861101e505460a8812b120a2364454801b004602f41f8816116c655bc2e086e7239253f20a8c12b120a006c1f2819b0b5230c2056c023015602fc378941d058a5a6405640c3868e1b74ae88f70817f10ac055c0ab018602fc17a40c3815602c44c687c50412084412280c2817f1d0c600800b017e157a055cbeb0156008c2cf8149aa020fa4a96413180462d62087c75301ce1f1409882b70292043c01182ab0f12167ca804149821e008c3bf8b5d02620f7c5a482532a21043e09880e70ea632cc0a482ab01ce002c011878b0f0e1e243b881510b3e00940af854f034e2d6433f83e5177a30bc1a8810e834f04c407387c50ea60ada0a8c13102a2039a0a4c0e7026205240a8c6d30ea65d920a4c13102921b4437e8ceb01cd05263bf878b2ed20aac073800b0efe1e246548787138a04c43e287710ea632cc1a894af28ea043c33e82b7251104c63c580b1034e039c005877f0f1232a43c389c505561f1401187710ea604c438e815117522e5c1f88b5d029202841f38ad91c4e42d44c48b6e82a302c4a3a80b1138a09bc00580230cfa05441a88e09087254444f282571929054605897688263039c3a9813113ca0542098c77f0f1602c43c3878901ce0aac0118131171a058c2d082b88263039c3c580b10efe002c3c389c5034e09bc3c48ca90ee2054415d8cf519e62fd466e8ce1192e045c1a884a72ea6103c47b88ab0c9604c215dc58f01cd0ae6382811c82a31dfc011878b02a1069e073837f00461dfc3bd81a72732039a0d3c2b901ce1dfc3e282bb034e2ca215dc77f01ce002c15c878919521e1c4e2878b0ee2002c15d976904af184c1a888f511ba095c96c42bb8f8a008c0d38ad885731dfc01194c48557008c3bf82ab2a1d0ade2ee89268557039c3e2878b016217743a9892701550a7e1f2816284a71d6c3af825284af0f9412b426f8c1e184c67842618a7e0f8a129d1e90f6a286a073c25304c21dfc3c48023039a0f94073902284a709bc129826f0eb60e22137c77f129209863c4877f0046393c0e640e781ce167462a40fb8d9e03ea12ac6510001093626b86c500dd092e34b9518835f109c0d74249abb61cf20e4c69b0dc21f0c489875b22fe1eec203866106820954076940e82bf313c0118b8681e72d7c1f892b516e502a60548c4103920794073c0f3188a057c616824701ce311c095890b0fba241446c801b039202a46208c3f049201943a386e700462d341f08bf72cda310ca0e89df056a42948e7424981e6311412380e7188e04ac48587dd003602a44ba8c4082bf008c0e4815f187e02a4230415f969a091c0738c4702562414460801b03920f845fb809f02be10d431992e704661d34621415f81e6311412380e7188e04ac48587dd120a230400d81c9015231047c28c490a3a))) (q (ReplayFast.packedGroup 6 0x3812009c0d102e201cc33d80c1000a0a0c00980f7032a063c24f8cf91a7634dc698851101ba01e49c387e11a7e400c0c88a271a9a0e8469c4013834e004c06880c10ea61d5c0368cf903161654010406d81a2030400987530eae00842ca818b1a8234cc7a48d488043034406080730ed60edc33d80050f521d4c3d0876f093e442c30285112db60084ada8cc50a9203b4477906d00d9004e0688073018200143d4876b0f421da43b6812108ee11f41418135031606540098d591b06181409d8dd8802703440608073024211dc1418135032a062c23e87a90ed61e843b4876d002633ec67f86051a2a04ee67780430bee160c3418cce802703440608073024211dc1418135032a062c02a847d0c8e05c406e80790fc21f9c3f49037200620ac427813b027e004c1108127005d004e06e8dab1aae36040ff81dd00261e0c2c18dc8827f0b6c183900b066e104c6bf413b81ba06540c5805502e21dac3b4876d0ede098c48f821703fe35546bf8dab10ba0c1c2f981cd05be5ef209ac7550ea619ec338864702e200143b5876f19f234ec6a08d37236e0c243f087e320061fbc805826b1a72085c09a824d17662c946a24135800a34ec16d82f100de4aac8d884cb20ce3512090c67b0275044e6a1864d1a6d0346039867b01821dac3b4876d093e144405d80d1022633e4020820b02ee06042bf93a319f633fc88685431251044e00287a90ed61d4c3ac87690eda1e9c1418695010204140838cfb06b605ec67f81c705fe289c1d881e081a302ec002876b0eda05f408982830d2a020408282db1ab2355418480d0822702ec0c2818302fa1d4c3d08d311a6603dc0f687ba81a3034442687e500f246dc0be8d5e81a303743a987590ed20ce439081e100360ec408e817d030a35ac43a8d5080e7030400287a90ed61e843b687a7026a122c7018d171bb600e406e807314460a0c6de8309236a1f843f187e90fde213c08986950102041416d8d69066e05f40684113901a00146ed818b1ad20a0c6de81951b2223f41c180dd02e24e1c6fb8113193635ec0e192351a5a3a446e541138b063872039c1350916345c0028ddb01ba380c01c80c10ed61db43b7856f03060104039857f0fc21f8c8018ff1022604fc01083b70506442c6de82470c8e0c24135801307ca048209fc1350916345c7018039000a376c06e818300e61f9c45187e310d21fbc020857f0ade14443aa87a705b604fc88596db082e384c21d91b1099634b407682f10a921b342f981390b7104fe002848b1c06345c6ed80dd08ee201c07e8fca822704d42458d170306380c2b7876d0ede044a09ac135093d04ee3aa87532a6104d614e80c081e31dac3b6842309b6118a060c0f1000a1dac3d3876f1a12378409a8287043e37acb5e84851bc6030432386491d0637b4289832b0e3604ecbaf93d305fd04ee16d8d09000a373406e87550f4e379436682f11a4a00cc40f85a1215503066f084851bc600146e680dd0f521dac3d0876d0f4e1dbc06097990846379446596eb048221eca4287eb02e201e2060c0051b9a03746f084db01824ab46f2413581e237840028491056104c61848ff3236904463a987a1027503c607880050f521dac3d0876d0f4e1dbc6e68d091bda0c3401c8111056237ac10f8721236e5b0c3f082db10e2135c362979f1a4a09046f182e10a22370c191856f03062fc454a41119a1203c41438001091600146e680dd1bda5fb46f140f1800a03c46e68d091bc600e48da87e110e203d67398de881e300143d4876b0f421e9c3b7848b056219ac75b821f01e234946e68d091bd646dc74187e30fde15bc12086c505b640648d893d31bc903c610f876b0ede135c0768eb70eaa1e9c17882431d461b342af8e76818337842748d24817f00e401b8d9c8087100409f4005800a0a64146804300fe0a8c05f974f0ea61e840cf85610eda04c43b4876f229a0e0c6c280011a12366406d8111039a02cc18b8ded0376379c1f28e2c817f010c0b88005054601fc68482991b3200dc03b87e3105e0a3400086a701ea04c43d487530f421da43b680990f76462c49a82db25020f949d540438086001409887690eda0a941518d09019a1ea43d087a702fa060c6ad8eb30481010e00282a3054a0a646848d99006e34246c281310f521e843d3876f017e090406081351ab6010c05a40bf9b0a04c43d4876f023205fc0e880b52c46356c021c3e52dd900160e78043000a0a8405f813101e233fc0a996230299054e00282a101e2010c67f81cf017e04c4b8680c1029b05ec67d40f1839e010c00280bf026203c40a680c102fa35420a6c7a91a6607440ba96231aa103c60e78043000a061405f40c18f521db43b796230c7d02fe1508131017602fc6c88d1704b217cc01b937526ba35a40ed96231af502ee3b4811d00364452002c0430ed2073c3b6800501760304066c099023903066848d850f521e843b687a70ede04d40bf81f50c7e090205dcdeb02621d543a9828b000202ec6f1864d0cea1da43b68aee81771ea43d087690eda12343e740058ed2073c6f580430262001406080bb01e20a2c00080cd138a05840a940cd8262073c0218deb000a030405d876b0eaa1e843d3801b02b205b4b128d5b217a094c0a640c1839e1dac3d08769023a080c0ac8343069620ea002c0430ed21dbc0e78d851bd6) (q (ReplayFast.packedGroup 6 0x2ec97e8a0c80a7121400280bf00a60304865805701a6036c6c181351bb1015e00287a70026034481f82fd000619ec24280ed0ed61db406090d12196014c05f805700ee1d543a9876901ba038c01b91b500ba1f9c41580f11c165e4cb428d890e7a021407a852f0cde01ea07ac005031e0aca078c1c71b125a1470540e381ba121403b876d0ede367c02e80351a6a58f40e381711afa01e43f3882b2d0a3692068c0c12196014c05f80130006121402b807701a2034c0718d9f1a3a00cc02e40e381a2432c03b8037236a1f8c3f7805d21a6349a02ec67b000a1dac3b48e39103e191c741827f0b4245ec02e40d38026000c02b80770cf600146e98d97006e207c8df85850c8e35641e4827e8183014c05f80130006121402b8077000a1dac3b4876d099614d429484e901a203046e98d97006e207c8df857f19de19f402140c181a203046cf8d1d0066207c2c08da4818300dc8da87e10fc621f43f792eb1a4e38e4281841d0c8e192425589db1a5d014e05f8013000a014c26584db09d236846ea81211a51014e05f80130006121402b8077000a1dac3b680c101da5d7c0298e071b4237542318037236a105c3f087e710e220ac91d8e150a26152406785f3141e07648708d8a818302fc0098003090a015c03b80d1000a03046d08dd51a52446c82a90d281831ea43b5876d0846030205fc003090a015c03b87a90ed61db405f8d1108465d7c26d80c181e228e48778ed103ad01de33d87550ea60cac3378076817f02fc24280e30f521e8406080ed0a92283c30240c1817e432c2428d0f002634040028d0700ae000c33d87690eda1e9c1818cf705d2434c3f890252dd65a1c323857f04fe45ecadf40bf890a343c20e850301c6004c68080051a0e015c00184cb09d233dc97587f10fda409443e923b2dd612ac68c86470d560cac38d40a79a0218ac68640a3800a028c6918d1d05ba348200fc32b0a26000c33d8013000a1dac3aa87530f421da43b687a70e360acc35580990f760e3c7b7827f05fa1b3400f8b23014e028c69180d31a3901de13882770221015e001867b00260302001c7530f42000c28987b6800705d40d380130006015c03b8491008a02fc084818102760014438900301ea364c8058d94821306643f088712006042400280f581ea374c6d68dd1083204fa07acc0d02a636cc7398dba817f004c0d381750006015c03b8491008a02fc148818103321f844388de301ea37820ccc0051c9a46d46c1418181ee289a05fc0bf02771f848da814c817f12444388109017e37146e38e731b9104266cf8d9d1ce6369205fc871206e017c002821b017e374c6e8841927ae07142bf858501fa35641cf985a817f1d4c3b48757217607e435583c5106a1a5c2cb8139138901de0028ddb1b4e127c70680dd006e01d43f087e310e2203480187ef2dd630347098dbd2dd201dc09d4057800605d40d38013000a122c2428ddb1b4e011406e80750fc21f8c40690030fde30346de80771b9642ec3558eb700ae387c3568e1280ef0ca46d380051bb601dc07690d31a5901de8b98a27191e38746b4823b20a635ea02bc0050916376c5eb978f09964bac69640038026000c242804502ea122c0028ddb01ba01d43f1882f0fc240dc32381a71b4e00146ed9271055a3dbc4598dcb042e0b7405f400382ea004c00287a90f421e9c0018ddb1b4e127c70680dd006e01dc2bf8041103e288c709805701e101de00180130c8e069c24f8da7000a376c3d39271055a3dbc459832905fa372c01490cb05f240fc16e985b099607cc11d81088007004c0d38175092201140cd87a90ea61db43ab80990b2224d4373851d0ed21db42568cef00ee21d43f08871000636247058f491bf5000e3b4876f0eda07343b58043095a11ac0c0858108ce5e547008da51b1e0814c2d823501fa000a0c0c76d0ed21dac021860f0ede07342358ca50e4e0fe44758e730ad60814a678bda82eb069c3d487530ed21db43ab8d170916343c0ba80991a2a16442c08875126a33fc2fb8cce82eb345c245817502c202aa071cd0f0eaa1d4c3ac87690f4e1d5c28785130a5214bc68886c71a2a16444a980e30b02331a0bacd170ed21db434b8099138905b668b8161852234220a9c0051ba630346da414d800a01d4726807701a2360c0c181c71a7504fe10c931a8277372c35590ba826b001406e80d11ba6071c2c080411a75048632992ea81a733dc85d8d2081a3001406e80d31a45030600282ac817f08e40fc4073838e288a022c0bf1a1a0114680406d838e3472015c23716b9004e009875500b203ac3b7876b005603c43d383af0d9a0b243b78769102500ae3d080c100260a0c3a9829d0eaa121433a876901d6271401085130e360cb43dd40219c1e5e6a009c01307d6069a009c0c10506004c06880730cf60304010806d1d060edc090802b0afe0102015d10b0056616a090c56f1bdd01b63d487552a320edc9234021802603440398021023219ec6d98db102761d543a981208043004c08c80d100e619ec3aa875300da357409080211ab901b600980d102e200140368dcf1a1601e43f0880d026904ee2b78e82826b39d46fa406d8026046406880730cf61d543a9806d02431c1c338406d8026034403980219d06046433d87550ed21e9c24f81990a2203dc0c88a270d9205644e2864b0ade) (ReplayFast.packedGroup 6 0x1469d80031bae341c708808d014a000c0028dd71a0e384402987a1096a1da43b79023000a373401a802b0fc63fc40538d5901fe047c05fc59d0081029e002818f0bf6360a052c0a500061dac3d087690eda12d400b80410afe010a052c005076e3732046c0530ed201de3b680cc80af167c020405380561f8c3f7800500a6060c69d405382e200143b5876d0ede52140298d230066451c0468dd1099628e2029c1710eda1dbc002869d038e04146c181791ab100ae002876b0eda1dbc1e58dd1223639f403a906f1b2e348c01a81711a7637340409485013e28e200accfb03ba33fa009c009000600146898db91bae368c70880a5181900260048003000a1dac3b4876f0056375c0298e19014203ac02b8013046e33cc19a8c728027001400180131c2200243b587690056014c70c807700ae446c3f4884f0506375c3b687a70ede02fc18182fd1ede49c41db80151be6351c80a81c71b1901de001802b1bcd014e1488de68057001400980090f521d643d087a700ee014c14880a705b600ac7b7897f070649c41db839307ae03046ed8da71bee35a417481e91a5a070c0e08a23131e09a2060c0050ed61da43b6876f01d6005410180c11ab234ec0bc81bf1b0503063b587690ede1c946798c7d2b36366c69a8411037e35f2015c291000a1dac3b4876f01820284075802b1b2e1c94a38402b81d60f9c01540c1800a376c6d382dd1b95029e029829100ee001400180131c2200243b587690eda1e9c3b780a71ede49c41db83930182028407580bf002a080c18180d30e4a034463e8d351b3610440e38d7c81a7001469d8d59038e05e46c140d1b0221fa442787250109030600280031c22017c6ed8da71bee35a401b830b03d2072c70f93d31c2613ec10940a780a60a4400280090f4e01dc17e80bf0026369c0018e110ea61e8488d87e1206e029c93887ba817f1dac3b480eb1645029e00287530f42376c6d38dcb247a02fc0fc86ab1c3e0f14195907912f5014e03b80050006004c70880090ea61e840298f6f1b9a36646e180bf223642ec6f687e10d560cac81b871b0f7607e406590f680a703ac029408587ca0cf2015c76b0ed21dbc015405384e60214029402b805631ca042c0051b9a1c8c6f687690ede0214a888d99006e00143a987a10f4e0bf49e98de509f608a43dd8bc91ab607ac6f44085800a37343b4876f0616377c201881280ef00141418dcd05060a1c6f580eb0e4a014e3b787690ef5004e00982831a11004e00481611a2e03ac3b4876b000a341c0018d130e4a33cc514876f014203943d382b31a02029cacd823706060bf4baf8f6f1a2249c41c984fb1a1633ec18581e902890026004816d0d2e001400180530026002432387a71c32030470f866b1c1a12746f5828300ed014e009800900060214029865f0cd6386470f80c1817e369c1418dea817f00dc391830d05ce5b0a029c00500060214708827500260024323876b0ede1a5c70c8e0d280a127427e86e7086a5af48de8da7006e46d43f087e310e220bcb758e132ebe014c6e5814f217602ee908823c810b00240b640778606369cbaf8037236a384c858901e8027002400286971bb50026009800500120a0c6e64013802600140048d070006375c33d86471b2e60443f4827b0566234c0424013800a002468380031bae037c33d86470f4e1c7c6ee866b1ba6127400982831b2e604401b87e3237e1fbc6ea975f1a460c0c02980a30115014e3618fc0802700146e680098006002439087251c3619ac001867b094100260098647000609ec029830d00ee0a0c04280051c22191c46788d510e21fac03a911b0012015c6d488f90cd6367a03bc053061a191c00980031bce02ec6f688cf11aa19ac43887eb1bc6601c00488f880a7191c00980030ed209d413d876f02c60014708867b0ed6014c02b8077056602ec46888d5109a1fac19c98071cfa0b6c01a824c8177191c3b680990d1101de3b48077010b1a2434287a10ede005c25a89ae80ef23543f5807902e2078202bcda30506379a029c037236a5b0c3f4823712e1004e0018d130e4a004a00fd75f2dd63442009c67b00061ea43d087690eda54ac3008cee800700143b587690eda004c001867b00a6127c02b8d07014e0ab400f831d08fa34643908cb719e5007e0098005000619ec02980571a0e029c156876b0ed203ac6798721003e346202bc0030cf6014c0098045000a1dac3b4876f00ae365c6e8862b029a1fa446982ad00ee0284075947480ef19ec24f87a90ed61e843b4876d0c8e11f413c8687008627c4bc38afe80af000c33d8013000a0ab40098053008a037400180750fd2234c33d849f0ed61d543d087690eda1e9c02b8647063a11f403b87211b52381431586870086056457f85350d8e166410791a280ef11f432387550eda1e9c3ab86890d0a3dd413c827b02b204a44f886c71d8e166202bc01300a6011406e800300ea1fa4427876b0ed21dbc050805707ca0cea02bc00301d61da43b5867b00a6127c00980050eda1d5c02b807706463dbc8bd807b02ca316203bc7690ed633cc00287550eda1e9c3b782fd1656566c0518d9d1b52045c75b84e10d99015e001867b002600143b4876b05661dbc050876d0f4e017402b809905fa054202ec67d0401015e74187690ed619ec002876d06463dbc00d917b00f6)))) (q (q (ReplayFast.packedGroup 6 0x36f401987e11cfa01d4696803500e500ce184829d00be387427f81b920b606246fb8d7b03d64ecc6b440318ea61d643b4876d0ede498c082965b03c1007e00e800500060054708802b00120aa415886970066379c000830900621f8400f8de909fe00e200fc0310fc2000c004802b002a379c000830900be007a018c003001200ac00a801d000a0aa41588697006638443d487a10eda1e9c3b78e7d00ea41bc6928031006a09040a381c710f100e602f905b031235cc0f581bf1ab6588c2bf808680670014708817120de1fa44278233000a3844019876b0ed21dbc0008309066e0b6c01c83e916ba41045aa40398ede1be2019c1711bce428c19a876d01321da43b7951120460f94855851f1a4a027c5b7401f9b0a02bc6f4401d800a000c00a8e110056002400e8001003e1dbc3b4816307ca1da43b68c7d195e02a200ec02b0006002400a801d00661da43b781630ed61db401c9115070601ac0318c7d015231c453c801b0256046c0d440638ed21dbc14f401f861205c483787e9109e007c19c40398ed21dbc0b1800500060054708802b00120074019830902e241bcbb587e8806700147088db91afe018c01c803300b236cc68f81712ebe41bc6db87eb0bf613ec8b2406380ea1fac44b90631b7501663b5876d0ede00c401a8039006600dc69b8db31a3e364c0a381c3010244ec86840539a3e071c69b401d8ed21dbc0b1800500060054708802b003a007c01e80750fd2213c042403d806a00cc01b806d1a69007600e80090ed61db414e803d1b7a014c16d8059222a020400d94cd1a6d016600180091b72007414e8005002a38443b587690eda1dbc0b8819520de34dc25187eb00825b0444b857f099633bc2f9852680a7007414e8009007a36f40018db9000a0054708802b0ed61db40298171032a41bc69b84a309421fac01a80590842225cb618463016e44ca029d1150036533469b81c71a3e00fe0199096807b00740028003002a38440158309003e0ce442687e5206a41bc488817100a5007e3b4876f07d2058a00ec00500060054708802b00120aa40008309003a05c4bea906e803b1da43b781630f521e843d3801d048200d41f48fa8803b1dac3b6876f00aa051c00e81c705b603246924015807a33e400f80151a1a00ac0048d030612018c0018d13007e3452029c383222900fe27f822719fe071c67b84d3007e03e201ec01f002a34343b4876d0ade0264660401f8006344c00a8d0d003e344426687a70f5213b401587251a2e0024681830900c6342414e8d0100a633e401e8cff209e3452029c76b0ed21db43b7837116ce011604c90b4807b34040018d13002a343468884cd0f4e1ea4276802b0012340c002876f038e0c0c67b82e9158e405a00fc02b0006344c3928d170d2e1c8c68c8015000a1ea43d087690eda1e9c9e98d05003e340417e82dd007a13dc02980451a1e5b6c2bf96b10082245430540458f4e00543d48003007a13dc0158d130e4a345c34b87231a324f4c68285170012340c03180e509fa011407481c7032233e468581c12c0233f2022c0151a1a10640018d1309fa014c3d387a9007a13dc01587251a2e1a5c3918d1927a6341400f8d0105ba002400282fd008a340c10e830900c603943b6876f00d233e434e81c301fa0414718822280d31da43b6876f00c302640304053800a002400f82a9076e00f401580031a261c9468b86970e4634649e98d051a020b743d382fd002a1ea43b587a10ed21db452d86b50afe010467c81950c1608c40628b1a807b00ac0018d130e4a345c34b801f000a00241548015007a126cb6d85990afe01041898cf8807b00ac0018d130e4a345c34b87231a324f4c682801f1a020b74002800905520054681911507060b2c35594950935007e01580031a261c940ae40158006344c01580150e4a00f468b40158056005402c801f19ee014c0048d030612000c68980e50ed61db419c884b0fde01a412180770996133c8688f771a2101de00287a7003e000c689802b01ca005467b805900a6002468183090672212c3f78851112e01a417f9693011e4d3427d8fbf1a32344432393d280d31dbc3b5876d2d82132c04840538ed60b6c170891f1a09007e00a815d003e000c689975f1a2213ec00a802b0012340c18480e50ed61db439296930672132c4269799204a1084687864d2dd500f60928014803f005402c802b0ed60b6c48f82df1a090056001802b0012340c18480631a26039400282ad090e343c27e8015003e014cbaf8d110eda1dbc020968719f24094b1e81c3038e056c0828e30803f00140048d011a0600ac00187a90ea61e843b4876d0f4e1d5c1818cf705d22a9cb5895bf0db2182c2bf838314e65e4200ac009000a0ab4243801f0156340c68786510006344c27e82a90d2e19ec680843500560c2403180e50f521dac3b687a7002a1294baf93d30a2e108c711830319ee3414553803d0db201a44258891031a0cdc35a83f30a42342c265832d14722fc2034c219204220bc05d830e802b000c68984fd00560024681830900c60394688841d00a601040348cf9204a06540c5801502b5014e2c08d14803f001400482ad090e343c6818d01043200ac0ff8751107a33dc43d801e8057000c0028dd71a0e384401587e710561da4029808d1b9a01dc002818b032a35648468d82811b) (q (ReplayFast.packedGroup 6 0x6000800300fe00246f58003000a1dac3a987690eda1dbc3ab846b0afe021cb6e81050b2e4b142468fa100f5002600187530ed21db43b78757091e001c235857f0b2e021c08296dc800f01fc0014001a146000c3aa87530ed2125c2468deb1bc6001c00086750c9a271403f94d2800f000c24b8deb092637843b587690eda1dbc142832b1b3227c4315815700fe2bfca6195ca80071d4c3d087bb0eae1d4c00985910eda000c00385410a62151400480050f421da43d38015095a1a9c3a08e0d1c3a376c872819101ba35a46c888ad0bee08fa00ac007000614c42a280050f421e9c33d874121ca06441968cab03ee004c33d849f0f4e000c3d080070a6e00143d487570b9258743b687530b22150400487690ede073425683e1002a359c6b18d511a9e35842fb85bd2f2a330a00ac0052e7e41846b88d791aee01e445687e08027004c0048007000600143d087a7090a122c3a08015034e0cb400c8d5f1c0237440f5858301ba32ac3c181f7020635d200cc7570ea616543b685410a6e1dac3b4876f008600440e680fb08720edc1f2804a802b000c00287a70f42001c24587410a8a43940d340138012001c001871d000a1e843d380131b9a37a400a8d850a8a15042fb801d090a122c6f0874100321fa4872884f203a377a00ec76f1bd21d4c3ab8de30b2216048c240158006001c00981f101ee37a43a987a70a8208540c380870b02378c24580d480271d4c3ab85951bd2356c0048007000605f4008819f033a071c692915f0fc2203482981bf1ae5002600387530eae34540048cfb0b2a160c0208cf9000600443b587690eda15040218d09032a33fc2fb8ccf076e005a004c0070012001468380030ed21db43d3876f002215fc0208cf9020a1a749318cf70606340417485412d6100463b4876d0a8211aa004cd091a2a001c3d487a10eda063c0c58cff0c0a33e42fb804100ca16042b78d0f090a3432003c003000a42da001c7530ed21db43b78757003e0044003818f0012000c2ca83e50399000e00880030f4212d2004c01f0022001c0ca80030f421da43b680a90012351c05f8057096a31aa004c003003e00440038015000a38440b8906f0fd2213c00e802b00121c940c78195076e1dac3d087690ede12d4009803106124bcc16d82452a2100c66de829d1b25004e3a987690eda1dbc3ab82e7066e0c141848ebd1a6e11e41b881cc800f005400280031c2200440b8906f0fd2213c00f83b7003a00ac00496150062001c019803705ce0cdc059830900e235fa003c0030056001c2098d8c800f1da40028009006a000c0089615003e0edc015801d002a38440b8906f0fc620bc02f87e10072001c00b87e9109e1dbca888413002635fa003c33507ca001a01cc3331afa368c0578da4806b00c400f8011000658541db801d00560024119829d006a104c019c76b0eaa1da43b6876f015203ac6398b5d18d62f141b98855118a3a9c2ce89c504963152018c01f0022000c0b8801d002a00ac004876d00620a7404c8035000a384405682db082600ca01ad4d91b1900ce83787e9109e0cdc0598309132e35fa018c003002200540028e1102e241bc3f4884f0fc620bc00f83b7003a00ac00487690ede0ab434b803301d600c46bf951100270c246be82db00264bca018c0eb0e4604640028e1102e241bc3f388a32e1a4f6c01892351b62366c6fc830927a637c427d81151aba48dc2bf85fb0b6d00c600287690f4e1dbc0184033800a005408c80030022007c1db802b0ed21e9c3b78d8d01d65c349ed8df3246a00c617e951080270f949404011803e00740028003002a384401580090026004401a80750fd2213c0198769006235fc01c8d7c80631da43b6803080671dbc14e80330e4a36446de817f061202d41f4841325e500ce3b4876d1b1a00c60bf80cc8023004c00f801d000a000c00a8e1100561ea43b5876d0ede00c414e80111b1a351c93180812c7e041408382f11aca24640bc81b280231ea43b587a10eda1e9c3b787251b22288c93180812c7e04141788d691b9605e40088e1c8063004c00f800500060054708802b00121db43b780311afe01646c98d3700ea1f843f188190fde434c68f869d038604146b78d55009e4972018c309006201a46be803303be366a019cd7d00be1ea430f8d531b4a095c83940318ed200f46dc4013803e0054015800900061da40188db90026351c01981c71b462ddc6954013802600ac0018009006236e400f80150ed61da41058e19053a00f601c8da28027000c00480311b72007c00a802b0c8e004c019803d1a8d00ce0028e110ed61db404081c705b600fc6954031803e007400a802b001200143d487550ea61e843d387250066191c12586970ce219d423d8259055a36f401e8a2304220644018403d8ed200d40418130806700ac00e87230e4a007c0028003002a38440048769006600f40298dbf007236a2029c0051c2201d43f187ef0fc220640318d9300c2434c02940619b2600143b4876d0f4e1dbc8698d1f038235bc080806b1b560bf416e806080d74f4c6db8dbb03ce01f2031c0051c2201d43f0805f0612018c0348d1d200607046b6806b1b2a4f4c6d08da503ce4a62035c769010642a2034c7690071018e03a87e30fde1da401c80890116036405193d31b4100e6041806a80671ea43d087a7053a) (ReplayFast.packedGroup 6 0x9e2c786dd0606024c203807480130d1c00480158046018a004c405002a00240f986dd00ee0854aed80e9006a0bfc8368233056a01043e1802703921d1406b801680ef00240f9820d00eb10147bf80e71ee100560f9800901ee1b743e18f7f002a039c17f83251ee1002636e800915a901ce024807187ca011a00dc01b009d01be889802480db079403240419382010200bc01704d901ae00b826e80d3005c08e4065802e2712031c0171025018600b877a80bf005c811405b802e045a02cc0171951015e00b94b880a7005ca884051802e4be2027c0171719013600b8c6a8097005c63e4049802e2dba023c017186d010e00b8b7e8083005c63d403f802e2f1201cc017163100ae9c58024803b155c0124017803a02648568023002e2d0c00e800d0132007412e8138803b005c0118b59004629a404c90fd0c3214fa00dc3e50055005e04c801b0aaa00e400b81730271006e00d8017007200fc04c80b10faa1b5c5e5825f058e0f1c7638f9705f9006e00b809900361c443fa401b81321f5404c931d003604ac48288c1086a18b4306802325ce0fc49788099088a0f9400e403f802e090c1288bcb0131007600e8c74807b06b40d8809f0dc64b5c13e80e08073000c04c4037a77e009200bc0990046005c86e8c190292008c2d38922802f008c534801715860d8412d80230292008c2d194e0806b07cc50c885680674994015403198d204f47ec402b98aa00c45378033189a00d4001802b120a04ac058801706b24372015cc55006229bc01a947f086a000c0198c4d0056008c5a788c107d24b9c57c835918a100d604c8c548067008c5a7803318a900c604c8003006100ce1f489e915f100c62f0813900462d3c303817313f62f2c018825f009a2fe2018c3c50b5e312c09c803115f205cc9e5814303f500c616d83e9169e050c0cb402b80360564341867f002e314c1af815e800300040d7402980025d92010c0011415007e00090ec803b00047b040198002389a00ac0012d29004e000956280230004a22400f80023f6a004c0011f29001e00087ac80074994adc85df089e15f40018193005a113c2ef8007058e1bcc4d34007800e050c5344003800648640c9802d089e050c0de80b104c1001e90c95b9000e000422782bf0d22177c60a857b14121d842ad80091dd6003c04f865d0a7d003e9ce904b0ae20b3c32b40098bbe113c15f869128fe026cabd81d5035a0852003d5b92432064c0008141089e0afc2ef802d000e412c16781ef01e5001e04f81c301e614fa002ce57030a3c7a001c00324320092001c0032b72113c01185bb158606f402d802d1795000e2ef844f00061c4402d95b51dd604bc37d4003800a14a429c80030749001601185df089e00147c284ed09621a440018a68800b008c37186d50f4628fc561400386c20ffc1ea83d7059a06b406740018eae1e9c3b687690f421d4c3d48003000201fc0048497091a501400380030012125c000848d280a00143d387a10e8201fc3b4876d18b22bbc010828f1bda37343908dea8013000c03f800f00021ea43aa87a10ed21db40088267002a1264009949708f600243e78a0f08d5004e3b680030022099c00a8001000a1e843d3874500fe003c3b58769002637747028e1b1c3e37b439294d3053633cc3158da880271db4001801104ce005400080050f421e9c3a2807f0ed61da4851814b00f6004a00ac00300fe00043a987690eda1d5c153848f0d2e0a4c6f68de30b2e09545774011800601fc3b4876d002215fc851846a8027376c3918e188023000c0078001000a1ea43d087a70082021c6a68d41052e0a6c14782a71a6a34dc7b98a22801f000c24a8001091250143d487530f421da43b687a70eae01fc00780078afe165c02082671a9a350c51194d3000d003e001807f092a00042449405000a1e9c3d0874109261da43b68c5915de008414780511bd5002600087550ea62f0a003c6491389000600180010536001c00187690eda01042bf8009091a428c0aa4009800e003c0008003054e0022007c00f0cf6000400187550ea642bc0098007000601fc020857f0ed61da4008820a8027001c007867b0002000c002876b0eaa1d4c3d087690f4e1d24009867500fe082a009c28f0005003e00380eb0006123424480130cf600143d087a70e921da43b6856f001e33046cb87251b45004e020857f0cf600143d087a70e9203ac00187690eda37446ff872502aa12d4a66400f8ed61da43b6856f0c5632e2003c00100060a9c00180050f521da43b687a70ede001c007830300261a6400a846b2b7e08240518ee121450056001876f0eda5b74014948500921d4c3d740138f4e00140078303000e03ac00080030f521dac3aa87a10ed21db451180132d6256fc14790ff04962c8a007c76901d6001c08e87a90ed61db400a8019003a007c69a862b1972048c2d092ff001d007e00180470f521d4c3d087690eda1dbca4281c72dba00a43d7860508d5007600187a90f421db43d38a23038e099c6c8817b1ad1005600187a90ea61e843b4876d0f4e1dbc24980151446071cb6e8267049e1f3a00cc0030eda35040e382671b0e05ec6af40158006000414780eb000a1ea43b587550ea61e843b4876d0f4e124c24487490cea01ec4e2860b038e044a009c0051a6a34ec174806e8013387470685810081))) (q (ReplayFast.packedGroup 6 0x17c2f28032803700dc01082b5058a009c17782eb007a0024014800d0d56008c005875f0f0e043c1eb8065231e010c017801d003500de01082b5058a009c177803d0f7600dc3df403d80120cbc0088017001a18440118003021e1efc37386b311b2018447687290e56017428e83450e2e12dc0db90cc804f0084013800d0d5600f4020853a807b00f489d40418b0e027c160803d0bc6008c1eb81d50ebe0da43df8a11040e000c9314027801a009c020801b8012008c3df87870036019201fc61107ca00fc023803306a2129c3be878e808347240088017001a184401082b50d66236c011800b07ca00fc02380332ea6239402180130a960092013c021056a004400b800d0c22008c00586e70d66237c45780410346010c1f2803f008e5d4c0134041806e0f5c3af87ba806f004400b800d0c22008415a86e70d66237c4468023001600243d287c5005e0f5c3b2802507ca017c030803f008e147cba994c1006610e412e8096805f1f140088017001a184435988df115e008c00581a300860f9402f804720a2009ea8a80368043004400b800d0d56008c0058009004e0f641ea9719035a010c1a7875f005e4b5c3dd87a30f4a5b3c04a82ff04663f2c04981c30f7e1b9c010894500ca010421a8ed31dd6016c23a805d025a015c81540418c6222fc1f288d701de011a017c3d50ebe49ac0048029065e0f543af83d9008606b4006802300163e5c1a287bf128a145c0dd806504ca00ba006c00d008100064d380011f9500e601580250062059a010c5170091007637380410c261acc03083e500be237c023801d111a129c19794a723a50046a0b8023039201040058011176201c4370802907ca0794032804b009a147c3748020806f02a412e8032805f007403840118026010c031802b004a1d842178010803b006c07788d911da0184a99805e80371ba403040118dc2059c48790ef0c85003eab0845700221214222800f0926006c33d8e7121ba05bc13a867303c202e2008c48500361114249867b1ce205bc7e9824304ea47c40f082ae801f006c56e848508ae006c7e980090cf6007400192a1088a115c249801b001e008c0278bcb2a5204bc13a82ad07d23f2c01c400f8012007422a8485088a115c00d867b086a00dc008857700a25ba402281070f0e3f44017800f0ce900de00b867b00061524ba192a10a3a00dc02080518cf65cc201bc003006e008c03940378c2253041fb8889110a179446188d70c624ad40118233056a02f417d8050803b006c288867b0a2619cc22b82751795006eab080230012115400b805d00c100160018037003a1564033801b0922125ca3f94f300d2016403583ef2c4600140d585bd030a3bf2035c1bf1d6601ac0be81aa80d73b242de8ef280b339540c2817d1e3a3acc778401b800600dc00e855900ce006c03580591ebd019e287806680d751fc09b84930341016600d8037003a01a402c96231865016678b85bd1ec9006e001805900d600dc2ad837d00da01a4a3f84851eb63d942c0801a80db05c40b48ec502ee3bd2035c0370ab200740018137037e3c5c02c806b0a5e019c7b285bd1ebd00de2f080032a5247c403485cf006e3acc77a805900d64884249817d1cb101ae07b821480b3032c10480090d6100de2f085cf23e201a4a94800300b2588c3e4803701963d9478b85bd1ebe019c01687f480b330cc1d583ee809316ec26240258b920092022c5cd0049010e0da80248063158c01240138bae0092008c5d30049002e005801f0022000c74e81cc8023002c00f80bd0dc60034020800902c600c4021810f008a4e145d885e3013e005c024809d00223e1421a950b0026182445f838506010046646852915ca0042024d5b504ca110c22985290a723b2c71589dd03f9004e46b8041094a323496c859128a201943b28013213d0116018800b003e0732018c00300170034020800902c601240188017001602f428f805900d61b9c0368025008a097402785e50b4a0fdcac98068808b0124020802502c6147c02180450b3a5304027888911864b9c33d8ba480db3a74027800b017a444c2ce804280d700240b18049001602f400680410062005c308806b2b52237c44688e9086a011412e804f0b7e485c012406b8092003402084a5094e018e7a1802480b300240b18049001602f428f800d008200c400b861100ca028437483f9045e506c0228025094a4aca005c031002e012400680410012058c0058025094e016403280a10dd20ea49088043086a17647314059908a51a438c9196806301b437080490012058c00680410dd200a405e851f0042009401892d92a06129415a810c8063003402080490012058c37486e1005202f428f8021004a236447687470cf600c2010c0ef11be22341168baa80130084352802100ee2bd43e180c7021e0024029c02300a5002600487ba804301d402c87c300421b74a4d4059804205ac03140219d162bd43e18079182e101c03d89eb039255e401080c7035a0d3c3af836107b21ee415a86e70f2e0104032801700d604b402c942080f701e4203807b0e66218203dcaf5125a14fa03ccaf50f8632acab880c701cd01de352801480eb557c00a406380462bd4561401f8dc6007a004cf7f0012163c203840501ce030a013c369067d00261a383d1064a002436e802705e2074c3d284070ff1) (q (ReplayFast.packedGroup 3 0xe085800180360014371809f0bc600643d8800303620f441e78000800700140018009000a178c04f81d52276006c3718407080a00343558023006a033c75e805501ee521401c803b09e50026002913b0bc6027c0ea801b003e101c20295db024e04cc0b3802d1391001600487c500160e74005825d0012177473181e10022003c00240118f8a25f2005c0090bba043c49a4009801a1aac011800b0012004400e80170086004c0128063005600c40b384c31042208c3ed90ef084a576a00bc01700e6129c1f2804b009a02a42a7843911d22224461889b279a0dc42a3401d8022005c006802300160974037803f07ca) (ReplayFast.packedGroup 1 0x126500a6005400080030f4a527a001c0012872507415a8003000a001c01786e708bd001600087a3293d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42108 : (runProg 6 (evenMask 217) (s42108,get4 s42108 0) p42108).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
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
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h44 h64 h69 h78 h84 h96 h100 h108 h111 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s42108 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3388,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z780 u14 14),Z4651,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1591,(R Z5516 u96 96),Z1591,Z1591⟩,⟨(R (R Z2501 u108 108) u111 111),(R Z6618 u111 111),(R (R Z2501 u108 108) u111 111),(R (R Z2501 u108 108) u111 111)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3665,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z997 84),Z4852,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1808,Z5710,Z1808,Z1808⟩,⟨Z2671,Z6902,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z392 1),Z3854,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1127 u94 94),(R Z5242 u96 96),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1987 7),Z5974,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2855,Z7314,Z2855,Z2855⟩⟩,⟨⟨(R u44 Z559 44),Z4302,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R Z1340 u94 94),Z5382,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u44 Z2194 44),Z6302,(R u44 Z2194 44),(R u44 Z2194 44)⟩,(R u121 Z3046 121)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3447,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),Z4702,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),Z5566,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z6713,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z296 u69 69),Z3727,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1013 84),Z4872,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R u100 Z1869 100) u108 108),Z5757,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6980,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨Z464,(R Z3999 u96 96),Z464,Z464⟩,⟨(R u71 Z1165 71),Z5298,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2052 u36 36),Z6054,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2885,(R Z7451 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R Z598 u108 108),Z4399,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1385,Z5401,Z1385,Z1385⟩,⟨(R u44 Z2246 44),Z6378,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u126 Z3200 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3519,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z890 u20 20),Z4785,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R Z1738 u36 36),(R Z5612 u96 96),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2610,Z6764,Z2610,Z2610⟩⟩,⟨⟨(R u71 Z322 71),Z3776,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1051,Z4901,Z1051,Z1051⟩,⟨(R Z1919 u69 69),Z5786,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2758,(R Z7097 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u78 Z484 78),Z4214,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1212,Z5333,Z1212,Z1212⟩,⟨(R u100 Z2073 100),Z6138,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2926,(R Z7596 u28 28),Z2926,Z2926⟩⟩,⟨⟨(R u78 Z680 78),(R Z4451 u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u84 Z1440 84),(R Z5436 u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6450,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3611,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z910,Z4811,Z910,Z910⟩,⟨Z1758,(R Z5630 u96 96),Z1758,Z1758⟩,⟨Z2651,Z6885,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z342 7),Z3818,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1079,Z5215,Z1079,Z1079⟩,⟨Z1954,Z5835,Z1954,Z1954⟩,⟨(R u126 Z2816 126),Z7214,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z532,Z4271,Z532,Z532⟩,⟨(R u121 Z1274 121),Z5364,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2125 121),Z6206,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2961 121),(R Z7761 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4571,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5488,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6538 u28 28),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3415,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u78 Z788 78),Z4662,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u127 Z1597 127),Z5540,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2505 u108 108) u111 111),Z6634,(R (R Z2505 u108 108) u111 111),(R (R Z2505 u108 108) u111 111)⟩⟩,⟨⟨Z247,Z3674,Z247,Z247⟩,⟨(R u84 Z1001 84),Z4859,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u100 Z1848 100),Z5736,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6916,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z421 65),Z3861,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1135 7),Z5259,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),(R Z5990 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z2859 127),(R Z7333 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z574,(R Z4318 u96 96),Z574,Z574⟩,⟨(R Z1365 u28 28),Z5386,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2206,Z6322,Z2206,Z2206⟩,(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3471,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),Z4721,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),Z5575,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z6733,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z306 7),Z3735,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1017 84),Z4881,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1893,Z5766,Z1893,Z1893⟩,⟨(R u100 (R u84 Z2712 84) 100),Z6990,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨Z469,Z4026,Z469,Z469⟩,⟨(R u71 Z1172 71),Z5308,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2057 100),Z6078,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7510,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z625,(R Z4427 u96 96),Z625,Z625⟩,⟨Z1389,Z5406,Z1389,Z1389⟩,⟨(R u44 Z2254 44),Z6398,(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R u126 Z3205 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3545,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z895,Z4790,Z895,Z895⟩,⟨Z1743,(R Z5617 u96 96),Z1743,Z1743⟩,⟨Z2619,Z6788,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z330 71),Z3784,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1058,Z5198,Z1058,Z1058⟩,⟨(R Z1923 u69 69),Z5796,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R Z2767 u125 125),(R Z7178 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z493,Z4226,Z493,Z493⟩,⟨Z1224,Z5338,Z1224,Z1224⟩,⟨Z2080,(R Z6158 u111 111),Z2080,Z2080⟩,⟨Z2930,(R Z7651 u28 28),Z2930,Z2930⟩⟩,⟨⟨(R u78 Z691 78),(R Z4462 u96 96),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1458,Z5464,Z1458,Z1458⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z6482 u111 111),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3633,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z938 u20 20),Z4819,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1787 u36 36),(R Z5635 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2657,Z6889,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z362 71),Z3825,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1088,Z5226,Z1088,Z1088⟩,⟨Z1963,Z5844,Z1963,Z1963⟩,⟨Z2826,Z7232,Z2826,Z2826⟩⟩,⟨⟨Z541,Z4277,Z541,Z541⟩,⟨(R u121 Z1280 121),Z5368,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2136,Z6226,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7768 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4594,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5496,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2422 u63 63),(R (R Z6558 u28 28) u111 111),(R Z2422 u63 63),(R Z2422 u63 63)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3425,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u78 Z799 78),Z4675,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1614,Z5546,Z1614,Z1614⟩,⟨(R u57 Z2512 57),Z6654,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R Z271 u14 14),Z3690,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u84 Z1005 84),Z4863,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u100 Z1856 100),Z5744,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u100 Z2698 100),Z6926,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u65 Z428 65),Z3875,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1143 7),Z5272,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2010 71),Z6006,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2864,Z7338,Z2864,Z2864⟩⟩,⟨⟨Z580,Z4338,Z580,Z580⟩,⟨Z1373,Z5391,Z1373,Z1373⟩,⟨(R (R Z2236 u108 108) u111 111),Z6342,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R u121 Z3060 121)⟩⟩,⟨⟨⟨Z35,Z3491,Z35,Z35⟩,⟨Z859,Z4774,Z859,Z859⟩,⟨(R u65 Z1704 65),(R Z5601 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6748,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z312 7),Z3750,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1021 84),Z4886,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1900,Z5771,Z1900,Z1900⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7000 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z476,Z4038,Z476,Z476⟩,⟨Z1184,Z5319,Z1184,Z1184⟩,⟨(R u100 Z2062 100),Z6102,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2912,(R Z7578 u28 28),Z2912,Z2912⟩⟩,⟨⟨(R u78 Z631 78),(R Z4435 u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1393,Z5412,Z1393,Z1393⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6414,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,(R u127 Z3244 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3551,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z902 84),Z4794,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1750 100),(R Z5621 u96 96),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2632,(R Z6808 u28 28),Z2632,Z2632⟩⟩,⟨⟨Z334,Z3795,Z334,Z334⟩,⟨(R Z1070 u69 69),Z5202,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1931,Z5802,Z1931,Z1931⟩,⟨(R u126 Z2800 126),(R Z7192 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z515,Z4243,Z515,Z515⟩,⟨(R u57 Z1239 57),(R Z5344 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2095 57),Z6174,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7696 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4535,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1487,Z5471,Z1487,Z1487⟩,⟨(R u126 Z2377 126),Z6502,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3319⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3642,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z944 84),(R Z4831 u96 96),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1791,(R Z5640 u96 96),Z1791,Z1791⟩,⟨Z2661,Z6893,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z366 71),Z3829,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1108,Z5231,Z1108,Z1108⟩,⟨Z1973,Z5858,Z1973,Z1973⟩,⟨(R Z2847 u63 63),(R Z7251 u28 28),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z546,Z4286,Z546,Z546⟩,⟨(R u30 Z1305 30),Z5373,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6250,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3018⟩,⟨⟨(R u71 Z736 71),Z4606,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1558,Z5503,Z1558,Z1558⟩,⟨(R Z2427 u63 63),Z6578,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3441,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),Z4686,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),Z5556,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),Z6682,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u78 Z290 78),Z3708,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u84 Z1009 84),Z4868,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R u100 Z1865 100) u108 108),Z5753,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R u100 Z2704 100),(R Z6961 u28 28),(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨Z440,Z3982,Z440,Z440⟩,⟨(R u7 Z1149 7),Z5283,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),Z6026,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 Z2869 127),(R Z7413 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4371 u96 96),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1378,Z5397,Z1378,Z1378⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z6362 u28 28),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3119⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3503,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z885 u20 20),Z4779,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1729,(R Z5608 u96 96),Z1729,Z1729⟩,⟨Z2602,(R Z6754 u28 28),Z2602,Z2602⟩⟩,⟨⟨(R u7 Z317 7),Z3756,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1038,Z4892,Z1038,Z1038⟩,⟨Z1908,Z5777,Z1908,Z1908⟩,⟨(R Z2745 u61 61),(R Z7043 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z480,Z4199,Z480,Z480⟩,⟨(R Z1205 u20 20),Z5329,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u100 Z2069 100),Z6122,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2921,(R Z7591 u28 28),Z2921,Z2921⟩⟩,⟨⟨Z641,(R Z4443 u96 96),Z641,Z641⟩,⟨(R u84 Z1429 84),Z5429,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u44 (R Z2268 u36 36) 44),Z6430,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3579,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z906 84),(R Z4800 u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u100 Z1754 100),(R Z5626 u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2644,(R Z6846 u28 28),Z2644,Z2644⟩⟩,⟨⟨(R u7 Z338 7),Z3803,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1075 u69 69),Z5206,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5809,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2809 126),Z7200,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z523,Z4259,Z523,Z523⟩,⟨(R u121 Z1265 121),(R Z5348 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2117 121),Z6190,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2953 121),(R (R Z7751 u28 28) u111 111),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z705,Z4554,Z705,Z705⟩,⟨(R (R Z1497 u94 94) u125 125),Z5478,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 Z2386 126),(R Z6522 u111 111),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3327⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3649,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z950 84),(R Z4835 u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u100 Z1796 100),(R Z5645 u96 96),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2665,(R Z6898 u111 111),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z370 71),Z3837,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1121,(R Z5238 u96 96),Z1121,Z1121⟩,⟨Z1977,Z5958,Z1977,Z1977⟩,⟨(R Z2851 u63 63),Z7266,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z551,Z4294,Z551,Z551⟩,⟨Z1328,Z5377,Z1328,Z1328⟩,⟨(R Z2186 u108 108),(R Z6282 u111 111),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z748 71),Z4627,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1577 u63 63),(R Z5512 u96 96),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2463,Z6598,Z2463,Z2463⟩,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3390,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z782 u14 14),Z4654,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u127 Z1592 127),(R Z5517 u96 96),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2502 u108 108) u111 111),Z6622,(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3670,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z998 84),Z4853,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1817,Z5715,Z1817,Z1817⟩,⟨Z2677,Z6903,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z398 1),Z3858,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1128 u94 94),(R Z5243 u96 96),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1990 7),Z5978,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z2856 127),Z7320,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u44 Z561 44),Z4303,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1341,Z5383,Z1341,Z1341⟩,⟨(R u44 Z2196 44),Z6306,(R u44 Z2196 44),(R u44 Z2196 44)⟩,(R u121 Z3047 121)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3449,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),Z4703,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),Z5567,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2550 121),Z6717,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3729,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1014 84),Z4873,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R (R u100 Z1870 100) u108 108),Z5758,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R u100 Z2709 100),Z6981,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R Z465 u14 14),Z4010,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u71 Z1167 71),Z5301,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2053 u36 36),Z6058,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2888,Z7456,Z2888,Z2888⟩⟩,⟨⟨Z599,Z4403,Z599,Z599⟩,⟨Z1386,Z5403,Z1386,Z1386⟩,⟨(R u44 Z2248 44),Z6382,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u126 Z3201 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3521,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z891 84),(R Z4786 u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1739 100),(R Z5613 u96 96),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2611,(R Z6769 u28 28),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z327 71),Z3778,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1053,Z5194,Z1053,Z1053⟩,⟨(R Z1920 u69 69),Z5789,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2761,(R Z7130 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u78 Z485 78),Z4215,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u84 Z1215 84),Z5334,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u100 Z2074 100),Z6142,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2927,Z7637,Z2927,Z2927⟩⟩,⟨⟨(R u78 Z683 78),(R Z4455 u96 96),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1443 u96 96),(R Z5439 u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6454 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3613,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z915,(R Z4813 u96 96),Z915,Z915⟩,⟨Z1763,(R Z5632 u96 96),Z1763,Z1763⟩,⟨Z2652,Z6886,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z343 7),Z3821,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1082,Z5218,Z1082,Z1082⟩,⟨Z1957,Z5838,Z1957,Z1957⟩,⟨(R u126 Z2818 126),(R Z7217 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z535,Z4273,Z535,Z535⟩,⟨(R u121 Z1276 121),Z5365,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),Z6210,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2962 121),(R Z7762 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4575,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5489,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6542 u28 28),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3420,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z791,Z4666,Z791,Z791⟩,⟨(R u127 Z1598 127),Z5542,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2506 u108 108),(R Z6642 u111 111),(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R Z268 u14 14),Z3675,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u84 Z1002 84),Z4860,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u100 Z1850 100),Z5738,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R (R Z2692 u20 20) u36 36),Z6919,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z422 65),Z3862,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1137 7),Z5261,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),Z5994,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z2860 127),Z7335,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z575,(R Z4319 u96 96),Z575,Z575⟩,⟨Z1369,Z5387,Z1369,Z1369⟩,⟨Z2207,Z6326,Z2207,Z2207⟩,(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3472,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z853 65),Z4722,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1700 65),Z5582,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,Z6735,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z308 7),Z3737,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1018 84),Z4883,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1894,Z5768,Z1894,Z1894⟩,⟨Z2719,(R Z6994 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z470,Z4027,Z470,Z470⟩,⟨(R u71 Z1174 71),Z5310,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2058,Z6082,Z2058,Z2058⟩,⟨(R (R Z2902 u54 54) u64 64),Z7520,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4430 u96 96),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1390,Z5408,Z1390,Z1390⟩,⟨(R u44 Z2255 44),Z6402,(R u44 Z2255 44),(R u44 Z2255 44)⟩,(R u126 Z3207 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3546,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z897,Z4791,Z897,Z897⟩,⟨Z1744,(R Z5618 u96 96),Z1744,Z1744⟩,⟨Z2620,Z6791,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z331 71),Z3786,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1060,Z5199,Z1060,Z1060⟩,⟨Z1924,Z5797,Z1924,Z1924⟩,⟨(R Z2769 u125 125),Z7188,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z499,Z4231,Z499,Z499⟩,⟨(R u84 Z1227 84),(R Z5341 u96 96),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2083,Z6162,Z2083,Z2083⟩,⟨(R u57 Z2945 57),(R Z7675 u111 111),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4463 u96 96),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1461,Z5466,Z1461,Z1461⟩,⟨(R (R Z2345 u111 111) u125 125),Z6486,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3635,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z940 u20 20),Z4824,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1788 u36 36),(R Z5636 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2658,Z6890,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z363 71),Z3826,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1103,Z5228,Z1103,Z1103⟩,⟨Z1966,Z5845,Z1966,Z1966⟩,⟨Z2828,Z7243,Z2828,Z2828⟩⟩,⟨⟨Z543,Z4278,Z543,Z543⟩,⟨Z1282,Z5369,Z1282,Z1282⟩,⟨(R u44 Z2138 44),Z6230,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7788 u111 111),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4598,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1553,Z5499,Z1553,Z1553⟩,⟨Z2423,(R Z6562 u28 28),Z2423,Z2423⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3427,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z802,Z4679,Z802,Z802⟩,⟨(R u30 Z1620 30),Z5549,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u57 Z2518 57),Z6666,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u78 Z287 78),Z3691,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u84 Z1006 84),Z4864,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u100 Z1857 100),Z5745,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u100 Z2700 100),(R Z6929 u111 111),(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u65 Z430 65),Z3881,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1145 7),Z5274,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2013 71),Z6010,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z2865 127),Z7341,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z583,Z4354,Z583,Z583⟩,⟨Z1375,Z5392,Z1375,Z1375⟩,⟨(R (R Z2237 u108 108) u111 111),Z6350,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3071⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3498,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z864,Z4775,Z864,Z864⟩,⟨Z1706,(R Z5602 u96 96),Z1706,Z1706⟩,⟨(R (R Z2586 u54 54) u58 58),Z6749,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z314 7),Z3752,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1022 84),Z4887,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1902,Z5772,Z1902,Z1902⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7024 u111 111),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u78 Z477 78),Z4042,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1191,Z5320,Z1191,Z1191⟩,⟨Z2064,Z6110,Z2064,Z2064⟩,⟨Z2914,(R Z7588 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u78 Z632 78),(R Z4438 u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u84 Z1422 84),Z5413,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6418,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,(R u127 Z3246 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3564,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z903 84),Z4795,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1751 100),(R Z5622 u96 96),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2634,Z6818,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z335 7),Z3799,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1072 u69 69),Z5203,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1937,Z5804,Z1937,Z1937⟩,⟨(R u126 Z2803 126),Z7195,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z518,Z4246,Z518,Z518⟩,⟨(R u57 Z1248 57),(R Z5345 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2102 57),Z6178,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2949 121),(R Z7739 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4539,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1490,Z5473,Z1490,Z1490⟩,⟨(R u126 Z2380 126),Z6506,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3321⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3644,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z945 84),(R Z4832 u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u100 Z1792 100),(R Z5641 u96 96),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2662,Z6894,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z367 71),Z3830,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1112,Z5232,Z1112,Z1112⟩,⟨Z1974,Z5860,Z1974,Z1974⟩,⟨Z2848,(R (R Z7254 u28 28) u111 111),Z2848,Z2848⟩⟩,⟨⟨Z547,Z4287,Z547,Z547⟩,⟨(R (R Z1312 u28 28) u58 58),Z5374,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2171,(R Z6254 u28 28),Z2171,Z2171⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z739 71),Z4607,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1559,Z5504,Z1559,Z1559⟩,⟨Z2454,Z6582,Z2454,Z2454⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3443,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),Z4695,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),Z5557,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),Z6686,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u78 Z291 78),Z3710,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u84 Z1010 84),Z4869,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R u100 Z1866 100) u108 108),Z5754,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u84 Z2705 84),(R Z6972 u28 28),(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨Z456,Z3986,Z456,Z456⟩,⟨(R u71 Z1158 71),Z5292,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2024 u111 111),Z6030,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2874,Z7418,Z2874,Z2874⟩⟩,⟨⟨(R Z595 u108 108),Z4379,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1379,Z5398,Z1379,Z1379⟩,⟨(R Z2241 u111 111),Z6366,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R Z3120 u108 108)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3505,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z886 u20 20),Z4781,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z1734 u36 36),(R Z5609 u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2605,Z6757,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z319 71),Z3757,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1044,Z4895,Z1044,Z1044⟩,⟨Z1909,Z5780,Z1909,Z1909⟩,⟨Z2748,Z7051,Z2748,Z2748⟩⟩,⟨⟨Z481,(R Z4202 u96 96),Z481,Z481⟩,⟨(R Z1207 u20 20),Z5330,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2070,Z6126,Z2070,Z2070⟩,⟨Z2923,(R Z7592 u28 28),Z2923,Z2923⟩⟩,⟨⟨Z644,(R Z4446 u96 96),Z644,Z644⟩,⟨(R u84 Z1434 84),(R Z5433 u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2295,(R Z6438 u111 111),Z2295,Z2295⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨Z87,Z3606,Z87,Z87⟩,⟨Z907,Z4803,Z907,Z907⟩,⟨Z1755,(R Z5627 u96 96),Z1755,Z1755⟩,⟨Z2645,(R Z6847 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R u7 Z339 7),Z3805,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1076,Z5208,Z1076,Z1076⟩,⟨Z1951,Z5812,Z1951,Z1951⟩,⟨(R u126 Z2812 126),Z7201,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z525,(R Z4262 u96 96),Z525,Z525⟩,⟨(R u121 Z1268 121),(R Z5349 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2119 121),(R Z6194 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2955 121),(R Z7752 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4562,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5479,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2388 126),Z6526,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3328⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3651,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z952 84),(R Z4836 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u100 Z1797 100),(R Z5648 u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2666,Z6899,Z2666,Z2666⟩⟩,⟨⟨Z386,Z3839,Z386,Z386⟩,⟨(R Z1123 u94 94),(R Z5239 u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1981 7),Z5962,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2852,Z7272,Z2852,Z2852⟩⟩,⟨⟨(R u44 Z553 44),Z4295,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R Z1336 u94 94),Z5378,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2187,Z6286,Z2187,Z2187⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z754 u111 111),Z4631,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R Z1578 u63 63),(R Z5513 u96 96),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u44 Z2472 44),Z6602,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z783,Z4655,Z783,Z783⟩,⟨(R u127 Z1594 127),(R Z5518 u96 96),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2503 u108 108) u111 111),Z6626,(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3671,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z999 84),Z4854,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u100 Z1845 100),Z5718,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6905,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z415 65),Z3859,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1129,(R Z5244 u96 96),Z1129,Z1129⟩,⟨(R u7 Z1992 7),Z5982,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2857,(R Z7322 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u44 Z564 44),Z4306,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1358,Z5384,Z1358,Z1358⟩,⟨(R u44 Z2198 44),(R Z6310 u28 28),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u121 Z3048 121)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3469,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),Z4711,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1694 65),Z5570,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2551 121),Z6719,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3732,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1015 84),Z4874,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1871,Z5759,Z1871,Z1871⟩,⟨(R u84 Z2710 84),(R Z6982 u28 28),(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R Z466 u14 14),Z4014,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u71 Z1169 71),Z5304,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2055 u36 36),(R Z6062 u28 28),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2897,(R Z7458 u111 111),Z2897,Z2897⟩⟩,⟨⟨(R Z620 u14 14),Z4407,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1387,Z5404,Z1387,Z1387⟩,⟨(R u44 Z2249 44),(R Z6390 u111 111),(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u126 Z3202 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3522,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z892 84),Z4788,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1740 100),(R Z5614 u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2612,(R Z6783 u28 28),Z2612,Z2612⟩⟩,⟨⟨(R u71 Z328 71),Z3780,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1054,(R Z5195 u96 96),Z1054,Z1054⟩,⟨(R Z1921 u69 69),Z5791,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2764,(R Z7135 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z486,Z4218,Z486,Z486⟩,⟨(R u84 Z1220 84),Z5335,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u100 Z2075 100),Z6146,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2928,Z7641,Z2928,Z2928⟩⟩,⟨⟨(R u78 Z687 78),(R Z4458 u96 96),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1447,(R Z5441 u96 96),Z1447,Z1447⟩,⟨Z2339,Z6462,Z2339,Z2339⟩,(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3617,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,Z4816,Z917,Z917⟩,⟨Z1765,(R Z5633 u96 96),Z1765,Z1765⟩,⟨Z2655,Z6887,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z344 7),Z3823,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u30 Z1084 30),(R Z5222 u96 96),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z1959,Z5840,Z1959,Z1959⟩,⟨Z2821,Z7226,Z2821,Z2821⟩⟩,⟨⟨Z538,Z4274,Z538,Z538⟩,⟨(R u121 Z1277 121),Z5366,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),Z6214,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2963 121),(R (R Z7766 u28 28) u111 111),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4578,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5494,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2402,(R Z6546 u28 28),Z2402,Z2402⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3422,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u78 Z795 78),Z4667,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R Z1600 u96 96),Z5544,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2507,Z6646,Z2507,Z2507⟩⟩,⟨⟨(R Z269 u14 14),Z3677,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u84 Z1003 84),Z4861,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u100 Z1851 100),Z5740,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u100 Z2695 100),Z6920,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u65 Z424 65),Z3866,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1139 7),Z5268,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),Z5998,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 Z2862 127),Z7336,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z577,Z4330,Z577,Z577⟩,⟨Z1370,Z5388,Z1370,Z1370⟩,⟨Z2230,Z6330,Z2230,Z2230⟩,(R u121 Z3058 121)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3475,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),Z4768,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1701 65),(R Z5598 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6738 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z309 7),Z3738,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1019 84),Z4884,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1897,Z5769,Z1897,Z1897⟩,⟨Z2735,(R Z6996 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u78 Z472 78),Z4030,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u71 Z1175 71),Z5317,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2059,Z6094,Z2059,Z2059⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7568 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4431 u96 96),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1391,Z5409,Z1391,Z1391⟩,⟨(R u44 Z2258 44),Z6406,(R u44 Z2258 44),(R u44 Z2258 44)⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3547,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z899,Z4792,Z899,Z899⟩,⟨Z1746,(R Z5619 u96 96),Z1746,Z1746⟩,⟨Z2623,Z6794,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z332 71),Z3787,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1064,Z5200,Z1064,Z1064⟩,⟨Z1925,Z5799,Z1925,Z1925⟩,⟨(R Z2770 u125 125),Z7189,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z503,Z4235,Z503,Z503⟩,⟨(R Z1232 u96 96),(R Z5342 u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u57 Z2086 57),Z6166,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2946 57),Z7676,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4523,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1484,Z5468,Z1484,Z1484⟩,⟨(R Z2346 u125 125),(R Z6494 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3637,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z942 u20 20),(R Z4828 u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1789 u36 36),(R Z5638 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2659,(R Z6891 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z364 71),Z3827,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1105,Z5229,Z1105,Z1105⟩,⟨Z1971,Z5848,Z1971,Z1971⟩,⟨Z2832,Z7247,Z2832,Z2832⟩⟩,⟨⟨Z544,Z4279,Z544,Z544⟩,⟨Z1288,Z5370,Z1288,Z1288⟩,⟨(R u44 Z2140 44),Z6238,(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z725 7),Z4602,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1554,Z5500,Z1554,Z1554⟩,⟨(R Z2425 u63 63),(R Z6566 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3428,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z809 u96 96),Z4682,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5551,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2535 121),Z6670,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u78 Z288 78),Z3692,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u84 Z1007 84),Z4865,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u100 Z1860 100),Z5748,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u84 Z2701 84),Z6931,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u65 Z431 65),(R Z3923 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1146 7),Z5275,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),(R Z6018 u111 111),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z2866 127),Z7347,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z584,Z4362,Z584,Z584⟩,⟨Z1376,Z5394,Z1376,Z1376⟩,⟨(R (R Z2238 u108 108) u111 111),Z6354,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3500,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z873,Z4777,Z873,Z873⟩,⟨Z1712,(R Z5604 u96 96),Z1712,Z1712⟩,⟨Z2592,Z6751,Z2592,Z2592⟩⟩,⟨⟨(R u7 Z315 7),Z3753,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1023,Z4889,Z1023,Z1023⟩,⟨Z1903,Z5774,Z1903,Z1903⟩,⟨(R (R Z2743 u54 54) u61 61),Z7038,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u78 Z478 78),Z4190,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1197,Z5322,Z1197,Z1197⟩,⟨(R u100 Z2067 100),Z6114,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2916,(R Z7589 u28 28),Z2916,Z2916⟩⟩,⟨⟨(R u78 Z635 78),(R Z4439 u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1423,Z5415,Z1423,Z1423⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6422,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3568,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z904 84),Z4796,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1752 100),(R Z5623 u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2635,(R Z6842 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z336 7),Z3800,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1073 u69 69),Z5204,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5805,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2806 126),Z7197,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z519,Z4254,Z519,Z519⟩,⟨(R u57 Z1250 57),(R Z5346 u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2112 121),Z6182,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2951 121),(R Z7741 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4542,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5474,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 Z2382 126),Z6510,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3322⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3645,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z947 84),(R Z4833 u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u100 Z1793 100),(R Z5643 u96 96),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2663,Z6895,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z368 71),Z3833,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1114,Z5233,Z1114,Z1114⟩,⟨Z1975,Z5869,Z1975,Z1975⟩,⟨(R Z2849 u63 63),(R Z7255 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z548,Z4290,Z548,Z548⟩,⟨Z1317,Z5375,Z1317,Z1317⟩,⟨(R Z2183 u108 108),Z6262,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z742 71),Z4610,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1564,Z5506,Z1564,Z1564⟩,⟨(R u44 Z2459 44),(R Z6590 u111 111),(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3445,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),Z4698,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),Z5561,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2544 121),(R Z6702 u111 111),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z292,Z3713,Z292,Z292⟩,⟨(R u84 Z1011 84),Z4870,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u100 Z1867 100),Z5755,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u100 Z2706 100),Z6975,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R Z461 u14 14),Z3994,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u71 Z1161 71),Z5293,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,Z6046,Z2030,Z2030⟩,⟨Z2878,(R Z7447 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R Z596 u108 108),Z4383,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1381,Z5399,Z1381,Z1381⟩,⟨(R u44 Z2243 44),Z6370,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R Z3121 u108 108)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3506,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z887 u20 20),Z4782,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1735 u36 36),(R Z5610 u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2607,Z6762,Z2607,Z2607⟩⟩,⟨⟨(R u71 Z320 71),Z3763,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1046,Z4896,Z1046,Z1046⟩,⟨Z1911,Z5781,Z1911,Z1911⟩,⟨Z2749,Z7052,Z2749,Z2749⟩⟩,⟨⟨Z482,(R Z4203 u96 96),Z482,Z482⟩,⟨(R Z1208 u20 20),Z5331,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2071,(R Z6130 u28 28),Z2071,Z2071⟩,⟨Z2924,(R (R Z7594 u28 28) u111 111),Z2924,Z2924⟩⟩,⟨⟨(R Z651 u69 69),(R Z4447 u96 96),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u84 Z1435 84),(R Z5434 u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2310,Z6442,Z2310,Z2310⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨Z88,Z3609,Z88,Z88⟩,⟨Z908,Z4804,Z908,Z908⟩,⟨Z1756,(R Z5628 u96 96),Z1756,Z1756⟩,⟨Z2646,Z6868,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z340 7),Z3806,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1077,(R Z5209 u96 96),Z1077,Z1077⟩,⟨Z1952,Z5814,Z1952,Z1952⟩,⟨(R u126 Z2813 126),Z7203,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z526,(R Z4263 u96 96),Z526,Z526⟩,⟨(R u121 Z1270 121),(R Z5350 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2121 121),Z6198,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2956 121),(R Z7753 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4566,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1499 u125 125),Z5481,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6530,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3335⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3661,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z958,Z4849,Z958,Z958⟩,⟨(R u100 Z1799 100),(R Z5650 u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2667,Z6900,Z2667,Z2667⟩⟩,⟨⟨Z387,Z3840,Z387,Z387⟩,⟨(R Z1124 u94 94),(R Z5240 u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1984 7),Z5966,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z2853 127),(R Z7297 u28 28),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u44 Z555 44),Z4298,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R Z1337 u94 94),Z5379,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2188 u108 108),Z6294,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u57 Z3034 57)⟩,⟨⟨Z758,Z4635,Z758,Z758⟩,⟨(R Z1579 u63 63),(R Z5514 u96 96),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2495,Z6606,Z2495,Z2495⟩,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3413,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u78 Z785 78),Z4659,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u127 Z1595 127),(R Z5519 u96 96),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2504 u111 111),Z6630,(R Z2504 u111 111),(R Z2504 u111 111)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3672,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1000 84),Z4857,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u100 Z1847 100),Z5723,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6906,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z418 65),Z3860,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1132 7),(R Z5245 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),Z5986,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2858,Z7326,Z2858,Z2858⟩⟩,⟨⟨Z573,Z4307,Z573,Z573⟩,⟨(R Z1364 u28 28),Z5385,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2200,Z6318,Z2200,Z2200⟩,(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3470,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),Z4714,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1695 65),Z5572,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2556,Z6720,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z305 7),Z3733,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1016 84),Z4876,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1879,Z5761,Z1879,Z1879⟩,⟨(R u100 (R u84 Z2711 84) 100),Z6986,(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩⟩,⟨⟨(R u78 Z467 78),Z4022,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u71 Z1171 71),Z5305,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2056 u36 36),Z6074,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7491 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R Z621 u14 14),Z4414,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1388,Z5405,Z1388,Z1388⟩,⟨(R u44 Z2252 44),Z6394,(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3524,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z894 84),Z4789,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1741 100),(R Z5615 u96 96),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2613,Z6786,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z329 71),Z3782,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1056,Z5197,Z1056,Z1056⟩,⟨(R Z1922 u69 69),Z5794,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R Z2766 u125 125),Z7158,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z490,Z4223,Z490,Z490⟩,⟨(R u84 Z1221 84),Z5337,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2076,Z6150,Z2076,Z2076⟩,⟨Z2929,(R Z7650 u28 28),Z2929,Z2929⟩⟩,⟨⟨(R u78 Z689 78),(R Z4459 u96 96),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u30 Z1455 30),Z5460,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2342 u111 111) u125 125),Z6466,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,(R u126 Z3301 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3632,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,Z4817,Z935,Z935⟩,⟨Z1779,(R Z5634 u96 96),Z1779,Z1779⟩,⟨Z2656,Z6888,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z361 71),Z3824,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u30 Z1087 30),Z5225,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1962,Z5841,Z1962,Z1962⟩,⟨Z2825,Z7227,Z2825,Z2825⟩⟩,⟨⟨Z540,Z4275,Z540,Z540⟩,⟨(R u121 Z1279 121),Z5367,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2131,(R Z6222 u111 111),Z2131,Z2131⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7767 u28 28) u111 111),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z720 7),Z4582,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5495,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2412,(R Z6550 u28 28),Z2412,Z2412⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3424,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u78 Z797 78),Z4674,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u30 Z1608 30),Z5545,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u57 Z2509 57),Z6650,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z270,Z3689,Z270,Z270⟩,⟨(R u84 Z1004 84),Z4862,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u100 Z1854 100),Z5741,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u84 Z2696 84),Z6925,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u65 Z427 65),Z3868,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1141 7),Z5270,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2007 71),Z6002,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2863,Z7337,Z2863,Z2863⟩⟩,⟨⟨Z578,Z4334,Z578,Z578⟩,⟨Z1372,Z5390,Z1372,Z1372⟩,⟨Z2235,(R Z6338 u111 111),Z2235,Z2235⟩,(R u121 Z3059 121)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3489,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z856 65),(R Z4771 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1703 65),(R Z5599 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6746,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z310 7),Z3739,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1020 84),Z4885,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1899,Z5770,Z1899,Z1899⟩,⟨Z2738,(R Z6999 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u78 Z473 78),Z4034,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1182,Z5318,Z1182,Z1182⟩,⟨(R u100 Z2061 100),Z6098,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2910,Z7572,Z2910,Z2910⟩⟩,⟨⟨(R u78 Z629 78),(R Z4434 u96 96),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1392,Z5410,Z1392,Z1392⟩,⟨(R u44 Z2261 44),(R Z6410 u28 28),(R u44 Z2261 44),(R u44 Z2261 44)⟩,(R u127 Z3242 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3550,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z901 84),Z4793,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1749 100),(R Z5620 u96 96),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2630,Z6795,Z2630,Z2630⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3793,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1067,Z5201,Z1067,Z1067⟩,⟨Z1928,Z5800,Z1928,Z1928⟩,⟨(R Z2771 u125 125),Z7191,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z514,Z4239,Z514,Z514⟩,⟨Z1235,(R Z5343 u96 96),Z1235,Z1235⟩,⟨(R u57 Z2089 57),Z6170,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2947 57),(R Z7692 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4531,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1485,Z5469,Z1485,Z1485⟩,⟨(R (R Z2347 u111 111) u125 125),Z6498,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3318⟩⟩,⟨⟨⟨Z141,Z3641,Z141,Z141⟩,⟨Z943,(R Z4829 u96 96),Z943,Z943⟩,⟨(R Z1790 u36 36),(R Z5639 u96 96),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2660,Z6892,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z365 71),Z3828,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1106,Z5230,Z1106,Z1106⟩,⟨Z1972,Z5850,Z1972,Z1972⟩,⟨Z2838,(R Z7250 u28 28),Z2838,Z2838⟩⟩,⟨⟨Z545,Z4283,Z545,Z545⟩,⟨(R u30 Z1293 30),Z5371,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u44 Z2151 44),Z6242,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z733 71),Z4603,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1556,Z5501,Z1556,Z1556⟩,⟨(R Z2426 u63 63),Z6570,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3430,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,Z4683,Z811,Z811⟩,⟨Z1659,Z5552,Z1659,Z1659⟩,⟨(R u121 Z2538 121),(R Z6678 u111 111),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z289,Z3696,Z289,Z289⟩,⟨(R u84 Z1008 84),Z4866,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u100 Z1863 100),Z5750,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u100 (R u84 Z2702 84) 100),Z6957,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨Z436,Z3955,Z436,Z436⟩,⟨(R u7 Z1148 7),Z5278,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),Z6022,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z2868 127),(R Z7360 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z593,(R Z4370 u96 96),Z593,Z593⟩,⟨Z1377,Z5395,Z1377,Z1377⟩,⟨(R Z2239 u108 108),Z6358,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R Z3118 u108 108)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3501,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z882,Z4778,Z882,Z882⟩,⟨Z1718,(R Z5606 u96 96),Z1718,Z1718⟩,⟨Z2596,Z6753,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z316 7),Z3754,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1032,Z4891,Z1032,Z1032⟩,⟨Z1905,Z5776,Z1905,Z1905⟩,⟨(R (R Z2744 u54 54) u61 61),Z7040,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u78 Z479 78),Z4191,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1203 u20 20),(R Z5327 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u100 Z2068 100),Z6118,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2920,(R Z7590 u28 28),Z2920,Z2920⟩⟩,⟨⟨Z637,(R Z4442 u96 96),Z637,Z637⟩,⟨(R u84 Z1428 84),(R Z5418 u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u44 (R Z2267 u36 36) 44),Z6426,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3574,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z905 84),Z4797,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 Z1753 100),(R Z5625 u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2642,(R (R Z6845 u28 28) u111 111),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z337 7),Z3801,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1074 u69 69),Z5205,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5808,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2807 126),(R Z7199 u111 111),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z522,Z4255,Z522,Z522⟩,⟨(R u57 Z1251 57),(R Z5347 u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2115 121),Z6186,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2952 121),(R Z7749 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4546,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5476,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6514,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3326⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3647,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z948 84),(R Z4834 u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u100 Z1794 100),(R Z5644 u96 96),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2664,Z6896,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z369 71),Z3835,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1118,(R Z5237 u96 96),Z1118,Z1118⟩,⟨Z1976,Z5954,Z1976,Z1976⟩,⟨(R Z2850 u63 63),(R Z7256 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u44 Z550 44),Z4291,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1322,Z5376,Z1322,Z1322⟩,⟨(R Z2185 u108 108),Z6266,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z745 71),Z4614,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1574,(R Z5511 u96 96),Z1574,Z1574⟩,⟨(R u44 Z2461 44),Z6594,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3446,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),Z4699,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1674 1),Z5564,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2547 121),Z6710,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u78 Z293 78),Z3725,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u84 Z1012 84),Z4871,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5756,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u84 Z2707 84),Z6976,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R Z462 u14 14),(R Z3998 u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u71 Z1163 71),Z5296,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2044,Z6050,Z2044,Z2044⟩,⟨Z2884,(R (R Z7450 u28 28) u111 111),Z2884,Z2884⟩⟩,⟨⟨(R Z597 u108 108),Z4391,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1384,Z5400,Z1384,Z1384⟩,⟨(R u44 Z2245 44),Z6374,(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R Z3123 u108 108)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3517,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z888 u20 20),Z4784,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1736 u36 36),(R Z5611 u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2608,Z6763,Z2608,Z2608⟩⟩,⟨⟨(R u71 Z321 71),Z3775,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1049,Z4899,Z1049,Z1049⟩,⟨Z1914,Z5784,Z1914,Z1914⟩,⟨Z2757,Z7080,Z2757,Z2757⟩⟩,⟨⟨(R u78 Z483 78),Z4211,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u84 Z1209 84),Z5332,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2072,Z6134,Z2072,Z2072⟩,⟨Z2925,(R Z7595 u28 28),Z2925,Z2925⟩⟩,⟨⟨(R u78 Z679 78),(R Z4450 u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1436,(R Z5435 u96 96),Z1436,Z1436⟩,⟨(R (R Z2316 u46 46) u61 61),Z6446,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3610,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z909,Z4806,Z909,Z909⟩,⟨Z1757,(R Z5629 u96 96),Z1757,Z1757⟩,⟨Z2649,Z6884,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z341 7),Z3808,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u30 Z1078 30),Z5213,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1953,Z5818,Z1953,Z1953⟩,⟨(R u126 Z2815 126),Z7204,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z529,Z4270,Z529,Z529⟩,⟨(R u121 Z1271 121),Z5363,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2123 121),Z6202,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2957 121),(R Z7757 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4570,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5483,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u126 Z2391 126),(R Z6534 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3339⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3663,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z969,Z4850,Z969,Z969⟩,⟨Z1805,Z5708,Z1805,Z1805⟩,⟨Z2668,Z6901,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z389 1),Z3841,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1126 u94 94),(R Z5241 u96 96),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1986 7),Z5970,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2854,Z7301,Z2854,Z2854⟩⟩,⟨⟨Z557,Z4299,Z557,Z557⟩,⟨(R Z1339 u94 94),Z5380,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2189,Z6298,Z2189,Z2189⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R Z779 u14 14),Z4642,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1590,(R Z5515 u96 96),Z1590,Z1590⟩,⟨Z2500,Z6610,Z2500,Z2500⟩,Z3386⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42108 ok42108)
