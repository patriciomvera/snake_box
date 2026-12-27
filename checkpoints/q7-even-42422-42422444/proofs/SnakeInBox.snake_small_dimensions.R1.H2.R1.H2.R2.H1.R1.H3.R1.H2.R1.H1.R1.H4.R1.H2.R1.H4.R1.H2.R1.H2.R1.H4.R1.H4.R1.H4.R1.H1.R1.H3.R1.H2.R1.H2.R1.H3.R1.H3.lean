import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s23801 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109955994976284) (lf 57349) (lf 57349)) (node (lf 1035923583015338118) (lf 1144024264971518024) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465223) (lf 7231979442191768993812) (lf 5436465223) (lf 5436465223)) (lf 2023543)) (node (node (lf 221195) (lf 109955995140136) (lf 221195) (lf 221195)) (node (lf 11879694480) (lf 7231790284410349322248) (lf 11879694480) (lf 11879694480)) (node (lf 117112082825364) (lf 7305631313796454940698) (lf 117112082825364) (lf 117112082825364)) (lf 3293455)) (node (node (lf 14161207443) (lf 119854284357676) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 8191210127429340741640) (lf 1564735) (lf 1564735)) (node (lf 123710025195735) (lf 6789194543922755797030) (lf 123710025195735) (lf 123710025195735)) (lf 3178833)) (node (node (lf 6375612447) (lf 1035937872303685696) (lf 6375612447) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 7010510422517748121612) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 127008828350631) (lf 891817185730150462) (lf 127008828350631) (lf 127008828350631)) (lf 112159514787880))) (node (node (node (lf 1204359) (lf 116553870213148) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 9150611997831264501844) (lf 1400875) (lf 1400875)) (node (lf 14966972615) (lf 6272586621870053474326) (lf 14966972615) (lf 14966972615)) (lf 16577781943)) (node (node (lf 112159649513604) (lf 1008918473160097832) (lf 112159649513604) (lf 112159649513604)) (node (lf 1515669) (lf 8191029983444245594120) (lf 1515669) (lf 1515669)) (node (lf 135804116066455) (lf 6494019613846566944800) (lf 135804116066455) (lf 135804116066455)) (lf 3309861)) (node (node (lf 819742003734659206) (lf 900819985864589366) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1144019320927797406) (lf 5534689831825006821388) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 53332690018337) (lf 7674701309857208188966) (lf 53332690018337) (lf 53332690018337)) (lf 3490139)) (node (node (lf 14966841503) (lf 1117010363385823296) (lf 14966841503) (lf 14966841503)) (node (lf 40136939708425) (lf 855760900920426508) (lf 40136939708425) (lf 40136939708425)) (lf 61030076604459) (lf 100064618741814))) (node (node (node (lf 4630618117) (lf 1035951066443415580) (lf 4630618117) (lf 4630618117)) (node (lf 3288719399) (lf 1144031961552912470) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556881) (lf 7010510428015306260502) (lf 123709085556881) (lf 123709085556881)) (lf 1040505)) (node (node (lf 1695903) (lf 128650377510952) (lf 1695903) (lf 1695903)) (node (lf 105015777091751) (lf 7305649318299359805448) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426865737) (lf 882793493800976416) (lf 66526426865737) (lf 66526426865737)) (lf 3244337)) (node (node (lf 3825475605) (lf 1008906379606097974) (lf 3825475605) (lf 3825475605)) (node (lf 14161600707) (lf 6051207673089068548108) (lf 14161600707) (lf 14161600707)) (node (lf 15772459235) (lf 7231952435987167510576) (lf 15772459235) (lf 15772459235)) (lf 3539307)) (node (node (lf 2885984291) (lf 128650377510976) (lf 2885984291) (lf 2885984291)) (node (lf 13490495625) (lf 6125012668180596998164) (lf 13490495625) (lf 13490495625)) (lf 69826572574767) (lf 963880280480464968))) (node (node (node (lf 319495) (lf 128649974349864) (lf 319495) (lf 319495)) (node (lf 12819226791) (lf 5460866824533992112136) (lf 12819226791) (lf 12819226791)) (node (lf 14698602707) (lf 7674701301061115166742) (lf 14698602707) (lf 14698602707)) (lf 3514795)) (node (node (lf 14026940557) (lf 116553870213164) (lf 14026940557) (lf 14026940557)) (node (lf 1515577) (lf 7231916385199915925512) (lf 1515577) (lf 1515577)) (node (lf 122060489244874) (lf 7010555471708161441828) (lf 122060489244874) (lf 122060489244874)) (lf 3440961)) (node (node (lf 85232590957989897410068490) (lf 1144024264971190330) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907840344261) (lf 7674539165976971395084) (lf 125907840344261) (lf 125907840344261)) (node (lf 125909249589412) (lf 1071953475720118320) (lf 125909249589412) (lf 125909249589412)) (lf 3187075)) (node (node (lf 10773096719422698307588) (lf 9371909869724328706120) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8634058124478159274122) (lf 6272631656766815633428) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1144045712428351662) (lf 123154362925152)))) (node (node (node (node (lf 548871) (lf 125351036813340) (lf 548871) (lf 548871)) (node (lf 26940786663461) (lf 8486511192379956658252) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989323) (lf 8191210134026410508308) (lf 6375989323) (lf 6375989323)) (lf 8523800679)) (node (node (lf 1269899) (lf 125351036977192) (lf 1269899) (lf 1269899)) (node (lf 3959873587) (lf 666607517547266056) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 6493992588950267789338) (lf 52232775720983) (lf 52232775720983)) (lf 3490073)) (node (node (lf 1220629) (lf 125351842578476) (lf 1220629) (lf 1220629)) (node (lf 69823350956087) (lf 882780299661443080) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862815) (lf 792724799788285990) (lf 140202833862815) (lf 140202833862815)) (lf 3293521)) (node (node (lf 4228112407) (lf 1144024264971190336) (lf 4228112407) (lf 4228112407)) (node (lf 118211393167559) (lf 765688908372852748) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870067985174806694) (lf 8191291221909447508030) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 123154362794024))) (node (node (node (lf 1335435) (lf 136347495432220) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 9150639019429028773972) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750395977) (lf 6789122477532624715798) (lf 53331750395977) (lf 53331750395977)) (lf 16712130745)) (node (node (lf 1187979) (lf 1026937269984591912) (lf 1187979) (lf 1187979)) (node (lf 1499191) (lf 6493974564656153624584) (lf 1499191) (lf 1499191)) (node (lf 1108003719927611542) (lf 7453277327278972731424) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3260711)) (node (node (lf 7896026205551422750854) (lf 1026920777310011446) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592289) (lf 6124985642184786214924) (lf 4362592289) (lf 4362592289)) (node (lf 12986944728738332016672) (lf 7674737338654227218470) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3408225)) (node (node (lf 4362346525) (lf 1144034160575987776) (lf 4362346525) (lf 4362346525)) (node (lf 48933703852101) (lf 1071933684510818316) (lf 48933703852101) (lf 48933703852101)) (lf 131407411962027) (lf 109960491499584))) (node (node (node (lf 10000343173) (lf 1117018059967332380) (lf 10000343173) (lf 10000343173)) (node (lf 4228243499) (lf 1144034160576168026) (lf 4228243499) (lf 4228243499)) (node (lf 941365585509941392) (lf 6494019608349008805910) (lf 941365585509941392) (lf 941365585509941392)) (lf 991345)) (node (node (lf 1140957193) (lf 1144050653250650152) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669463) (lf 6494001586253917896712) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288969) (lf 936836689329520672) (lf 6510288969) (lf 6510288969)) (lf 3424567)) (node (node (lf 5973155861) (lf 1116992771199991862) (lf 5973155861) (lf 5973155861)) (node (lf 1613893) (lf 7231799293808627335180) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 7231979457584931782704) (lf 15504007363) (lf 15504007363)) (lf 3285391)) (node (node (lf 11208532131) (lf 139646433361984) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 7305604288900155785236) (lf 58829979623499) (lf 58829979623499)) (lf 110621361578709332299202606) (lf 109960491827272))) (node (node (node (lf 1368199) (lf 100059450884136) (lf 1368199) (lf 1368199)) (node (lf 26941189365801) (lf 6051162634893771505672) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569875) (lf 7674728322658879438870) (lf 14698569875) (lf 14698569875)) (lf 3227913)) (node (node (lf 11879587985) (lf 125351036977196) (lf 11879587985) (lf 11879587985)) (node (lf 3825655849) (lf 792708307113869320) (lf 3825655849) (lf 3825655849)) (node (lf 999919527894007962) (lf 7674638258362913259556) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162439)) (node (node (lf 981871590588432522) (lf 1117018059967332410) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377247941) (lf 6493974566855176880140) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400238163494748198) (lf 855785090176237624) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 9060024331)) (node (node (lf 15369281699) (lf 9371927884122838220872) (lf 15369281699) (lf 15369281699)) (node (lf 42336231399437) (lf 6494001592850987663380) (lf 42336231399437) (lf 42336231399437)) (lf 974947) (lf 136348502524016)))) (node (node (node (node (lf 286739) (lf 100059853537308) (lf 286739) (lf 286739)) (node (lf 26940786663433) (lf 8265105231896812109908) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449862223) (lf 7674737328758622568468) (lf 7449862223) (lf 7449862223)) (lf 17114800375)) (node (node (lf 42334217805837) (lf 139646432968744) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388643) (lf 6124994647185017716744) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 7010555466210603302938) (lf 52232641372183) (lf 52232641372183)) (lf 3326235)) (node (node (lf 14295408773) (lf 139646433361964) (lf 14295408773) (lf 14295408773)) (node (lf 96114251522628260181950494) (lf 891787498916200456) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9371954918371161194702) (lf 7305739406784581795878) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3424597)) (node (node (lf 10805829783) (lf 963886874261880896) (lf 10805829783) (lf 10805829783)) (node (lf 7896134315035445444742) (lf 7453277316283856453644) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16711983305) (lf 891820484265033796) (lf 16711983305) (lf 16711983305)) (lf 136348502523944))) (node (node (node (lf 1597603) (lf 1008916274136809500) (lf 1597603) (lf 1597603)) (node (lf 128654538793098) (lf 1008923971792142422) (lf 128654538793098) (lf 128654538793098)) (node (lf 101553901283135817486237712) (lf 6125057705276382412822) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 140204310388959)) (node (node (lf 1695889) (lf 1053962166686400552) (lf 1695889) (lf 1695889)) (node (lf 34638307581975) (lf 7674566185375712411656) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 7010591498306157215776) (lf 66526426882133) (lf 66526426882133)) (lf 3522857)) (node (node (lf 5972877333) (lf 1116992771199598646) (lf 5972877333) (lf 5972877333)) (node (lf 4765294659) (lf 7010429357724455305228) (lf 4765294659) (lf 4765294659)) (node (lf 123709957996704) (lf 1071947978161979430) (lf 123709957996704) (lf 123709957996704)) (lf 3457381)) (node (node (lf 87046201075363972919820304) (lf 1117015860944044096) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12101460473106039078920) (lf 6493929535256949604372) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 130857655943338) (lf 126452897726528))) (node (node (node (lf 11074117765) (lf 100059182366760) (lf 11074117765) (lf 11074117765)) (node (lf 7449600047) (lf 1117015860944175200) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 792716003695263766) (lf 1728595) (lf 1728595)) (lf 925761)) (node (node (lf 3288473609) (lf 100063074762796) (lf 3288473609) (lf 3288473609)) (node (lf 135802505322647) (lf 7305658325498614562824) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794139) (lf 6789149506826970382372) (lf 1794139) (lf 1794139)) (lf 3440955)) (node (node (lf 5973155849) (lf 117653516058682) (lf 5973155849) (lf 5973155849)) (node (lf 55531042086981) (lf 6051225687487578062860) (lf 55531042086981) (lf 55531042086981)) (node (lf 8634112179769926238370) (lf 855780692129726512) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359091)) (node (node (lf 11476983971) (lf 8265096218100487585864) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385855918090) (lf 6125039689778361270292) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 140203773485263) (lf 1117009264881107028))) (node (node (node (lf 79791760605864921497911300) (lf 100063074762792) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62125695672361) (lf 5534689829625983565832) (lf 62125695672361) (lf 62125695672361)) (node (lf 1531272257522516036) (lf 936831191771381782) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3195149)) (node (node (lf 1812111379) (lf 109958679560236) (lf 1812111379) (lf 1812111379)) (node (lf 66524816023593) (lf 7305739390291907379208) (lf 66524816023593) (lf 66524816023593)) (node (lf 69825498701911) (lf 7305766427282834440228) (lf 69825498701911) (lf 69825498701911)) (lf 3293511)) (node (node (lf 18143888187405) (lf 1117021358502264890) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412634141899923931268) (lf 7305631306099873546252) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 8191246182614638837816) (lf 16577847527) (lf 16577847527)) (lf 9328656412)) (node (node (lf 56628540153895) (lf 9371954905720602493000) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912724033677) (lf 747678907909849108) (lf 114912724033677) (lf 114912724033677)) (lf 1666396739890462770) (lf 1144050653854679160)))) (node (node (node (node (lf 1138821) (lf 7516667932) (lf 1138821) (lf 1138821)) (node (lf 31338833158153) (lf 9150566961834990714964) (lf 31338833158153) (lf 31338833158153)) (node (lf 16040730831) (lf 8191291198819703324692) (lf 16040730831) (lf 16040730831)) (lf 17114783975)) (node (node (lf 81000834017453136398098442) (lf 1026930672914726952) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12416606357) (lf 7231799291609604079624) (lf 12416606357) (lf 12416606357)) (node (lf 118211661586583) (lf 738678305724858400) (lf 118211661586583) (lf 118211661586583)) (lf 3178785)) (node (node (lf 84023517546408279781031942) (lf 1008906378532044854) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 139650796011694) (lf 8191291192222633558024) (lf 139650796011694) (lf 139650796011694)) (node (lf 9371954918370892693662) (lf 8191183122324250886182) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3359063)) (node (node (lf 12819095707) (lf 116555749425216) (lf 12819095707) (lf 12819095707)) (node (lf 8486466157489704943750) (lf 7231979437793722482700) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136354878750920) (lf 936857580050448454) (lf 136354878750920) (lf 136354878750920)) (lf 136347495268359))) (node (node (node (lf 2483101701) (lf 116555749425180) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 8634112172065223917654) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573325) (lf 7674584207470803320854) (lf 123709085573325) (lf 123709085573325)) (lf 140204243271870)) (node (node (lf 1302663) (lf 123152819290152) (lf 1302663) (lf 1302663)) (node (lf 93696104730989123407855638) (lf 6493992579054663139336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401673) (lf 7674701306558673305632) (lf 5973401673) (lf 5973401673)) (lf 3260715)) (node (node (lf 3825393673) (lf 8265060179407863906358) (lf 3825393673) (lf 3825393673)) (node (lf 13624713411) (lf 7674512144379207122956) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 7305703380186586021930) (lf 6913040483) (lf 6913040483)) (lf 3408231)) (node (node (lf 123156108132496) (lf 1144039658134208576) (lf 123156108132496) (lf 123156108132496)) (node (lf 14027399367) (lf 7674521155976508391444) (lf 14027399367) (lf 14027399367)) (lf 62129856929895) (lf 136348502523968))) (node (node (node (lf 13221798021) (lf 116553870049320) (lf 13221798021) (lf 13221798021)) (node (lf 16040468655) (lf 1144040757645934694) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 828744800714293270) (lf 14430150867) (lf 14430150867)) (lf 3227907)) (node (node (lf 5436219409) (lf 7516667948) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925142) (lf 8191102041038283653128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224275482) (lf 7010528450110397169700) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3277119)) (node (node (lf 50031738724379) (lf 128649974513722) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111478853827) (lf 6789095450437302304780) (lf 117111478853827) (lf 117111478853827)) (node (lf 195719848296484) (lf 882802289893998640) (lf 195719848296484) (lf 195719848296484)) (lf 3252619)) (node (node (lf 15235113123) (lf 8043744296414825070664) (lf 15235113123) (lf 15235113123)) (node (lf 129207314784459) (lf 7231844334202947633172) (lf 129207314784459) (lf 129207314784459)) (lf 1144045712696983758) (lf 1117010364392734806))) (node (node (node (lf 109960357789828) (lf 117653516009512) (lf 109960357789828) (lf 109960357789828)) (node (lf 91882494582086001678942224) (lf 6124985639985762959368) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 117112149942421) (lf 6493974574551758274586) (lf 117112149942421) (lf 117112149942421)) (lf 3162383)) (node (node (lf 12013707411) (lf 116555749425196) (lf 12013707411) (lf 12013707411)) (node (lf 34638576050203) (lf 7231979435594699227144) (lf 34638576050203) (lf 34638576050203)) (node (lf 105784551419033653416149022) (lf 891802892078989348) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195211)) (node (node (lf 1302559) (lf 963880277192015936) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 7010501415318493364236) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 7674728344649111994430) (lf 16577781927) (lf 16577781927)) (lf 100064618266664)) (node (node (lf 88859811120685952352403462) (lf 9371981927318366765128) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713499443340) (lf 7674638249566820237332) (lf 112713499443340) (lf 112713499443340)) (lf 1859795) (lf 125351036780572))))) (node (node (node (node (node (lf 90117) (lf 112155286667292) (lf 90117) (lf 90117)) (node (lf 1035927981061849222) (lf 9372062992111659581512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6376005711) (lf 7305766418486741418004) (lf 6376005711) (lf 6376005711)) (lf 8121147495)) (node (node (lf 352267) (lf 117653516058664) (lf 352267) (lf 352267)) (node (lf 11879694480) (lf 7305577260705321746440) (lf 11879694480) (lf 11879694480)) (node (lf 14295793812) (lf 7674566195271317061658) (lf 14295793812) (lf 14295793812)) (lf 3326223)) (node (node (lf 12013756563) (lf 1117012562409111596) (lf 12013756563) (lf 12013756563)) (node (lf 35738356244535) (lf 8781505937789120135176) (lf 35738356244535) (lf 35738356244535)) (node (lf 140202833862875) (lf 7231916401692590342182) (lf 140202833862875) (lf 140202833862875)) (lf 3211601)) (node (node (lf 2080595991) (lf 1053952271081603136) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821732469624815622) (lf 7010528436916257636364) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805726941383) (lf 8191246185913173721150) (lf 135805726941383) (lf 135805726941383)) (lf 116557292929064))) (node (node (node (lf 1335431) (lf 123151745286172) (lf 1335431) (lf 1335431)) (node (lf 58827831877675) (lf 8634112170965712289876) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714439) (lf 6051252714582900473878) (lf 16040714439) (lf 16040714439)) (lf 16577650871)) (node (node (lf 253969) (lf 1026932871938015272) (lf 253969) (lf 253969)) (node (lf 12416491669) (lf 5903651732698609958920) (lf 12416491669) (lf 12416491669)) (node (lf 1108007568553951430) (lf 765699903489130528) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3162407)) (node (node (lf 963857191810515078) (lf 954863182198341686) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 35738356228145) (lf 5682263784414951669772) (lf 35738356228145) (lf 35738356228145)) (node (lf 6510338129) (lf 855775194571587622) (lf 6510338129) (lf 6510338129)) (lf 3277151)) (node (node (lf 1318945) (lf 1144031961552699456) (lf 1318945) (lf 1318945)) (node (lf 48933703852103) (lf 7674737324360576057356) (lf 48933703852103) (lf 48933703852103)) (lf 58830516477995) (lf 128652189450298))) (node (node (node (lf 4630683653) (lf 123152819290140) (lf 4630683653) (lf 4630683653)) (node (lf 4228259887) (lf 9150612001129799385178) (lf 4228259887) (lf 4228259887)) (node (lf 123709085524113) (lf 7674593214670058078230) (lf 123709085524113) (lf 123709085524113)) (lf 1040497)) (node (node (lf 1695919) (lf 1117021358502264872) (lf 1695919) (lf 1695919)) (node (lf 105015777091735) (lf 7453223270889304653832) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973385289) (lf 7674737335355692335136) (lf 5973385289) (lf 5973385289)) (lf 3309873)) (node (node (lf 5972959253) (lf 9371954895824997842998) (lf 5972959253) (lf 5972959253)) (node (lf 15235342531) (lf 6272568601973985820684) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 7305739412282139934768) (lf 15369789635) (lf 15369789635)) (lf 3162479)) (node (node (lf 3422855203) (lf 1117021358502264896) (lf 3422855203) (lf 3422855203)) (node (lf 14027399305) (lf 6789095454835348815892) (lf 14027399305) (lf 14027399305)) (lf 69826438324327) (lf 963880280748900424))) (node (node (node (lf 581639) (lf 7516553256) (lf 581639) (lf 581639)) (node (lf 16040452263) (lf 5534653800828964536328) (lf 16040452263) (lf 16040452263)) (node (lf 14430134467) (lf 855766398478565398) (lf 14430134467) (lf 14430134467)) (lf 3547567)) (node (node (lf 10805715081) (lf 117653516058668) (lf 10805715081) (lf 10805715081)) (node (lf 35737953558569) (lf 7305703361494888349704) (lf 35737953558569) (lf 35737953558569)) (node (lf 122060489244826) (lf 7231916400593078714404) (lf 122060489244826) (lf 122060489244826)) (lf 3547567)) (node (node (lf 86871821664394) (lf 1144030862041055290) (lf 86871821664394) (lf 86871821664394)) (node (lf 112713432342661) (lf 693631314334793740) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 7231979461982978293816) (lf 1892455) (lf 1892455)) (lf 3219847)) (node (node (lf 88255274378863047984037892) (lf 8265123239698251857992) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1679437) (lf 6493992585651732906004) (lf 1679437) (lf 1679437)) (lf 9372022478413690945710) (lf 1117015861950873696)))) (node (node (node (node (lf 155659) (lf 7516553244) (lf 155659) (lf 155659)) (node (lf 31338833174565) (lf 1008918474234003532) (lf 31338833174565) (lf 31338833174565)) (node (lf 7449731147) (lf 8781505944386189901844) (lf 7449731147) (lf 7449731147)) (lf 7986798679)) (node (node (lf 1400971) (lf 126450682822696) (lf 1400971) (lf 1400971)) (node (lf 1499315) (lf 8191020976244990836744) (lf 1499315) (lf 1499315)) (node (lf 48934106488855) (lf 6494001596149522546714) (lf 48934106488855) (lf 48934106488855)) (lf 3162395)) (node (node (lf 5704425491) (lf 126451354222636) (lf 5704425491) (lf 5704425491)) (node (lf 69823216705591) (lf 8191237149027105013768) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699612375) (lf 8191147093527231856678) (lf 140202699612375) (lf 140202699612375)) (lf 3342673)) (node (node (lf 6375596055) (lf 1026932871938015296) (lf 6375596055) (lf 6375596055)) (node (lf 127008023060679) (lf 7010555458514021908492) (lf 127008023060679) (lf 127008023060679)) (node (lf 16711999717) (lf 999903577189843006) (lf 16711999717) (lf 16711999717)) (lf 128652189450280))) (node (node (node (lf 1597579) (lf 139646432968732) (lf 1597579) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 1117009263874408532) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62127843418185) (lf 7010483406417541988374) (lf 62127843418185) (lf 62127843418185)) (lf 16712122552)) (node (node (lf 1187975) (lf 1008923970718318632) (lf 1187975) (lf 1187975)) (node (lf 34638441930791) (lf 6789122469836043321352) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108007568553853078) (lf 7674638256163890004000) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3309863)) (node (node (lf 2214780949) (lf 1035927976698970166) (lf 2214780949) (lf 2214780949)) (node (lf 35737953509409) (lf 6272559594774731063308) (lf 35737953509409) (lf 35737953509409)) (node (lf 123710025113761) (lf 891803991590617126) (lf 123710025113761) (lf 123710025113761)) (lf 3514795)) (node (node (lf 6509830173) (lf 1026943867054456896) (lf 6509830173) (lf 6509830173)) (node (lf 44535120437257) (lf 5903633724897170210836) (lf 44535120437257) (lf 44535120437257)) (lf 131407411765419) (lf 117656804573248))) (node (node (node (lf 11074084997) (lf 126451354222620) (lf 11074084997) (lf 11074084997)) (node (lf 7449468971) (lf 8486529217773582450784) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322190992) (lf 7231916392896497319958) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 991329)) (node (node (lf 2214731789) (lf 100059450884140) (lf 2214731789) (lf 2214731789)) (node (lf 105015642841239) (lf 6789149491433807593480) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120967257) (lf 999887084515426336) (lf 8120967257) (lf 8120967257)) (lf 3522871)) (node (node (lf 3825475593) (lf 1144014369366868022) (lf 3825475593) (lf 3825475593)) (node (lf 46734412161093) (lf 7453160222693544607756) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 7305766433879904206896) (lf 15504007331) (lf 15504007331)) (lf 3309935)) (node (node (lf 11476967587) (lf 1144050653250650176) (lf 11476967587) (lf 11476967587)) (node (lf 58829979639883) (lf 7674539170375017906196) (lf 58829979639883) (lf 58829979639883)) (lf 110621361574202983892762670) (lf 1117004867103031372))) (node (node (node (lf 1630343) (lf 100059853537320) (lf 1630343) (lf 1630343)) (node (lf 35737416622125) (lf 6272523563778688778248) (lf 35737416622125) (lf 35737416622125)) (node (lf 8043744303020015894674) (lf 7674737329858134196246) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3293449)) (node (node (lf 14027071633) (lf 7516717100) (lf 14027071633) (lf 14027071633)) (node (lf 66524279136297) (lf 8191147077034557440008) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826911) (lf 792723700276658212) (lf 1826911) (lf 1826911)) (lf 3211591)) (node (node (lf 18143888236565) (lf 1144039658134208570) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377182341) (lf 6789122472035066576908) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911075) (lf 7305793459875714990136) (lf 16040911075) (lf 16040911075)) (lf 9328459804)) (node (node (lf 15369281669) (lf 8634085142770878251080) (lf 15369281669) (lf 15369281669)) (node (lf 44535388872717) (lf 6789149498030877360148) (lf 44535388872717) (lf 44535388872717)) (lf 974899) (lf 136348770959472)))) (node (node (node (node (lf 548899) (lf 1008906378532012060) (lf 548899) (lf 548899)) (node (lf 31338833174537) (lf 963886876006727764) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027448523) (lf 891794095985967124) (lf 14027448523) (lf 14027448523)) (lf 16712130791)) (node (node (lf 80999653353768227677749252) (lf 918844280247222312) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282388627) (lf 6493929528659879837704) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 7231916395095520575514) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3375389)) (node (node (lf 116558232961156) (lf 900819985864540214) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200551833775) (lf 8191246156226359771144) (lf 140200551833775) (lf 140200551833775)) (node (lf 8265145767599913156766) (lf 7453313359374526644262) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3473749)) (node (node (lf 12819112095) (lf 1008922871206674496) (lf 12819112095) (lf 12819112095)) (node (lf 8486430125394151096454) (lf 792710506137124876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136354878750920) (lf 936856480538820676) (lf 136354878750920) (lf 136354878750920)) (lf 109960223064108))) (node (node (node (lf 7158066364012550996100) (lf 109958679560220) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128654337392778) (lf 9150593984532266614870) (lf 128654337392778) (lf 128654337392778)) (node (lf 101553901350691461298487312) (lf 6272631657866327261206) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 140204310388927)) (node (node (lf 1302667) (lf 119854284357672) (lf 1302667) (lf 1302667)) (node (lf 65425170161703) (lf 720650713075810312) (lf 65425170161703) (lf 65425170161703)) (node (lf 5973401685) (lf 7305739403486046912544) (lf 5973401685) (lf 5973401685)) (lf 3162411)) (node (node (lf 2214780937) (lf 1144014369366474806) (lf 2214780937) (lf 2214780937)) (node (lf 5033730115) (lf 7231790286609372577804) (lf 5033730115) (lf 5033730115)) (node (lf 123709957996704) (lf 6789194546121779052586) (lf 123709957996704) (lf 123709957996704)) (lf 3506533)) (node (node (lf 10805821584) (lf 1144037459110920256) (lf 10805821584) (lf 10805821584)) (node (lf 114912455614661) (lf 6789077440436839301140) (lf 114912455614661) (lf 114912455614661)) (lf 129207784521898) (lf 9060614208))) (node (node (node (lf 13221601413) (lf 3892674600) (lf 13221601413) (lf 13221601413)) (node (lf 11879702699) (lf 1144037459111051360) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 8191147084731138834454) (lf 5839167571) (lf 5839167571)) (lf 794689)) (node (node (lf 5435957257) (lf 1116992771199516716) (lf 5435957257) (lf 5435957257)) (node (lf 135801968320663) (lf 7453232278088559411208) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909840411) (lf 7305658340891777351716) (lf 52232909840411) (lf 52232909840411)) (lf 3473723)) (node (node (lf 10330573028832359645192) (lf 123151745286202) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 55531042021381) (lf 6125012663782550487052) (lf 55531042021381) (lf 55531042021381)) (node (lf 1876069) (lf 8191210149419573297200) (lf 1876069) (lf 1876069)) (lf 3391859)) (node (node (lf 12013854883) (lf 954873079682203720) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 6493974571253223391252) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 140203773485231) (lf 1008923973335646294))) (node (node (node (lf 79174032212100) (lf 1116992771199516712) (lf 79174032212100) (lf 79174032212100)) (node (lf 62126769446957) (lf 5682263782215928414216) (lf 62126769446957) (lf 62126769446957)) (node (lf 1531272257522515988) (lf 999881586957287446) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3244301)) (node (node (lf 1812127763) (lf 1008918473160097836) (lf 1812127763) (lf 1812127763)) (node (lf 16711622839) (lf 7674674271766769500168) (lf 16711622839) (lf 16711622839)) (node (lf 53332690001951) (lf 7674701308757696561188) (lf 53332690001951) (lf 53332690001951)) (lf 3342663)) (node (node (lf 1279039888305635348) (lf 136347495825466) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8412670170696942895236) (lf 7674566187574735667212) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 936849883469054008) (lf 16040911047) (lf 16040911047)) (lf 136348770959388)) (node (node (lf 88858040197222780681601030) (lf 1026930673720262728) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114362968260804) (lf 6494019607249497178132) (lf 114362968260804) (lf 114362968260804)) (lf 2023651) (lf 2953117724)))) (node (node (node (node (lf 1204357) (lf 139646432919580) (lf 1204357) (lf 1204357)) (node (lf 31339370061833) (lf 1008922872280514644) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893198023) (lf 8781587009179482718228) (lf 13893198023) (lf 13893198023)) (lf 17114783959)) (node (node (lf 79174300680324) (lf 1053952271081603112) (lf 79174300680324) (lf 79174300680324)) (node (lf 1466533) (lf 7305586267904576503816) (lf 1466533) (lf 1466533)) (node (lf 135804653068487) (lf 6494001599448057430048) (lf 135804653068487) (lf 135804653068487)) (lf 3277089)) (node (node (lf 118208171532435) (lf 1026920777309962294) (lf 118208171532435) (lf 118208171532435)) (node (lf 139650796011678) (lf 8781587002582412951560) (lf 139650796011678) (lf 139650796011678)) (node (lf 9371950412022486253726) (lf 8781478932684030279718) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3178841)) (node (node (lf 14966579355) (lf 1117009263874179136) (lf 14966579355) (lf 14966579355)) (node (lf 1646665) (lf 7305766414088694906892) (lf 1646665) (lf 1646665)) (node (lf 16644882632) (lf 8781587036667273412678) (lf 16644882632) (lf 16644882632)) (lf 136348770959404))) (node (node (node (lf 4630585349) (lf 1008923970718318620) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 1035945569556414550) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573321) (lf 738672808166719510) (lf 123709085573321) (lf 123709085573321)) (lf 140204243140798)) (node (node (lf 1433735) (lf 1117015860944044072) (lf 1433735) (lf 1433735)) (node (lf 93696104730989123407757334) (lf 6789140484234552836104) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901719) (lf 855771896036704288) (lf 8120901719) (lf 8120901719)) (lf 3309867)) (node (node (lf 5972877321) (lf 9371900852629469298742) (lf 5972877321) (lf 5972877321)) (node (lf 14161584323) (lf 666609716570521612) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 792726998811541546) (lf 7181475939) (lf 7181475939)) (lf 3539303)) (node (node (lf 15033704592) (lf 126451354222656) (lf 15033704592) (lf 15033704592)) (node (lf 13490512009) (lf 675621313871790100) (lf 13490512009) (lf 13490512009)) (lf 69826572574827) (lf 136348770959424))) (node (node (node (lf 1105927) (lf 117653515894824) (lf 1105927) (lf 1105927)) (node (lf 11745452199) (lf 1117021358502314090) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 8191183113528157863958) (lf 14698586323) (lf 14698586323)) (lf 3252619)) (node (node (lf 9731940489) (lf 136347495383084) (lf 9731940489) (lf 9731940489)) (node (lf 9076626847213796245654) (lf 6494019600652427411464) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558295504352788506) (lf 7305676355290286866468) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309887)) (node (node (lf 50031738740763) (lf 7516717114) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907571876035) (lf 7010456379322219577356) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789637) (lf 891809489148756016) (lf 15369789637) (lf 15369789637)) (lf 3408249)) (node (node (lf 8338730055520019054755) (lf 8265105225299742343240) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129206509461699) (lf 7305631310497920057364) (lf 129206509461699) (lf 129206509461699)) (lf 1144045712696983726) (lf 1144031962157006934))) (node (node (node (lf 109960827576454) (lf 128649974464552) (lf 109960827576454) (lf 109960827576454)) (node (lf 91882494649641645491159056) (lf 6493920521460625080328) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14295908548) (lf 6789122479731647971354) (lf 14295908548) (lf 14295908548)) (lf 3211535)) (node (node (lf 14161191059) (lf 1117009263874179116) (lf 14161191059) (lf 14161191059)) (node (lf 1414164371814629418) (lf 7305766411889671651336) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105785658228184424664121374) (lf 936838888352776228) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3244363)) (node (node (lf 2214846491) (lf 981894675969933376) (lf 2214846491) (lf 2214846491)) (node (lf 56630151028807) (lf 7305649320498383061004) (lf 56630151028807) (lf 56630151028807)) (node (lf 15503777959) (lf 882809986475393086) (lf 15503777959) (lf 15503777959)) (lf 9328607272)) (node (node (lf 127005338427555) (lf 1053952271484534856) (lf 127005338427555) (lf 127005338427555)) (node (lf 114362968211596) (lf 792714904183635988) (lf 114362968211596) (lf 114362968211596)) (lf 1859763) (lf 7516520476))))) (node (node (node (node (node (lf 286725) (lf 116553870049308) (lf 286725) (lf 286725)) (node (lf 1035927981531652230) (lf 954875278705459276) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449747535) (lf 7674701299961603538964) (lf 7449747535) (lf 7449747535)) (lf 8121147479)) (node (node (lf 614411) (lf 119852807749672) (lf 614411) (lf 614411)) (node (lf 11879694480) (lf 7453151213295266594824) (lf 11879694480) (lf 11879694480)) (node (lf 1761367) (lf 720660608680460314) (lf 1761367) (lf 1761367)) (lf 3227927)) (node (node (lf 14161240211) (lf 1035951066443415596) (lf 14161240211) (lf 14161240211)) (node (lf 35738356244511) (lf 7305793433487435923464) (lf 35738356244511) (lf 35738356244511)) (node (lf 140202833862871) (lf 7305703377987562766374) (lf 140202833862871) (lf 140202833862871)) (lf 3244369)) (node (node (lf 4228112411) (lf 109958679560256) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768226848774) (lf 7305676342096147333132) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726941351) (lf 7674755366246876266558) (lf 135805726941351) (lf 135805726941351)) (lf 117656804573224))) (node (node (node (lf 1597575) (lf 125351036977180) (lf 1597575) (lf 1597575)) (node (lf 58827831894059) (lf 1035944470044786772) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040845519) (lf 6125039690877872898070) (lf 16040845519) (lf 16040845519)) (lf 2039929)) (node (node (lf 647185) (lf 112157702848552) (lf 647185) (lf 647185)) (node (lf 1351829) (lf 6051252706886319079432) (lf 1351829) (lf 1351829)) (node (lf 999917328870719638) (lf 7231916398394055458848) (lf 999917328870719638) (lf 999917328870719638)) (lf 3211559)) (node (node (lf 963870385950048390) (lf 963870381587300406) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738356228129) (lf 5903624713299868942348) (lf 35738356228129) (lf 35738356228129)) (node (lf 53332689952801) (lf 7674728331454972461094) (lf 53332689952801) (lf 53332689952801)) (lf 3318163)) (node (node (lf 2214846493) (lf 119854284357696) (lf 2214846493) (lf 2214846493)) (node (lf 44535120453641) (lf 891789697939456012) (lf 44535120453641) (lf 44535120453641)) (lf 1630363545429098538) (lf 136348770959418))) (node (node (node (lf 4630814725) (lf 1117015860944044060) (lf 4630814725) (lf 4630814725)) (node (lf 7449485359) (lf 9150639022727563657306) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322191048) (lf 747680007421476886) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1040481)) (node (node (lf 7600842271574581133446) (lf 136347495825448) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101717107859607) (lf 7674584199774221926408) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901717) (lf 891800693055733792) (lf 8120901717) (lf 8120901717)) (lf 3326257)) (node (node (lf 3825377289) (lf 9371972910223507357750) (lf 3825377289) (lf 3825377289)) (node (lf 14161633475) (lf 6493929530858903093260) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 7674674293757002055728) (lf 15369789603) (lf 15369789603)) (lf 3244399)) (node (node (lf 6644080675) (lf 1144042956669141056) (lf 6644080675) (lf 6644080675)) (node (lf 936859236700815496) (lf 7010456383720266088468) (lf 936859236700815496) (lf 936859236700815496)) (lf 110620845065368920025317422) (lf 1008916274136809479))) (node (node (node (lf 1122439) (lf 136347495268392) (lf 1122439) (lf 1122439)) (node (lf 16040583343) (lf 5682227753418909384712) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 8191210135125922136086) (lf 14430134419) (lf 14430134419)) (lf 3178761)) (node (node (lf 11879456905) (lf 119852807749676) (lf 11879456905) (lf 11879456905)) (node (lf 4362543159) (lf 7453277314084833198088) (lf 4362543159) (lf 4362543159)) (node (lf 122060489179290) (lf 7305703376888051138596) (lf 122060489179290) (lf 122060489179290)) (lf 3195205)) (node (node (lf 119857371897994) (lf 1144031961552699450) (lf 119857371897994) (lf 119857371897994)) (node (lf 125908377215173) (lf 6051252709085342334988) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029808136231) (lf 7305766438277950718008) (lf 61029808136231) (lf 61029808136231)) (lf 3416479)) (node (node (lf 10773348921001831055364) (lf 8634058121173113978952) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535388921925) (lf 7010501419716539875348) (lf 44535388921925) (lf 44535388921925)) (lf 62129856716849) (lf 126452897808486)))) (node (node (node (node (lf 286731) (lf 136347495268380) (lf 286731) (lf 286731)) (node (lf 22542605918217) (lf 1026932872743518284) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989319) (lf 7453367392674450538516) (lf 6375989319) (lf 6375989319)) (lf 7986798647)) (node (node (lf 1663115) (lf 7516717096) (lf 1663115) (lf 1663115)) (node (lf 1466531) (lf 5903633718300100444168) (lf 1466531) (lf 1466531)) (node (lf 52232641470535) (lf 6789149501329412243482) (lf 52232641470535) (lf 52232641470535)) (lf 3195163)) (node (node (lf 5704491029) (lf 1117019159478976556) (lf 5704491029) (lf 5704491029)) (node (lf 96111964126363120197550110) (lf 8781532959386884407304) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140202699579599) (lf 7010591501604692099110) (lf 140202699579599) (lf 140202699579599)) (lf 3375445)) (node (node (lf 6375858207) (lf 112157702848576) (lf 6375858207) (lf 6375858207)) (node (lf 127008023044291) (lf 7231916387398939181068) (lf 127008023044291) (lf 127008023044291)) (node (lf 15504023753) (lf 1071961172301512766) (lf 15504023753) (lf 15504023753)) (lf 9060614184))) (node (node (node (lf 1335443) (lf 954873077803057180) (lf 1335443) (lf 1335443)) (node (lf 95668988559498) (lf 1144030862041284692) (lf 95668988559498) (lf 95668988559498)) (node (lf 62128917192777) (lf 720658409657204758) (lf 62128917192777) (lf 62128917192777)) (lf 2089087)) (node (node (lf 1302673) (lf 117655261069352) (lf 1302673) (lf 1302673)) (node (lf 31339772698647) (lf 7010483398720960593928) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 792721501253402656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326247)) (node (node (lf 1543675913) (lf 1053942375476887606) (lf 1543675913) (lf 1543675913)) (node (lf 11806208975238511067168) (lf 6493920523659648335884) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15101313232) (lf 936839987864404006) (lf 15101313232) (lf 15101313232)) (lf 3375461)) (node (node (lf 53328528777233) (lf 1035951066443415616) (lf 53328528777233) (lf 53328528777233)) (node (lf 48933166948361) (lf 6051207677487115059220) (lf 48933166948361) (lf 48933166948361)) (lf 130857656139978) (lf 123154362794048))) (node (node (node (lf 13221568645) (lf 1117021358502264860) (lf 13221568645) (lf 13221568645)) (node (lf 4228243495) (lf 1026943867859796064) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322158224) (lf 7305703369191469744150) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 991297)) (node (node (lf 3288473613) (lf 100059853537324) (lf 3288473613) (lf 3288473613)) (node (lf 100617327796375) (lf 7010510420318724866056) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901705) (lf 1071944679627096096) (lf 8120901705) (lf 8120901705)) (lf 3359035)) (node (node (lf 5972959241) (lf 109955995140154) (lf 5972959241) (lf 5972959241)) (node (lf 55530505183301) (lf 7674521151578461880332) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442819) (lf 7453340386469849055280) (lf 15772442819) (lf 15772442819)) (lf 3342703)) (node (node (lf 12013838499) (lf 918844282663174216) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 693635712381304852) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 140203773485287) (lf 1008922873824018516))) (node (node (node (lf 1122313) (lf 963870381587218472) (lf 1122313) (lf 1122313)) (node (lf 62126769446959) (lf 6493884492663606050824) (lf 62126769446959) (lf 62126769446959)) (node (lf 1744981) (lf 891795195497594902) (lf 1744981) (lf 1744981)) (lf 3326217)) (node (node (lf 14027202705) (lf 136347495432236) (lf 14027202705) (lf 14027202705)) (node (lf 8120639543) (lf 7010591485112017682440) (lf 8120639543) (lf 8120639543)) (node (lf 53332690034775) (lf 7010591500505180471332) (lf 53332690034775) (lf 53332690034775)) (lf 3227975)) (node (node (lf 18143888236557) (lf 126451354222650) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670172896167502018) (lf 7010483400919983849484) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007367) (lf 882806687940509752) (lf 15504007367) (lf 15504007367)) (lf 100064886702108)) (node (node (lf 125355399856260) (lf 1008916275210747976) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724082885) (lf 7010510426915794632724) (lf 114912724082885) (lf 114912724082885)) (lf 811091) (lf 139647037456496)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144014369366392860) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339370061861) (lf 9150548947436481200212) (lf 31339370061861) (lf 31339370061861)) (node (lf 14027448519) (lf 7674755343157132083220) (lf 14027448519) (lf 14027448519)) (lf 16712130775)) (node (node (lf 81000833945388945089052676) (lf 954873077803057192) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1515699) (lf 6789077433839769534472) (lf 1515699) (lf 1515699)) (node (lf 122609976631495) (lf 6125057710773940551712) (lf 122609976631495) (lf 122609976631495)) (lf 3440925)) (node (node (lf 3691241495) (lf 954863182198292534) (lf 3691241495) (lf 3691241495)) (node (lf 140200551833759) (lf 8781541966586139164680) (lf 140200551833759) (lf 140200551833759)) (node (lf 9371954918371161194654) (lf 7674674288259443916838) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3490133)) (node (node (lf 14966595743) (lf 1026937269984591936) (lf 14966595743) (lf 14966595743)) (node (lf 8486466154191170060422) (lf 7010591487311040937996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16644882660) (lf 999906875724726340) (lf 16644882660) (lf 16644882660)) (lf 109960491499564))) (node (node (node (lf 1089541) (lf 112157702848540) (lf 1089541) (lf 1089541)) (node (lf 26941055131685) (lf 9371954913417183887446) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901350691461298454544) (lf 6493992586751244533782) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 140203773386943)) (node (node (lf 1433739) (lf 1117012562409111592) (lf 1433739) (lf 1433739)) (node (lf 93694038668630720082395158) (lf 6125057697579801018376) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348809) (lf 828750298272432160) (lf 53332287348809) (lf 53332287348809)) (lf 3195179)) (node (node (lf 3825475607) (lf 900819988549009462) (lf 3825475607) (lf 3825475607)) (node (lf 5033746499) (lf 7305577262904345001996) (lf 5033746499) (lf 5033746499)) (node (lf 15101198496) (lf 7010555475006696325162) (lf 15101198496) (lf 15101198496)) (lf 3539301)) (node (node (lf 123156108132496) (lf 125351842578496) (lf 123156108132496) (lf 123156108132496)) (node (lf 13490512069) (lf 7010438369321756573716) (lf 13490512069) (lf 13490512069)) (lf 1071985919098699946) (lf 7516717067))) (node (node (node (lf 11074183301) (lf 4295327784) (lf 11074183301) (lf 11074183301)) (node (lf 11879702695) (lf 1144039658134306916) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 7010591492808599076886) (lf 6107603027) (lf 6107603027)) (lf 3187075)) (node (node (lf 3288604689) (lf 1144014369366392876) (lf 3288604689) (lf 3288604689)) (node (lf 7010591510958326464662) (lf 7674593206973476683784) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 50033349713947) (lf 7453232293481722200100) (lf 50033349713947) (lf 50033349713947)) (lf 3506491)) (node (node (lf 10330573028833030750216) (lf 125351036977210) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 97926090784102505085681668) (lf 6272586616372495335436) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 195719848542276) (lf 8781505959779352690736) (lf 195719848542276) (lf 195719848542276)) (lf 3424627)) (node (node (lf 15235080355) (lf 9150539933640156676168) (lf 15235080355) (lf 15235080355)) (node (lf 129206509478091) (lf 6789122476433113088020) (lf 129206509478091) (lf 129206509478091)) (lf 140203773452495) (lf 1008923970718318603))) (node (node (node (lf 900799099506311300) (lf 1144014369366392872) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 62126769446953) (lf 5903624711100845686792) (lf 62126769446953) (lf 62126769446953)) (node (lf 1531270608053633044) (lf 6051252716781923729434) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3293453)) (node (node (lf 10134659219) (lf 963886874261880876) (lf 10134659219) (lf 10134659219)) (node (lf 16644513974) (lf 828737104132898824) (lf 16644513974) (lf 16644513974)) (node (lf 69825364451415) (lf 855774095059959844) (lf 69825364451415) (lf 69825364451415)) (lf 3490121)) (node (node (lf 1279038238836817932) (lf 139646433361978) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8412670172895966150788) (lf 720652912099065868) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911015) (lf 999900278654959672) (lf 16040911015) (lf 16040911015)) (lf 9060057128)) (node (node (lf 88859811084653856798556166) (lf 8634112164368642523208) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 936861435992506508) (lf 7010555462912068419604) (lf 936861435992506508) (lf 936861435992506508)) (lf 2023635) (lf 4295295004)))) (node (node (node (node (lf 1335429) (lf 109955995140124) (lf 1335429) (lf 1335429)) (node (lf 10920724719606218145828) (lf 9150593983432754987092) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14966972619) (lf 999880487445659668) (lf 14966972619) (lf 14966972619)) (lf 17114783927)) (node (node (lf 918813498284261508) (lf 109958679560232) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12013838485) (lf 7674521149379438624776) (lf 12013838485) (lf 12013838485)) (node (lf 122609976533143) (lf 6789149504627947126816) (lf 122609976533143) (lf 122609976533143)) (lf 3195173)) (node (node (lf 118209782145171) (lf 1035927976698921014) (lf 118209782145171) (lf 118209782145171)) (node (lf 139650795946142) (lf 999873890375893000) (lf 139650795946142) (lf 139650795946142)) (node (lf 1843297) (lf 7231979452087373643814) (lf 1843297) (lf 1843297)) (lf 3359067)) (node (node (lf 12819095703) (lf 1144030862041055296) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453701) (lf 7453340366678639755276) (lf 44535120453701) (lf 44535120453701)) (node (lf 16644866248) (lf 1071971067906162768) (lf 16644866248) (lf 16644866248)) (lf 100064618348598))) (node (node (node (lf 1409392645) (lf 117655261069340) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 1053959968065929302) (lf 1433647) (lf 1433647)) (node (lf 123709085556937) (lf 6494001593950499291158) (lf 123709085556937) (lf 123709085556937)) (lf 140203706269886)) (node (node (lf 1695879) (lf 125351842578472) (lf 1695879) (lf 1695879)) (node (lf 101717107957927) (lf 7010501413119470108680) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332425) (lf 8191210140623480274976) (lf 53332287332425) (lf 53332287332425)) (lf 3178801)) (node (node (lf 5973155863) (lf 9371909859828724056118) (lf 5973155863) (lf 5973155863)) (node (lf 15235326147) (lf 8191020978444014092300) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 7231979454286396899370) (lf 7181492323) (lf 7181492323)) (lf 3391851)) (node (node (lf 1335331) (lf 1117019159478976576) (lf 1335331) (lf 1335331)) (node (lf 14027399365) (lf 5903651739295679725588) (lf 14027399365) (lf 14027399365)) (lf 62129856929871) (lf 139647037456448))) (node (node (node (lf 73735) (lf 123151745122344) (lf 73735) (lf 73735)) (node (lf 12819226795) (lf 1144042956669190250) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 7231979443291280621590) (lf 14295916739) (lf 14295916739)) (lf 3318163)) (node (node (lf 10805715085) (lf 139646432919596) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651826838) (lf 6789194527430081380360) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066955) (lf 765702102512386084) (lf 122610245066955) (lf 122610245066955)) (lf 3350935)) (node (node (lf 85231410240267290920763402) (lf 136347495432250) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125908377182403) (lf 7231817308207136849932) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789605) (lf 936845485422542896) (lf 15369789605) (lf 15369789605)) (lf 3449251)) (node (node (lf 1351717) (lf 963880278936961096) (lf 1351717) (lf 1351717)) (node (lf 8043708269824413548682) (lf 7674566191972782178324) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1076488969238724782) (lf 1117012563684425818))) (node (node (node (lf 109960827576452) (lf 7516667944) (lf 109960827576452) (lf 109960827576452)) (node (lf 11879694480) (lf 6789068426640514777096) (lf 11879694480) (lf 11879694480)) (node (lf 14295908500) (lf 7010483408616565243930) (lf 14295908500) (lf 14295908500)) (lf 3244303)) (node (node (lf 10403111059) (lf 117655261069356) (lf 10403111059) (lf 10403111059)) (node (lf 1414164371814629402) (lf 7674701293364533772296) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 105785658228184424395685918) (lf 1071946878650351652) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3260747)) (node (node (lf 2214846487) (lf 1008916274136809536) (lf 2214846487) (lf 2214846487)) (node (lf 56630687899719) (lf 738667310608580620) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526599) (lf 8781532989073698357310) (lf 131407143526599) (lf 131407143526599)) (lf 9060220968)) (node (node (lf 127005875298467) (lf 9371999941716876279880) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695823) (lf 7010591491709087449108) (lf 1695823) (lf 1695823)) (lf 1728691) (lf 136347495235612))))) (node (node (node (node (node (lf 548869) (lf 123151745122332) (lf 548869) (lf 548869)) (node (lf 8486322024707295297670) (lf 8412724216084984234060) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 855765298966937620) (lf 5302214727) (lf 5302214727)) (lf 8121147447)) (node (node (lf 1155211) (lf 123151745286184) (lf 1155211) (lf 1155211)) (node (lf 1450128) (lf 7674512142180183867400) (lf 1450128) (lf 1450128)) (node (lf 52232775721031) (lf 6272631660065350516762) (lf 52232775721031) (lf 52232775721031)) (lf 3277079)) (node (node (lf 7748434236364146507923) (lf 123152819290156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956091) (lf 7674728314962298044424) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202833862863) (lf 7453277330577507614758) (lf 140202833862863) (lf 140202833862863)) (lf 3260753)) (node (node (lf 6375596059) (lf 1117002666804314176) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768159698950) (lf 7453250294686092181516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805189808295) (lf 936853182003937342) (lf 135805189808295) (lf 135805189808295)) (lf 119856096297000))) (node (node (node (lf 1204363) (lf 7516717084) (lf 1204363) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 1053958868554301524) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712209) (lf 6493974572352735019030) (lf 1712209) (lf 1712209)) (lf 1693419988264353848)) (node (node (lf 81605370723245044590002182) (lf 1117004865827602472) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101167016476820) (lf 6125039683181291503624) (lf 101167016476820) (lf 101167016476820)) (node (lf 1108007568553951382) (lf 7305703374689027883040) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3227943)) (node (node (lf 963870386419851398) (lf 1008906378532094006) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 35738356162593) (lf 6051198665889813790732) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332287299617) (lf 882796792335859750) (lf 53332287299617) (lf 53332287299617)) (lf 3342687)) (node (node (lf 2214830097) (lf 1117012562409111616) (lf 2214830097) (lf 2214830097)) (node (lf 48933166964745) (lf 936825694213242892) (lf 48933166964745) (lf 48933166964745)) (lf 131407411962059) (lf 109960223064128))) (node (node (node (lf 9463472261) (lf 1144037459110920220) (lf 9463472261) (lf 9463472261)) (node (lf 3154468903) (lf 1117012562409291866) (lf 3154468903) (lf 3154468903)) (node (lf 8265082710607389065360) (lf 8191102048734865047574) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1040449)) (node (node (lf 1187857) (lf 139646433361960) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 738665111585325064) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769417) (lf 909815091565248544) (lf 66526963769417) (lf 66526963769417)) (lf 3408183)) (node (node (lf 5972860937) (lf 9371981917422762115126) (lf 5972860937) (lf 5972860937)) (node (lf 15235375299) (lf 7010438364923710062604) (lf 15235375299) (lf 15235375299)) (node (lf 15772475619) (lf 828759094365454384) (lf 15772475619) (lf 15772475619)) (lf 3260783)) (node (node (lf 2886000675) (lf 136347495825472) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 7231817312605183361044) (lf 1663051) (lf 1663051)) (lf 110621361578709332567638062) (lf 1008916276754251848))) (node (node (node (lf 1237127) (lf 139646432804904) (lf 1237127) (lf 1237127)) (node (lf 1450033) (lf 5903588682303826657288) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 7453367393773962166294) (lf 14698569923) (lf 14698569923)) (lf 3211529)) (node (node (lf 14026940553) (lf 123151745286188) (lf 14026940553) (lf 14026940553)) (node (lf 66524816023607) (lf 7674638242969750470664) (lf 66524816023607) (lf 66524816023607)) (node (lf 120410617757850) (lf 7453277329477995986980) (lf 120410617757850) (lf 120410617757850)) (lf 3227973)) (node (node (lf 119857170497674) (lf 1144037459110920250) (lf 119857170497674) (lf 119857170497674)) (node (lf 117111478853765) (lf 6125039685380314759180) (lf 117111478853765) (lf 117111478853765)) (node (lf 13208400242012121219110) (lf 7674701319752812838968) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3383707)) (node (node (lf 10773348923200854310916) (lf 981894677446475848) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388921869) (lf 7674584206371291693076) (lf 44535388921869) (lf 44535388921869)) (lf 7583965233) (lf 1117021359777448042)))) (node (node (node (node (lf 548875) (lf 100059450884124) (lf 548875) (lf 548875)) (node (lf 31339370061863) (lf 1117004865827897420) (lf 31339370061863) (lf 31339370061863)) (node (lf 7449731143) (lf 7674728321559367811092) (lf 7449731143) (lf 7449731143)) (lf 7986667575)) (node (node (lf 1155085) (lf 136347495432232) (lf 1155085) (lf 1155085)) (node (lf 1466515) (lf 6051207670890045292552) (lf 1466515) (lf 1466515)) (node (lf 65427317907527) (lf 6494019610548032061466) (lf 65427317907527) (lf 65427317907527)) (lf 3277083)) (node (node (lf 14295408787) (lf 136347495825452) (lf 14295408787) (lf 14295408787)) (node (lf 96114251527134608856825886) (lf 7674737322161552801800) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 140202699579551) (lf 7231952430489609371686) (lf 140202699579551) (lf 140202699579551)) (lf 3391829)) (node (node (lf 10805829787) (lf 1117004865827602496) (lf 10805829787) (lf 10805829787)) (node (lf 127008023109831) (lf 7305703363693911605260) (lf 127008023109831) (lf 127008023109831)) (node (lf 16711999689) (lf 7674737355146901635140) (lf 16711999689) (lf 16711999689)) (lf 9329049640))) (node (node (node (lf 1597587) (lf 963880277192015900) (lf 1597587) (lf 1597587)) (node (lf 1053937981793255562) (lf 9150566962934502342742) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 101553310987325458780586000) (lf 8191075027137100775446) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 69826438225983)) (node (node (lf 1433745) (lf 1144031961552699432) (lf 1433745) (lf 1433745)) (node (lf 34638307680295) (lf 7305631303900850290696) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106603593) (lf 8781442900588476366880) (lf 48934106603593) (lf 48934106603593)) (lf 3408169)) (node (node (lf 3825393685) (lf 100063074844726) (lf 3825393685) (lf 3825393685)) (node (lf 1597507) (lf 6789068428839538032652) (lf 1597507) (lf 1597507)) (node (lf 15101313184) (lf 999890383050309670) (lf 15101313184) (lf 15101313184)) (lf 3391845)) (node (node (lf 6510092321) (lf 123152819290176) (lf 6510092321) (lf 6510092321)) (node (lf 48933703852041) (lf 6124994653782087483412) (lf 48933703852041) (lf 48933703852041)) (lf 130857656139946) (lf 125353386082368))) (node (node (node (lf 10000375941) (lf 136347495825436) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 1035951067114553440) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229187940496) (lf 7674638250666331865110) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 925793)) (node (node (lf 5435957261) (lf 1008906378532012076) (lf 5435957261) (lf 5435957261)) (node (lf 105015642742935) (lf 7231871349203642138632) (lf 105015642742935) (lf 105015642742935)) (node (lf 103972048137830297584173128) (lf 6494001601647080685604) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 3391803)) (node (node (lf 5973155873) (lf 116553870213178) (lf 5973155873) (lf 5973155873)) (node (lf 55531042054213) (lf 675616915825278988) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442787) (lf 7674701315354766327856) (lf 15772442787) (lf 15772442787)) (lf 3482023)) (node (node (lf 15235063971) (lf 7896161336625625464904) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 6051252713483388846100) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 131407411994799) (lf 116557293158484))) (node (node (node (lf 4899282953) (lf 1026920777309929512) (lf 4899282953) (lf 4899282953)) (node (lf 35737416605737) (lf 630578720528236552) (lf 35737416605737) (lf 35737416605737)) (node (lf 48933972254741) (lf 7674755344256643710998) (lf 48933972254741) (lf 48933972254741)) (lf 3178765)) (node (node (lf 1204243) (lf 139646432968748) (lf 1204243) (lf 1204243)) (node (lf 4362543145) (lf 7231952413996934955016) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701915) (lf 7231979450987862016036) (lf 69825498701915) (lf 69825498701915)) (lf 3260743)) (node (node (lf 15944730714125) (lf 1144040757645852730) (lf 15944730714125) (lf 15944730714125)) (node (lf 7822338331541218279556) (lf 7231844329804901122060) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007335) (lf 891813887195267128) (lf 15504007335) (lf 15504007335)) (lf 9328607260)) (node (node (lf 1368103) (lf 9150593976835685220424) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 7674593213570546450452) (lf 112713566560397) (lf 112713566560397)) (lf 811059) (lf 139646433361931)))) (node (node (node (node (lf 1106053) (lf 4295442460) (lf 1106053) (lf 1106053)) (node (lf 26940786647049) (lf 9371909876321398472788) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966989007) (lf 936830092259754004) (lf 14966989007) (lf 14966989007)) (lf 16712130743)) (node (node (lf 81000834017446539126980612) (lf 1008916274136809512) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416606373) (lf 7010438362724686807048) (lf 12416606373) (lf 12416606373)) (node (lf 122609976631447) (lf 6493992592248802672672) (lf 122609976631447) (lf 122609976631447)) (lf 3522845)) (node (node (lf 5838921751) (lf 963870381587251254) (lf 5838921751) (lf 5838921751)) (node (lf 105015575691422) (lf 936823495189987336) (lf 105015575691422) (lf 105015575691422)) (node (lf 9371954918371161129118) (lf 828753596807315494) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3539285)) (node (node (lf 10671579287) (lf 1035944469373550656) (lf 10671579287) (lf 10671579287)) (node (lf 8486466157489772093574) (lf 7674674273965792755724) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15436906696) (lf 1071964470836396100) (lf 15436906696) (lf 15436906696)) (lf 9060614188))) (node (node (node (lf 872488965) (lf 963886874261880860) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 9150611998930776129622) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912858317001) (lf 7010501420816051503126) (lf 114912858317001) (lf 114912858317001)) (lf 140204243271902)) (node (node (lf 1695883) (lf 1026943867054456872) (lf 1695883) (lf 1695883)) (node (lf 93696104730989123407855654) (lf 6272631650169745866760) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288983) (lf 7231979448788838760480) (lf 6510288983) (lf 6510288983)) (lf 3244331)) (node (node (lf 5972959255) (lf 9371846809433940754486) (lf 5972959255) (lf 5972959255)) (node (lf 13356277955) (lf 7453151215494289850380) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 7231916403891613597738) (lf 1859683) (lf 1859683)) (lf 3359079)) (node (node (lf 15033704606) (lf 1117018059967332416) (lf 15033704606) (lf 15033704606)) (node (lf 110514274869385) (lf 7305586274501646270484) (lf 110514274869385) (lf 110514274869385)) (lf 1957999) (lf 9329049664))) (node (node (node (lf 13221666949) (lf 109955994976296) (lf 13221666949) (lf 13221666949)) (node (lf 12819243183) (lf 1117019159479058534) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 7305739397988488773654) (lf 6107619411) (lf 6107619411)) (lf 3195139)) (node (node (lf 5436088337) (lf 4295442476) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651925158) (lf 747672310840082440) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224275530) (lf 747687704002871332) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3522875)) (node (node (lf 1269787) (lf 126450682822714) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 6493947545257412608012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 195719848542244) (lf 7674728336952530599984) (lf 195719848542244) (lf 195719848542244)) (lf 3506547)) (node (node (lf 12013887651) (lf 9371900862525073948744) (lf 12013887651) (lf 12013887651)) (node (lf 129206375243971) (lf 7010483405318030360596) (lf 129206375243971) (lf 129206375243971)) (lf 140203773452463) (lf 117656804786262))) (node (node (node (lf 900799099506311300) (lf 4295442472) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 91880723694654925561987088) (lf 6051198663690790535176) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1531272257522401300) (lf 6125039693076896153626) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3326221)) (node (node (lf 10403094675) (lf 1008922871206674476) (lf 10403094675) (lf 10403094675)) (node (lf 34638576115755) (lf 8191183105831576469512) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825364451359) (lf 8781505953182282924068) (lf 69825364451359) (lf 69825364451359)) (lf 3162443)) (node (node (lf 1279039888305586188) (lf 954873077803057216) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8412670172896167501956) (lf 6493992581253686394892) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16577781959) (lf 7305793463174249873470) (lf 16577781959) (lf 16577781959)) (lf 9328492584)) (node (node (lf 88859811120685952419553286) (lf 1035937872975020104) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114362968260748) (lf 7231916391796985692180) (lf 114362968260748) (lf 114362968260748)) (lf 2023603) (lf 123151745089564)))) (node (node (node (node (lf 1597573) (lf 112155286831132) (lf 1597573) (lf 1597573)) (node (lf 10920724715757726105608) (lf 1026937270790029396) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 16040714443) (lf 6125012669280108625942) (lf 16040714443) (lf 16040714443)) (lf 16577781975)) (node (node (lf 112159850864778) (lf 954875276826345512) (lf 112159850864778) (lf 112159850864778)) (node (lf 1515685) (lf 675614716802023432) (lf 1515685) (lf 1515685)) (node (lf 135804653068439) (lf 747685504979615776) (lf 135804653068439) (lf 135804653068439)) (lf 3227941)) (node (node (lf 118209782210711) (lf 100063074795574) (lf 118209782210711) (lf 118209782210711)) (node (lf 1144019320927797406) (lf 1071931485487562760) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 53332690018385) (lf 7305766428382346068006) (lf 53332690018385) (lf 53332690018385)) (lf 3440987)) (node (node (lf 14966579351) (lf 117655261069376) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964805) (lf 7674701295563557027852) (lf 48933166964805) (lf 48933166964805)) (lf 1925227) (lf 1008906381149601846))) (node (node (node (lf 2483134469) (lf 1026943867054456860) (lf 2483134469) (lf 2483134469)) (node (lf 3288719403) (lf 1117010363386036310) (lf 3288719403) (lf 3288719403)) (node (lf 114912724066449) (lf 6789149499130388987926) (lf 114912724066449) (lf 114912724066449)) (lf 1148553160883421374)) (node (node (lf 1433759) (lf 126451354222632) (lf 1433759) (lf 1433759)) (node (lf 101717107957911) (lf 7231862342004387381256) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288981) (lf 7674728328156437577760) (lf 6510288981) (lf 6510288981)) (lf 3211569)) (node (node (lf 2214764553) (lf 8412724203990356328502) (lf 2214764553) (lf 2214764553)) (node (lf 13624729795) (lf 8781316788803793485836) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 7010591507102250238000) (lf 15504023779) (lf 15504023779)) (lf 3457387)) (node (node (lf 2617548835) (lf 1144040757645852736) (lf 2617548835) (lf 2617548835)) (node (lf 114912455598217) (lf 6051225691885624573972) (lf 114912455598217) (lf 114912455598217)) (lf 69826572574823) (lf 139646432968715))) (node (node (node (lf 188423) (lf 125351036813352) (lf 188423) (lf 188423)) (node (lf 16040452267) (lf 1144050653250650224) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 7305766419586253045782) (lf 14295916691) (lf 14295916691)) (lf 3350935)) (node (node (lf 11879456909) (lf 109955995140140) (lf 11879456909) (lf 11879456909)) (node (lf 9076653868811560468630) (lf 7010555456314998652936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245001371) (lf 6789194542823244169252) (lf 122610245001371) (lf 122610245001371)) (lf 3408193)) (node (node (lf 85232590831888008332066826) (lf 109958679560250) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 117111747322053) (lf 7305604284502109274124) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 999895880608448560) (lf 15369543845) (lf 15369543845)) (lf 3506553)) (node (node (lf 55528357437477) (lf 9150548940839411433544) (lf 55528357437477) (lf 55528357437477)) (node (lf 8634004080183119200394) (lf 720657310145576980) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1144045712696787118) (lf 1035951068658057312))) (node (node (node (lf 106507) (lf 136347495383080) (lf 106507) (lf 106507)) (node (lf 1450158) (lf 7010429355525432049672) (lf 1450158) (lf 1450158)) (node (lf 117112082825364) (lf 7231844337501482516506) (lf 117112082825364) (lf 117112082825364)) (lf 3260687)) (node (node (lf 12013723795) (lf 1117010363385823276) (lf 12013723795) (lf 12013723795)) (node (lf 1414162721943142426) (lf 855758701897170952) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 105785658223678075989245982) (lf 6789167522324991524902) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3342667)) (node (node (lf 4228128799) (lf 1026930672914726976) (lf 4228128799) (lf 4228128799)) (node (lf 98530627489893313900199942) (lf 6789149493632830849036) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526567) (lf 7674737351848366751806) (lf 131407143526567) (lf 131407143526567)) (lf 109960491499560)) (node (node (lf 819750800901554310) (lf 1117002666804641864) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436465227) (lf 828743701202665492) (lf 5436465227) (lf 5436465227)) (lf 135255098540210) (lf 4295327772))))))
set_option maxRecDepth 524288 in
private def p23801 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d32392c6dd0e4d1c2e36e870a8e471c943a546a18e4a1a82372c7490e451a6e3a4869a8d3b1d8c37246598ec61a722f8c7570be1005632c8014861b0be40c28249061937fe0308dfe9c9710547254e838c2a18aa6f0c08b1bc137760458ddc9b7303ac6dc43dd811a0f72050c087014107fe03481fe87bf02341ef420780d2081a101c069040508060348200840b01a4102422d811608b2117c08b045d08c604582309b4b022c6d24233811608ca1c9c06b072504860338120824f019c093412980ce04a203dc06500f50276043809c8137021c04d409f810e027a092c0670249048e033812280ef019403b41638112058a0b3c08902cd0e560358394872f01ac1cb439180d60e426e6c33f1b9936ce0258db29b7b039c6de4e2f84ca38ba740c1911c17019c7054e3f8a9a00ca347c067032204820aec083030a0be4347815c9beb019c0c88df4873301ac1cc468f845638fc3474e7f81d6112236dc7250db51bfe36e86fe8d171d84345409380fe033411d803f012539ae0348e6a9cfb06440624e7b839207b235ac6b50455369e0458da69cf3019402580769cef256c4e4830b125d19fe48f83071295029e33f80a69c1b011c0328e0c9ceb012c6e04dd980963762739c0ed082e0312039c023003a01ca337c66f012d205e1dd8076901f203c18488169beb37d40904e7180ce048c6fac01b1be901f6026807c9cdf09641424e6d8bca10c2735c575040139a637486649ccf0174042865f1ca5392e03483b91c951d4e1f184488e731d4c39c4e65866a39220fbc1f7014d37fe1238dfe8df31d8c37c4e638116094c062467980ba029c33c87610cca01c400287649cc3148c27d4e5f8c5e13fa1f0c08d07c1230645f88c10b86231a72ec06904aa031272dc3ab085d393e72783e09cb300dc04b4e5781620a12729c3ff00ba0cd47294e5580ba394e1d283808cfb19f40534e518e0210c2727c0250189393613285de8cfb19f433480709c9715ec1cb46838d06029a724c5a107a5196e02e865a9c0719e405347659c0607d23a9c7650ea617c2434c30710d10c9e193827a9c37149421a41f79c3607da36cc7490db1391e0568e0f817e0a1232bc015014e383c32b46bb8e4a1aea373c7590dcd391607a8e048de71b74379466f8cde029a33dc67b014d384617c80a71c22057270cc1c91c31390e3348672844f0be41134e418106089a71cc0e91c711b3e3b286ce9c7f1d2435c4e3d80ca01246fa4e3180ca38c271dc70b0dba19da71cc255050938de32189c48cbb19743854e35815a02e47104e3387721122340c681014d1c3e3b2870e9c6303947104a5d8ca229726fdc0dd1bf538be20c80c49c0b019c0ce8e048d6b029c70786b48d671d843594e2d80ca039c1e1807a9c47071c2b281f88d4f1d6435346698eb219a2342c05f014e1a1408c46cd8ece1b3235fc6b50d7e09e2338c7630ce11d462f887510e5938763b186b49c37387435346ab80c2388a351c17b02da029c04a866f8cf21d84337465f8de61976053865f0d05195635186ab0caa197433286f11c351bb633e80a68cb7029c33c867d0caa196c33286ed1c37386c0384e2b8662029c1c0867d1c531d643764e278d561c943784e25883a146a711c1c703e936f60258dbc8d7f1d8c35f4e21809201ca70fc08d08260312342c6851c3b1d6433e46c38cba1b0a70dc007070137ee0438dfa9c33098403482c103fd385e3a4868e9c1338243514e158ec21a8a346c7630d191ba63b086e89c27029c708c68d1c1f1d8c33d416581120592706c0db00e5382e07a81208d0f1a1c3a486a89c131d8433247518ece1d42700c08b1c01372e0468dca9c0f1974355473d8eca1cf2702c2c30241380e35580a70cba1a02700c25d046105a604481689bff071c0f9416981fa05a26fec0a70d7a1d8433c4dfb809e026a6fcc0ad015e0c8203cc06500f1218e431864310cd37de03482610392080203ac04d00e937d607180729be702240b4431b884214b218cc31b017e0c626f8c0c106391b2e1af847a8cc7198c3654def83a607542ff417382b205ca6f6c1cd006537ae13a89089bd3115423942b9822e0ae23aac7550be1379e34a87118eba1c42344c6110c71198633086888e43136417e86d58e421cac36a471d8ece1c726f2c4d90be21c7c3ae87548e331c343b387189bc700b401785509bc30974116444f86d20fca222c4450162113a6efc01b005e0dba6eec1cb0459376e24e8495020d376603280e500e536ae19f8daa9baf023420d833f07c137562b685fe9ba702c406081b49ba30e4c6e7c56d0aee17fa0e7c0b7017a00ca0e6c1cd039e17fa252c61f094a01ac20d83929b9b01ac20d83909b9710741f04dc9884a03126e3c0fb08d537162f985f9094d370e0ca85129b83038c6dfc06500e506ee07a8112836f06ec05681b69b7b01941e180769b7718443154db98a5636de20b844c9b6b184c3154db380ca039403b4db180ca0f0403b4daf81d20a126d6c2590bc136ae046841b07b912ae25585f50949145604683391b55144620a806b07660cdc1c943bf8a2a0304288407580ca039c1df80749b570fb420983dc9b5307ac0f48032968f2d1c09b8ba09b4f097c1184da583a208b2397c7650e5d368e21d84430189368622e845f00650bc6144830305f50b9e17382f110e1367e0f882e30439) (q (ReplayFast.packedGroup 6 0x386c18089bb0b9a27044ad8f9505f53e5e4d7899f1c3616dc4dd85cd1382256c2d28f95844623aa7c9c069040200a40624de5851205646f24f918c3218da7c7c4591f1b188c2ff4f8b809201e27c4c34f1f0f14ec2aa4f198a823a7478c85ac9f0b0f641fc4f8380a6028229ec5b90a7a1ce2704ce0900e13086111811718412d36046808707ed15660ef855896933e0c5a683e516913e0e1f383e918d13e0622c85050c36129a7bfc5cd0b613df621e85348be317c438a847097872f545e1816d165d3dee2e48f798e461a027bbcbcf02da2c9a7bac239046a2e2a670cb79046e33827b9c1df16d9321e04680890a0613925abc087011602240ac8091190e2d5c11a8b548573183c15c471988a612cc23944938c1e045c259810d09261c642394c87810e022c0448b51190e08dc6444ec981663b227b8c56b0bfd3dbe11182ff0b4a1b4e39b86d29edb077c7934b6d8a76155a5adcb5b1eda2f5c0b78b6c98fb1b3c3634b5b96b631f25e2c5050a5d2d860b8816b16c12d6e5e2817116b53db60b5816d16613dae0b78b749153096c0e88200913f09547b341d99152227c1a6889483af075c0ec85fe9ed3020c11f86809ecf07241004f658a323d8e056844a9d9b0cdc7664f618aca0e127afcf2107c13d7604284090e553d6e28f84fc973b0f941f58b9c9eb306640b14f5781d23d560c980c49ea703a40ca80c49ea3108c1cb4f4f84a6377252fc02f1e6e368408946418c92190450049cb9e9a272c3218647138d272e52f865113953d3632486410c9a27227a5c46309360d0c2ff4f4380ce3d0a7a4c0591d3d3d1e1f383e51665380e17a86151c053d1659d813b16413d0e03584aa9e83108c31b42bb81d6037459c42b5856a17ac15d4f3f89a60f32701c193062e380c05781b89e7b022c12e80c49e7716bc6eb4f3980b200ca701c317063209947014f378a923cd631085fe8bbf02c405786350bbd3cce11f81c1046a08a2798c0c30162080400e80769e5f179413d4f2d832e03f40944f2b88420e5a1bbc41b06ed3ca60cc825d062d0a1e30b82f30c5509fe14380af04fd3c9e29c85569e4b159c791c7270e593c8623084e29e3f03dc0b14f1d86be120a365c45b0d953c6e22d847a9e33097c6ee4377867e0e4a1b6c36d003e0dda78bc45b08f917b6387872f0aaa17b42384f1588b61202256c62309593c4e31182d89e23116423f4f0f86ca120a786c45908f93c2e14582a69e130da42b047118e221b42783c5410b591c7e38f871108e53c1612e831c9e071a743814f018a8a150c0194eff84ca1772349c6cd0d253bf60e5822e9df7186c31f4ef980c21bc47148e070dda00340fa4ef7810e037406247398e72159a04ec05301390c4617c83109cd30e0473480709deb151c2d64ef381fa1a3a778c19701fa058a777c0e51b6301346d84eed832e0482775c55f08fa0dd2774c4610a021382773c0f71dcb063c0b14ee3866e127474d410582c6059408284e08d7f08d40e086be9c7f039476a454f8a9e38fa2c1c57d0b0617fa770c61d0c6d3b7e282852c9dbb0d0c1a085fe9db71bcc1bf4e118106092470846b58106092417c86b49c1338240fa4ed984ae3b4276bc41507253b561e1807a9da7116423d4ed181da0a12767c42107313b361da83929d97100c3954ec9804e0482763c067033a0312762c52b03713b0e30d85050c753b060c881b29d7f067c0904ebd8ba218da75dce051d73006c6df4eb7833a095c16183169d0f091c0e3808300c21bb43538e869cfb019c73e4eb5817e06ca759c0e91d593ac60d083169d5f064c0d94ead84ae0a126e4c1a11b913aae22c86ca9d53149c2174ea786620dfa752c48502453a8e36e86ac9d4303d40944e2f833a019c7174e9f9c4e0dca746c4251d1937261328dc89d3b15042d94e9b88420e42746c6351d193a662ae85fe9d2f0fac04a4e9581ce36fa749c41507213a4601883709d1f1cac34186650de601c4003837e9ca31cac7284e8d84ca1782733ce67062d3a2e19b83989d13071c70a8e8783e60aa418b4e858cd201c273cc319062e186c733c2650c6d399619883809cbf186c31b46bf847e1afc1144e5b8e0210ba72cc63504ca0c7a72ac55f06e5392613c865104ed389e19e833b0bfd388e0c3872a9c430c5c18c82651c37186c701c5050c6d37460248dbe81e305bc07842dd877639e20aec1230c460b5a078c0f102b90b5616a85f705b9205e71383808cdf01fc337476580c21d920fbc06103ed1a8e06586a28ecf01ac6e84763880e399a32ac0630ca9129625284a682bb09240ae42278106089a3b0c0d31cb51d762018e1a864f090c1934759810a39223abc0851cc91d562088e5e8e9f018c711474d80d6205a3a5c4011ca91d2603f8e5880e3017403841f380c207ca04bc07f012d08a6041822882bf02040af4161810205821c1c06307050e060318380879f02141e7437f80c60dfa1c3c063070d0e16031838483f301840fc41f580c207d208cc05f02310f3604283cc87a302141e8409580fe025204cc07f013108ae041822a87a702141e9474380ce388239fc75d0ea91b263ae86c8802b1d6400a469f8eb21a7a395c7611c051bde3b087428dc71d8437b46d78dc61b5a358c6e30d611a5e37186968e2b1cac38a46f58e561bd239bc74f0e7d1cc63a787308e4f1d9c39b46dd8dba) (ReplayFast.packedGroup 6 0x5c5418067176e04ec6094017802e02f41cd80251f5e0e841d28c0f00b62f9c011c55f0045016e0348bef041a1e22012c017074e0e9460e8c1700ce14ac5dd813317bd005e0328a8b0fb200942288a8907460e7c3c88a87002e2a02012c7d900ca2a2c05e80650fbe0e8c1cf8a8715021e4400b84cd0fc5005e032839b00b6009400b85011e1a1de428a8b1906de29d45428a7707c60fc45328085080e29843518a728fbf019454447d980ca2a2c1cd87d90f822a223ecc06500ce29c43bc8a75026e2a223c8c06500d229e405d80ab04820a1453d47798a562a241d18a86817b147405e46a3807e1a8a25ac5f90be612a205ec39b017a02ac25a844d0ef201942648b16896b192c25a83a715d62c743bc839b08a202f40558069089a34b41518cfb041a1e4225ac4511626131c25e84b50fa21f643ef86450fe12c4e3bc839b017a02ac035844d1b312bae3bc839b017a02ac0358aeb089a3042575c77907360e847d78c0f15d62c4c0118be6962701a45f7820d16252bae0348bef08a2157c5f3820d15d52c763bc839b09923ebc6b94b19804a005c72a4b1388a22bae325879095b32b64640816f16e12b660b8816b16bd2a8e1ec85ac8ef310b4228877894cf0cd41e64a65817200846f947df8c361f7a3cfc79f14ea29840b68a728f3f1e7c533816f15451e7e0b8816b14c91de632587e88e53004c0028e6888a31e7c22880bb017202ac03381b915ee1ca43bc87d31f7e30b466582850f1a0ac465685e5197639646664729817202ac0dc87290f3e02ec0558067050a1f4c1088c510f5b04cc65647298f5a1e7c05d80b9015601a40328b1d15ae3f2c0dc8ab31f76163c1428ae905e63f043948fbe8f5b1e7c22880b9015606e456c80b9015606e40328ab301763efc57587ad050a1f8413a8ae895d710b40d787b295b301ac03383a518da04cc662479f8f3e1e2425b8b190c2a1e123cfcaeb0f3e08440a6813b15b12bde30b82f31f652b6605c80ab037202ec0338285184d1e7e5758ad908a202e4055806b00ce019457b82f303722c4c54d8a8d0746149c7dd858f0f3d2bde0328fcb15ed2c4e05c80ab03722bac05d806518b604c409b8a7505462a94104828515512bae05c80ab00d2019c03281b915d62a4409b8aa695d701a4033813b029a309256cc0bb015601a403282e11f962bac56c821b050a342a575c0bb01560194109820f050a2baa3f2c13715491e863d081f10fc91f6e2458c308faf1eac13a87d68f07334c10b8d048e531f9413a87b08a5308241068ae888a302e405581b90fb62c4c62d806700ca0bcc61187d308a22a7c58b8ab302563efc7de8a8905620a8c57f8d5f04123b645744451817202ac0dc8c230fa6019c22881331f7e04fc1068bbb0546357a228c7d300d6019c616812d17be0a8c6af820d0f123ee429484a90fbe1ca422887830e1e11ca611c06900ce2c647e6813b028e05345d58c25054608346114fcd817601a403380651f9a04dc0a18a91153a29c41518a8f04123b445494fcd817601a40338065154e2ac4546813114ea0a8c55282091da22aa26afc06700ca34be61d8ac702663262629ca7702622a3a623c211028e2f8a58cc789163212dc3ef8784985f2a4c0988a7a8fa701a4033806515ae31140998c9e8f8f01a403380650f8e2a440a38bae8f8f01a4032813b026229e23e0c7c70fa613243e047c7896e12e43e347df80d6019c22c84a88f3f1e7c0f887de96331e2425f8782962702f405c86151f991f6e58c806718e61f6c58980b9015606e40998cca96331f6c58c8b1300ce02e405581b9029a30ba58cc7db02762c4e035806700ca2c74550848b16251f6e033806b09561f6c033806900ca2c646978ad90276311a58cc06700d612ac3c28b19017602ac108828500ce357c09d8c529633184431d806700d612ac0328b191db21f5c575878504ea1eaa7e7c6170c553f2e05e80b91f9d316e05e80b900ce3f2c7e88fd302763f3c62d4fd39fa202f405c8fcf1ae93f467e580bd0172019c09c815118e63f3e3158e831f9b184428c4fcb817a02e403380650c563a0c3088519163a2bdc09e8aa09f8f3f1c033806515663f26546813d15553f1e03380651f8e2bd409b8a949f8f019c032814f026a2a7a7e2c13514e13f0e0958a9497ab2f540a58133027e2eca5eacfc317aa04e45d54fc3825a0514614411983f21a1c08c4fc19f7a07c47dfc789035e1df23edc7db0c8a1f4a7dec79f035e1e727ddc7c7035e1e9a659c06b00ce019462b8af1026632ca7dcc785022e1de27dbc06900ca2b2c680821719a13ed6108820d19bd3ece034806705160b6a6a1c06b00ca2bc41088d429f6301a47d8821b0432333a7d8c06900ca2b2410a8ab48047005c01181ec9f5f02f4055844c9f5b36fc00e81fe9f5709043b246558caa07d27d4c331073e0dfa7d3c1bf1d0b093c0fa46d7885e3a143824047808e1b5a7d2c01f004a00ac0188da108fd3e8e37386fa9f43073c1c94f9f88460e4a7cec5470b693e6e19c83dc9f33187431c4f9789a605827cac18301e604627c0c05f03161a027bcc3470bfd1d0612381f88daf036c03b46059ef21712301c41f0b4e0d1c1ef45eb8a0a386c7618f0d178a3e042968e8105961164251847b0a2215f42ff45e98c0618142f585e90c9619243268f970e821b5c4d7899f1d86))) (q (ReplayFast.packedGroup 6 0x3eaa7f3c4630bfd3f967f188e704ea21727f1c27304e2221a7f0c41d07bd3f7e00e803106dd3cd629f8f349fbb12fc26189ee97ff316457a812d17fd3f6e22c8faa9fb312ec26689da9b1302c428945218a4236242938cbc8a43148428f8cb89faf32ec6c385251b153f562a281da9f2f3e5c1fc4fd38ca2249a7e8c33907bd3f362a2853f1f412bbe30c8aee9f9718847e3c54b0bfd3f062fc85f503fa16227dfc61f0bfd1abe357821c9f7b1154517c453145d3ec602c83728bdb0d442f6447186a23ec438984709f7702c4061827c9a8703946a1447788ee1cca7dcc62105b53ede0748eb504f93ed630886369f631cc47c34faf80a202827bcc3451ef111de38a84769047191c4114fad9b0e36041ce8d7a9f57186c2ff4f9787c2104c1fd4f75835620927b5cee70a5d3d9636a82fe9ec33d84328864d14a3194c5284f619ec2192c32489ae9ec3271c32789b09eb719344e04f57887e0312797c46300650d1e1a383e09e4b1c543994f1f8c321622781c19702d1289e075844c9447289c2df8a229ddb16ec2e189f6944b16ec2e18a249dd711942ff4ee181b2394275dc0bf037128b6516899d0c862662516c6470ca228b2529cebb0ca2194c5294ebb9d76191432189ae9d77272432789b29c6f1eb45ef4a5d9c6e191c52e49f593ea27ea71bce3713813a5e21e852c9d0b0df46094a5394a6191c4d74e5983a2096c1174e558c2218ea36bc0d30dad384602c8eea9b4b061470846b5830a1ad2263c40d098d35d6071807a99c33dd46704d7381b23cba6b8c4171ec935ae2018f5a86230924188476381a61d8a3efc03f0fbd357e7d88fb69a8f084c7da4d4384aa3eb2685c1871f2d34162078f6099a7033c74b4bf184ae3d5a249c4530925089e12482268ebb035c3ae432781aa0c9a3acc40b0eb11d5e20387568eab06343aa474f84961d3a0e9c1d317e12a6e1ff8a9a950b066c5424ccd83361fc2065c03d019532ce12c8dae990b064409145eb8c3617aa640c0fd1dd931c60728eba98db03943a6474981921d2253bc56f14ed31ae12e8ddc98b7096c6d24c578aca1952572c42504be0312561cae5158608446734ae58412083457247bf8c8619443df4c31839207fa612c2550409308e0ef821f1e4e1abe39786ae983b037404d4bf1857a080a5dbc1c904052dc62fe82da96c7038404f4729883e097c2d585dc8cab1ca432a4b5f884a068431a85168e83071c3a04b1d8c36118428584a29633142c79047ad8f5a3dac6424149829229c2589c6230c420e524fcc9f513f216e44fe49f58b7e16ec4fa489386a20d3c44941bb809206ea404c80310120d444024af383363c7a577c5ff1c4e2bae2a5803295430cdc7494a9b86660f941e647cd8ae63e7a3c1c78304221f32545c31d1dc20c5a542c41d09be145a541c0fd1c09176e2a683d70b5917662ec80c30bb529e629c8f270b7e3c9253bc5f30bf237bc12a820083cb06fc0f981e50cb21a923e8c05301351e16544813917751de61d483eb0082033c20083310ef23ea43758e290d3a1c141aa84bf085d1de61d483eb0082033c25984b706aa3c0c2174657810203cc0c186568cbf12cc25b84bb1439131e0408063090e061c32f8fa8898301ec03c80b1003e0e42011c5651d09005e033839b002e1f442638023074e0e946388faf00ce131c3e8801700460e9c1d28c71098231cc29586a3827e30b2260c4eb0d45008e0338065021201a454f8a9107460e7c54e8a990ef22a4c2608a771e862a842438023151e08243c24a7780ce019454f852b14e7050c546469f842e30c20f1c6730d3e078a3c8c1bf0f21299626885128fe3137c6f947e59c821aec7b447e388d617fa3d6c17102d62d8a263c017025a131a260c4c10f59131e00b81310fc91306035806709563c342758451098e12f426087e28fcb019400b812b01722aca3e8c0170fca04b40358067028e31b23e6c20d19c9032e0b880cb0129131e3e684c70fa11f9600b806500d6019c54d813116211f862fc84808fbf08ec04b44338cba10ca3ecc1bf03e51f0611182f0804b009457883ad1ad500961d3839f15dd005e03380250f821f7c1d3801705422eea00bc0170fbe124402d80250f820e9c3f084eb1e860a843ec8bfa8fc301a41508bf08fbf1f0403580670fbe0a845db47df804a1f04035813b0542304a3e0c02500d6016c00b84eb1e8601a403387c11ade316468b8d4709221f6610887848f8301ac00b84eb1e8601a403383a718ae34446a184890f09009603380650f822a5457a8025017302e405581b28f830a8402d801709d63d0c035806700ca29ec5418a7109221f5c3c247ad87361f023bcc0bb1da1009609b8aaa802f016c3ec8779074e0e9400b8025054235ca3bac1c70ec9009600b87d90ef20e9c033802505423162012c017004a1f643bc83a70fbe1eb400b80250fb21de41d387df0eea1f4a3efc52b054235d23bac7d904221f8410887748ef3005c3ec806b00ce1de43ef83af027631aa3efc06b054235ba355c2470d551de601280170fbe14ac3bc8cb28fc31e34139877c8fbf01ac1508d708fb3005c3ec82a100d601945788af507462bca3ecc0250d4614ac3bc8fc68f2308247d54789951e1f9456347798542005a351c0b9015602f60d9852e80b702ec0558284804b02f422887e30c921f8200bc06500d6) (q (ReplayFast.packedGroup 6 0x426e31082dea133088c17f50978a8e16ba2b3c60d0acd42562e685ae868b0d1426e83e09f1f0b5c16d819d20663e3c0914af389ce2bcc2704e91803a3a42849c04f014142461b4847a9f4b10947d2508f8b9a3ed2287c61b0a1e18ea15bc1f105120ada846c52503613e8e19983cf1f460d5a820cf0d1c9b015c23d4c7b884a39325acd04116b205bc63d4e498476033435386c11c91422e07b80fb09c541060b88b5892af05c40b58b52925726fc4ab830b12553ece13081fe98af103c62b4c7f819201c262cc17f01ae1a0a5edc5d90bba109431d4bd98c1a07c47d94bd1882a0e5a5b7c52d01d614ba5aecb5d02de05ac5b74b5d96ba05c463f4bc997922cd25e0cbc116512f3659d8bcd02da2f7a5e3cbc702da2f625e4cbdb02da2f225e0cbc102da2f425b5cb3316522cd420781bf06620e7c8204b5996d605ac5ac46a18a7237920f1c03f0476078c3ef46758d4219d254fcc59153e04dc09a8af4953f316454a814f153d4226844814d02663142844d08b152530ee844814d1875422e09b8ae8a1132b1c09b8a8e98b305340a5813318b1421e6288a93074e3132842c1d70459420e20e8f9aa10304dc538507f83a239aa83ec1d71bc12a862b785fe87670ecc550507b815a03042245079820204a27e8c4131fa10bf614482fca09f066c0b14fd7833e049a7e2c1411f8936568278d9514f53f160d18bd51f8a2aaa5d1c405081e2e8a6fec2451bfa35ca420c12b026a2cba13dc23f04f501d603a85348a4314847eb481390261fdc0f88840a0ef074412d81fea0eb03d471a8120a0bf417c1028101017e0482756c0fd1d5941ce07181b8a0e3106c19f8398a0df3be41c08e57801e004c3b24847908e26cc0d5882a908f06bc0d488469b5b096472b8dac9d530e8c754506d86723f82835c4110b9541a628184e2a0cf03d4092506584c60812831c19d024d41861ff843091ff10741ee48f591ea23fa544c05915111b5636a84d89cdb0364736467d80ba19f282fcdef040541762bd8ecca0b710347d450598802122c7d4505781c614d282ac08b04b60312829c407066a0dfa666c0fd19994146198839f08de0d52827c13f02662ec2826c5410b5d30ee0998c3aa09703440385049881e06fc82050478b560f7a822cf230ad13ece1448303056d29e63108fb28c13182453c4d73848a35ca188c18506211f7e06687dea08703d46424a5f8062297a744c2471d11311e1068c46a083159440b8022a07f06a46f3503d8c2218dc1328e54a077012403b4fe78c32175c31c436f80ae0dba7e1c3e51991379e22a810d08e6379c0b94fa584b23d4a790c5030a612ffe3c28bfe9dd716bc62d85889b2b04fc0958a928f8712ec26687c28b0b16142ff4d3b88b6117c6f94d359a1a08345764ce18c463f9a66ec5011e412aae5ea8aab1f8629f266cc35d1f492e4e30f8eea971336546bd4b8399c234d45c1823b19b12a260468a8896fb2df469d8b93047233aa5becb7d046a08ec5c44b7d96fa08dc66e48cb86120c1c4654f8da0463e326cacd950c5e365a7c6c4611f1940e602680789d5b065c0914cd3a05e3ab25ddc04119a51e163c28145025e2a7a544c33900651a8e3518bdf151204cc5dd46a3a06e1a8c54f5037825604b45595035868a0f72815c2db05ae06740915005815a4012812c26104013ffe13285e2945f10841c942d585163e320aec15d05a928667ff8a2f143140768128c069a8f188481185fe92270c1c4894869a05621a44354abba03a2aec6a38cd09fb3132c7ec503385b640c608085fea05f02bc056831ca05b0a341478032a0470a44816501da03a408a816c2930065111e20b8446a0570c2418588769fbb098c1004a1d898a132c4e849d59fba275450e501d842e08245655019a03a4062814c62308ca0a4c2ff4917860e0c2448b5025a04a318a813caed17fa04fc6585025825a2bfa4e7c4bf139d408e6808d4715b921ce81182e505de21ca811c93105d2223a4a7c94f0616248a07cc0f901f617fa810c193063925d64a5830312e9407e07f84a88d6b071c35a44bd88520d2c25e8d92942f18947b049d793ae130c80f49d7942e12e44eb49919322130c8104991932212e44bb5019a032266a80ec4c5203940862598978a03f12cc4f0446788ce0f7a80ec4bb1321406e51584b3147d406625989a091eb131425d88f4a02f28b426184b313ba190c4f048ff91f612cc47f501589523afc251501392f2045c49047938bd2189a00bc0170f253d6e3248f5aa023139c28d500f866e0e52806c11718b1402e3ad8626a013193432488ea9407280c3238986a00f1ee432887e8a00b02c428d4a498c8e194452450038c862692800c99b0ca228aa7ffc45508ae28523d3c0170f4d3ff6220843901893fee30f85ff15d715245754ff9806207b27fbce3b085d3fd628686368fcb08fc3f24a31946a190c51849cd86a20d3c4e64d9f8e6a1ac46cf4e4f814e1b9427c45139caa3d5c2894559811a393a1d8c06f076215627f9c12d18a1159e0f885669eaf1a242128e549e4b107c7bc83e0886f10dc7ab46f5806211aa23ac4751e4a3e1a1d8c7330dea0ec250dcedd0731264e4c9865114353fc64be865113d917c630584530be1273e26484b7139d3fbe26184b313b51466058851893ab13244ea4fed8c3218e27f5c0eb037203042254fe988c6) (ReplayFast.packedGroup 6 0x6fc120840100c603640588425083e2cf459b80850dee2c940c085250e561c04728839d1b622cca728c401085e36c47a346f7810a100403183850dee1bc47148e070dda07cc0c5818705522c847798b228caf0e140318b2d01b2085c01c80710cca1ba470a8657165209040df8bc303e62cfc1548425083e2cf459b8f5d20a6062c0c3848516423cb45914657870a2cb406c8217007201c4336870b0cd61b0c33286e907fa195c2b18659167e109420f8b3d166e0214829848509222c848288ead059e2c8c59881851f7d1966596821701b209142f288a904f208d4595465787fa03647298b37083e2cfc2f2800f801e10d2218c129164107860398b290482038c0318db116762ccc1988e751b8201ec5938035078606fc1048b390802036482c86570dd61bc459186591c0e07cc15482b1166207847948b2a80e706e459f80e304c615d40398200837316dc0dc8b211ca210c45964e519dde2ccc20786dd16763ea43788e071bb22c9c71c8b29049e15940df81f905623acc598443181c636fc0718db116661b742078065003e012c5938e51165201ec59d839b07863ea459c86eb1c52179406c8e1d0e0a10c421a83e3182a147c59e8195083a3f8482a859f1e662caa728c20912de15943788e071f4d06e607181b91daa2ce20dccb3f01c636c40c8837903722cb46ec8dc116762c9c00c8745018636ba3a2c0651cba398c5948b6b0e9e2caa0dccb3f081e1b740718db116660cc41c2837f1c521c140c885e501b210d428e81b88def414c36ec4850dba2c840c88e708dbb122c59d46c5890e2cea279c0d300e10e161d18b3a84f731c459481c901b21bdc38086dd0d8a1d147148723081e018c1d28435001e158c4548f67165609847b48b3103122c8413d8203058a2cba13dc21b064609ea007c3a5081e1d2c7298385001e2cdc279817916790d1620e83449c130cd41998b3516660edc03e477581061dd2701c20904222c9c5308cb598e236f459c4c718aca103c06c85e51786298473a8b3b164a3e741d187051c520e041c28335001e121c59b831f167931ae2b2840f1c521a9c1c08013004530a61cd8078978703641278211074a315a5d1c3ed1fa12d6612087650f22071c5938c6b16552a160c68185167a137c59147098e461c2235fc003001a382218fc17d02f62c846668b2282f310040bc87450dee38a438083811cda0cbc009833107c61afc599417982f209142f280d9080217142e4859f0c5a0c7c1c08e290e0a39b421a83e30a3a3f84542802f164606140c18b3116420b3c090431f82f20cbc6e584df164606140c18b3116420984167831e8d7f107404682450bca10048418fe109be13742cf8b231c2206140bd8183164e2cc45928b210d7e2ca42b282090b8a3a8c0fa46bf80ce05e42f280d904c20b3c062881701c62cbc530821b0d7e41dc595400f866a2cdc1988b33001e0cbc12285e501b2100403186830d02394438586dd0d760f8c21a8b590b8a158c2b28b2917462cf484184dd1c222c9c79988a916552e8e06c85e5086a147c59d4b5987c60cd459b832f0b3e3f842918b3c943b0674090801b16760e8c1d38b391d2a298240bc179102e2c9434780fd024e2c8c0c28e031661205e0bd8c8116451d3e5e6839b1dde2ccc1dd83c3166a2e8c2b28331102e3bbc59980e50106093c03085650e9e103c19882a91bea2c941748b2f18e22cc403d839b07860e0456d8b3893ab094420283910726121424e8563167a2cec317818d0b9235ac372874692df1594198840f070d07860e0823503c125562b88f70928f0ed43e64945928a2c241d28d92928b0e741d08b16899b27542668a1c9257325c2938ce892532d645e1491d925625bc1818946923725144dc830312d5237646e89290616255246ec309060e246a46ac92b06120c1c48e48cb9196233446b830b11dd232e46588d50606237224dc495093637ba4a9c953156632d409c8c2c92a73f2409d81511851249e493830b12a52eae09d8147029a2eaa830c0ad1b7d2d065a08239046a2d125a0cb41046e30d281dc4a10bfd3f167a38c0e982b3f1460a83e916713f161f583e5166d3efe121867c9f3b100429383a308692f5600f83928e3f0f9438f85a1133b1c0c37c83ce8e3f0f9483044d788aa1c7c26b4919860e0c2448c496592ca06bc0d587f492cb221c0d487f68207040c0b1496384020b7a41bc0e7207520be4b18837098620ba4b1c4b9096620b2489c309122524ee49d89630606267249ec965127a0c0c4d14aab97aa2aac7e28a75025e2a325e6c0e500f52e4600e803106e52e1e22c8fbe896302445c8445388a612c42394b5588aa043423947a384460234043808b011202445c38b55079205643d147ad8f5a2f327bbc3651da531e632686490f6d31d611c823717c52f26046808b1f392efe658813318a92d9e5e98b6902de31e25b2cf77177d2b665b28c7502de2f3a536c16f16cd29ae56c8bc894d329ac8528a69046a29b2852c23704722ae2851c0b501660c5a62cce2907012b6e3798c58956f1eec32887ea94d729ac55b823b15b53f1e1bb8ed707ed1f861b487e11e11397e30c8fc69b87022c0468e9c8e77142c72f466389be370a15ac2b50cc61cea3a8c5390ea21552850c6491331427e12081f4a13b0fc404e5051824200b41034043808641426fec0d91bf9)))) (q (q (ReplayFast.packedGroup 6 0x15fc07f810105a617fc01685810401161e2c085870bfd210683f83d28fab065c093861f1541161601682008aff00b40ff4247848e08f401681ff048e15fc59f825116620b3c1608b21165e210409c8f948aff091c11e802d1cd509362bf8584848f2ca41268b3104822cb40cb8027047a091c7b88a6100422fc4377cb25049f053459d424796520934598823d032e0c741278b3f048e2cac11e802d0ba208ba36ec41f0b4e3d7a342c39b0a3e100c069870b0e4a10bc1f18dab09a213e432ec18b030e06345908b23166205445418b2e89ef065c091449b80ba01ac28f840301a6065c39587010ec243047a283e3011a0cfc20d8dab09a2393c24283990936049c2b6801b08d2351a24dc05d0a3e034c0cb8e4f09120e260918b2084971a1424d8b3d03aa2cec28f8b3f03a22cac018801d04960e4c82e839b07762ccc53083891e7611846f784a11e890e262028427166e305486085a106662672125cb3f1656092c04180d30162106c1c48b370b6a168485c851f080a01741d789eb1c363ba44fc89fd13ca10d427b865c8d0b00c41cc907103c20e541fe8421166e2cfc59e86851652074459585a107760ed459d8a6116663d1c28f8333133a1d82342c421167a0ff41cd83bb076a2cec5308b331e8e147c199803b0ec21b5c381820d0df22c9c1e781cb0b422caa2e0c3b91d250a461488fc11f95131e0a68b2484af084482541698ac61a12022c52503022cd4200839b02d2158c2b28b29113e2cec59386dd008a16fc3ae41698a4a06040d184eb166a0cc4200839b01a6109c0cb83810dde38a437287050eba2cec29984870dba13e42e084d120a2131c3ea8b2302d212aa124cb33166a0cc42008063011a0e6c0698197083a430c59f90c5164a431c03280e51ee23974731825716522cac598856502fe316412450c7884e0f12862c42700e60f12861c41d084e065c12c8f71078943060698427166e30541ff842ea17f0ea42174e399c722ca413f8e03165938e6198840f073e158c1c08e2900c638e459680d1042e2c9c7a28e19058a2cc483b881704922caa71cc14d1c722c92828c0d300c601cc7778b2516660604715c39d1c551a162b288a91651065e3428b25032e2cc40ce90511641065e3428b2520a22c840cf819716791a16039868481a7034c06b8f94a17b3b3459950bb80762cca753c39d1d4d416e06a80d11f2b2c940398a609dc3060c5904db78af608026a1c13316412dae5958b27165a08d442949d5829e2cea342c68514c11a1e0cd863a830701cc0c14197967602b405f868514c201cc5928dbf026e053c00e8b21165e065c59482c503fd065e59d868514c201cc59281371642065c59180ad049a1a1a36ec48720b613f437286ee8d0f05345308db1166601ec1dd83c3166a2ce406b84c68d0b2cec7a2814d03222c92302c0d30cf908866df8a6083c3108c1cc41b981d239f20bec3ff06660f3a094c073164a035c1bc839b07822cec5998b6b008a3e742f28b2d025204dc590412980e62c946a182c5029e2cba022c0450662035c20080630e0a1c2c71490591f520e045908485090e158c59e88a9033e2cac04181c10496005434180ef02fa04a2039c0e30c0a2cd40dc8b3f00e639bc5964073967601cc2068401167a2ce41e18db880e7038c6d88b3300e62ca40dc8b3f1ca21b747d481e10de22c847038df505520882302c3bb1ae9111e76e8392844308840df81f3041232cc59642219cea2c9a0c1d0511649046617c816080232cfc2f2840501b2158c11e80c3090a0e2c1108b2100be06240058b2904b616045958f690e4617142e485a10c5e2cdc59e81831e75002e0c4805f0562002c37686850d4e00440fc400b8016003408c4221871a27520c1c38d044242ec59f84850ac6020c11e80af093a140426f8b211646017c0c18687165a36dc2238fe11672167c2f280d90c0936de2b184df16461a1c5968b3b010608f405783e31dc236dc59c4687847a095412b8b291662071c15886869dc3060c02f85e501b23b8426484328d0f07e43438f949dc3179477050bb967e02bc202840f0822102c59c8b35167a2cdc84b838b1bae14046db50b980ee298285bcf4514c1215e11a821710ad05f60be817f216b2c84859c2cf166142c607f9030a15f04cc856c121164142ae242849108613bce0c5818703022c845918ef3164942a65908139165d429e24e8b3ca14b0ee459c507f8b3e08ba828c13716753f460258b2704122f345964fc9877601ea7dfc3bb0af63cc41c94fa7803202340548b3700ee0f0c59c83bb0bbe2cd27b8c06501ca0312420c2c1059e21045904f39874e2cea796c1631645092604182490dd929de10d8a7716593a8e7138f389ce3054459d4c298646062459782c51641177e61480d7066a018c1ff808500ca3a8c5968e511ce21bec38286ed02fe06040be817b16622cf45908b230bbe3e7459d45df81120ffc2f28b3f1b92177c2cf83d309a23c0a751cea3167a3bbc7a38b3301ca035c1ff8dbf1676006c75487051c52414c82c848516423ca60cf81229d473bbc7a380d707fe149421787051c521b148294e719c52414c2428e7102fa05ec5908ead164539c67288063010a0ffc06b872b0e02035c1ff8b3b1d523d1c729c3c12071394611e823f048209145958b2920fe2cfa614c39d1666013461446f78412) (q (ReplayFast.packedGroup 6 0x158c2ee42278b3e151c1e981e1066a2cd208cc027004203440528b31059e2ca408080ff005e046459a87670776298459d8211165a2fc42634119804e065c06880a516620b3c5948119167e380c5968f71044d046601780fd01fe040406880270042065c06282cf1652255418680c7014a2cc40308b230102091c0bb85ff0bc218d459e81870d061bfc08c8b3703f3169c2c041778c660b441904119866a134c1e9859f0bb903460528b31059e2ca403080fd16460204123802701620ff4068811902ee07e459a82b3167e38bc212841f16722cf459b818709a60e147ae80a70e021b9429184350c8613ea159cb2b1c062cb43a7822794c2084c75b8b2e83f305dc1678b2901a2046459583fd01620294598806101fa2c8c04082470842106c2118b3d166e2cfc0c384d30d061bfc3ac8e0914c2084c1088b2f1d6e2cb20bbc2cf1652034408c8b2b01fa2c8c08081f9166a108420d8423167a13a459b8b3f030e134c2d08177116107e61138b39059e2ca4068811916560ff40528b3100c203f45918081048e065c0fc8b3f084a107c59e8b37030e134c05386810dca381c6ff82a9064218b473041f9838e0ff407e8b23048e006c01185650d5a1dd4379818703f22cf419a841d166d089e068811916560ff405880a516620b3c59480fd1646091c01384151c5e105c59a8b3f167a15940c3877481a3089c53080d1055f09fc596422781a62ce40398b2501aa38fc596411987fa029459882cf165203f459182470232061c0bd8b3d164a1094210841700e62cfc59a8b3914c215941c2865504262cbc161881682330ff405882cf1652018407e8b230102091c00d86810dda1a0c7038e290dfe046459f82270836104c59a8b390aca07e400980231c060a1459641f987fa02c41c0874b03f1089e07e8b230102091c1fe82cf1652018434186ff023200b40bb822e83f329841cd807682ef2cdc59f83fd0102091c03086830dfe1bb471486810e46167c783817709a62cf42108417166a2ce42b283350b8a0e0421583ce82ef0ff4017801b07a60f4419a833307c62cd459983b506e104661fe802d0846109420f8b35167a2cdc2698335108102961678b2900c203f45918081048e03bc0168185014a07e41138e1702320ff42118425083e1a0c59a8b3d166e1bfc2698d0b066a0be40d683d28233029408080ff12aa089c70b80a503f203f45918185059e2ca408080ff01de00bc016830d094205dc59b857f045e372c59584d1023105de01780a509420b4c59a81f901fa2c8c0408247030a0b3c594806101fe040418686830dfe089c36c8e1701de00b419a8437045e178c595862d0c620be46d283110bfe058418782b3055e14dc26a873f0d2a0ca40bb443780c2065c2cf83d309a216142ff85a9086d1616318849f0a35128605281f901fa2c8c0408247030a0b3c5948061005e03fc080830d0d061bfc1138e1701de00b459e8585166e134c68582f9165608bc2d4859f0bfe0f4c19a8b35094207822c2cb230afe160627183e08aff01842cf85ab086f1ad4595430d861a2cf42068409166a2cdc192c1e10dba40ea186c2d3166a0c342038b3685a712740f04227814a07e407e8b23030a0b3c59480610102040407f8247005e029c1698b3d044e10041ff8b35166e12742c19070844f00bc07f8101014a03f459181850102091c1678b2900c207e405380270042065c1fe80c505a62cf4354802d167239cc0738b2d14c208441138b35080e2cdc18685630d562cac2d5822e861b17742f085a70c6217fa169c403081a2cd4113c583214a3e7a0fcc021004e065c06380d3018a106459c40a581fa2c8c0c282cf1652091c0778021004e00b40cb8b3f03f2031c06980c51672105420b8413166a2cf459b85650c5e134c05287470dfa41ac3ab81ad8b3e08bc59540a581a62ce420b8b3d08262cdc26980a51c2e1b940af84fb0a3a06b46e98b2483f32cfc07e8b23030a0b3c59480610102091c11382d3014e1bb43728e2903f212141868b350aca25bc682838716660e6c0098765207201bc530430d890a03f45918185005e00840138197093a2cf459d862f0eaa35ac26884d316722cdc76b84371b5507e607e8b230102091c0c282cf1652018416986830dfe1a043918e07005e07e459e830d0aca2cd483883950b822cdc1da8b3909a62a6c599430d8c5e0b3c5948247005a065c835859f045e2cac3a082a9024d07e6169802f1d9e2cd47eb82cf1652159403080fd1646020412381850d02381c154874103f207dc59581bf1c062c9c7a78b2c85a703fc07e8411081e102c59e8b35166e376c8384227832e089c30f8621024d089e2b18b3f01fa2c8c0c28301059e2ca40308081020203fc12380ef005e006c01685ff0a8e14fc1178b2b038e0be416982270456168459b830d014e1dd470b816103da13445938dcb03be2cf431f862f12d50c3607f80fd005e0084013819707fa1044202840f07be2cf459c8b35086e376c74942d38102091c07786b91c3a385c33d8161081e102c2688b351bae2cda167c0fd1646020408080ff048e15fc15482d3059e0b142ff8b31165e06142c08b3500c616141268547167e39642078b2b05f221ec34086db061a0c8c1928b2d1b5e2c9243dce591656006c0108027032e031c06980c51b7e2ce42098a61166e29dc2d0887a8b03) (ReplayFast.packedGroup 6 0x3cca113c247084e089c15d80e7165e0acc5304227965e2cb420c819716760c3411380c501162cac1568b290aea17842ee8dbb061d0ab6597820f16760c3420c82ad05f20cac592807305b90ab659786ab1bfe158c15582ad0bc217745988b211b763b1c187cdc30b250be6107824120b60be2186d05b047a099412f826316622cac59482ab0646083c6ff82f98d4e1b0413b8235164e36f416ec15114c10b4e19b894685a3098c2ba8f92859f39c459742b382962c92123ce3f14c22cec65984c6844f019403390b683f300840cb8ea482d30cd420586e907021594594856320a6121403186e30d660214010819702d22cac3ab85a109a207e45968255040206f411582f9044337cc59141f98042065c82d872b03120e220b4c33508161ba40b48380835b107433141839df2395c1c341779d1a2cf20b0cb311e7a2caa051c0a300e102961088257014700140f940218042008e5908183216d008612380ef005e03f407f810116460204052802100462cfc12c826504be098c5968b3116562ca482d82f900c205dc0518b3505a62cf41928b371a16102470940a3814a008c59f82631652028c12f8b2b003602bc12c8b2d035a37fc1548197024e02940118b3f04c62ca412f8b2b048e006c0578259165a06b403080fd1646099459882f920b603fc0108081020203bc0168b6b03f2058470b80a7081a2cf40f6849f1d3107e600d80a5015e008c59f82631652096459681ad04be2cac05181c7048e07d46df8a6100c2416c01080fd1646020426881f90cce19ec203840106f62cdc59c82570a2a42ea0fcc4d1014a008c59f825904ca03f412f8b2316622cac17c801b015e2cb41318b29035a2dac0e382471b7e2984061802f005a387434e822b0b3e07b41f085530abe2cdc599833507920e8401d8356835b084411040a3814a008c59f82631652018407e8b2304ca2cc412f8b2b05f2071c12c8b2d20b600840618081048e03bc01786a50d4e387434686ed04560584203859f014505de0118b3f020203fc4aa402380460aba051c4d107c22cda011c0fd164602940118b2904c22cc412d8b2b05f2028c530802d01fe04040bb81ad165e0c8c43b41ad81fe040401682c50faa080a0bbc21b165e0b1410185791541028e05280af1d71008e05280af0036008c1088e0314c21d3459a4023a0b6008405280c301fa2c8c040802f01462cf4208802314c205dc59a81ad0ac60eec1c941ad82ee2cd482d80af0f220b745934177a0b615943c88cb5164d008e010806101fa2c8c04082470dda38a43408e07032e05dc59a8565004607dc00982a9070e12140934177804203f45918081048e0294061810101fe00bc08c839b0ecd046633c867d0ac600ec85e40a3805e028c202840f1672089c59a40a380c2416c01080a501fa2c8c040810101fe091c017801b0d021b0c70380a3166204645308073164a0c9c2f28e9516710466010806101fa2c8c04082470dda0294061802f02322cd479c8c6a823312741cc83910ac60e6c33c40a38186097459581c70046046459a4021814a030c05780fd1646040407f8247005e008401380a3030e05ec0c28b3d164a2cc46e4807317e2098459f8a61165a2ca41088119166a034679c8c56814b03f4591810101fe00bc06882b3166a02940c38b3d023312746e78398814b009c010819701a203140d68b25057605dc59f81b9165a101408c80c7014a2cc41678b2901fa2c8c04081f916b106b61598b3502ee2cfc01781ad0822101459e8b39044f12742e041ad81fa2c8c0bd81f902ee2cfc08c80270042065c06880c5018e0b3c59480610102091c01686810e46089c3ba81ad0b9507e61598b3503f22cdc06880fd1646020407f8247005e158c83883931bb60e6c76683b907762cec59e8b331672126c530422781fa2c8c0bd8081048e009c010819701a2031406382cf16520184341870b05662cd40fc8b3702ee2cfc07f802f0c5a089c2b185bf20e20e4c6ed839b07722cf43ae8b38844f0b3c59480fd1646020412380270042065c06880c5018e0464052822716610ace0bb8b3f0232009c010819701a2031406380a516620b3c59480fd1646091c2b2840f056507e60bb8b3f0232009c010819701a2031406380a516620b3c59480fd1646091c20581f9166a1594159c2b3164a05ec16842b3818e01cc15d838518ae29820fcc1f901a2040407f802f05660e6430c8dd4856707e43168177167e102c0138021032e034406280c7059e2ca403080fd1646020407f8247090a376c59e818709a6029c37284fe83f3065c0528b3103f2047419041f983f22cd40bb8b3f08160f1c08c80270042065c06880c5018e029459882cf165203f45918101048e00bc1cc85630566404459e41f982ee2cfc1678b290aca0c320bbc1f901a217840cb80ff02020294598830f02ee2cdc2b18583061a2cd20bbc5a702ee17fa187c1f901a20294598810101fe25547ff430d8232009c010819701a2031406380a516620b3c59480fd1646091c20382d102f62c9403982bb070a195453042d1810207dc83782a914390ace0408187044f07dc154832083f304640138021032e034406280c7014a2cc41678b2900c203f45918081020203fc123802f005a18b431986350bfe2cf40c381f9166e102426980a70d061b9437f84ff090a089c1178b2b0eea))) (q (q (ReplayFast.packedGroup 6 0x2cac1318b3f047a0abc82d804514c2074c1cd8077164e05a410d8b2f07720ef459a8b3b166638e416e41698736096c595808304c22cc41318b3f047a416c0228a6107720ef459a8b33081e0cc401d80710cfa19940c6818502fe1ba40b48b3d16462c941bf8b370a5612140d641c187722cd203bc08300ba00e410b8235038201c4332866b0d661b0c7998e4100ee09dc18285bd0e55074e0e8825b1656098c59f82af008a29840fd8b350af6392c76b837706862cdc2da85a1055a2edc67081d3059a42a2156cb2b008a2984593821706f507ee0e8825b1656020c1308b3104c62cfc11e82af20b60114530805d081e0af40fd8b3717460ce41f685150b3e41341b88a8500b21a0459386bb1e6507ee0e8825b1656098c59f85a1057a07ec06180b5055e01145308021058e0be459383fd05590be603481c900b2157c5db80330b320cf419d8617051617fa163c069008a2984010821704362c9c59781c9176e0b1c12542bd808a298459983a103f6074412d8b2b055e0af45db8857164d0af60228a6116660e8401d81fb03a2098c59f840f04b62cac0418261166208f415782bd042e086c59382dd165d0af682d804514c219f4614888083f707441318b3f081e096c06180b500d20abc82d804514c2158c2bc856f03f60be459b840b166600ec19883a1057a39a217ccb3f1656011453083c70b4216d415e889b07422ccc17c8b2706f708d443042f980b2157c0f642bd808a2984010821704362c9c597824b166638e459d424b852e3a8a0e8c069055e416c0228a6100ba065c0e88b391c3e2cdc04282bd166a092c2038335042e086c1138b27165e2cfc7b38e1918620b14122856316622c840c486ed1c523ce41c042bd83a22ce40348197082a0314015857b07723b5a125c1d1167201a4157804514c2065c1258b3d082e41540628b2b044e2cfc2d082bd07360ab45938f6717921e2a15ec04514c23ce43bf424b808a298479c8407010a074459c82af20b601145308227167e091417c865b0cfa158c01c837a83a30abc0228a61032e092c59a840103a2158c2ba85790ade2cfc12285e5001e099c10b821b164e2cbc13d8e1918620b142e485c516620af4590859f0c5e17fc0c48b3d0ec62cdc20e84dd0ab1099e0228a6104f200d401d803916662c9c2af8e7a801f1794200804514c20e9482d86650cda1ba4385800e83a3092c59a82af04ce011453081971ece2c9c01c821704f219ac3618659040207447c94077847e01da125c57b049615ec0cb84231f25109659882b1856242b2205c3bd07da11221fec0451e72298218fc817165d0bde15482b1086109e61d284f284931684213840b00760eac60a8fa30aa6165a0fcc3b516662cec1cd804514c2197424d40d3a14e2c8203bc23504f101ce03b8f3117a9011677080451c5a2ce2022c38700e62c940228181167a127459a85df063e2cda022c38700e62c940cb80d3165a3bbc0728fa703f20ff40228b3f167a107424e8b3b04921d146d98b2683f301cc5928b370bbe0bdc59a404589d6034c5968eef166601cc5928fa703f2109c0cb83fd167e01141dd8c6d067e2cec2998fbf0752225c7e88b28808b034c5968eef166603940398b25008a01ea1fec41f04b23dc21c3c02109ed0bde0698b2d01ca3f22069c0730042065c0698b3505ee2cbc4ea8b2485ef0eec03d84c1024201e40588499057e007c3b340d381a6394c59941f980e62c942938b3a81a70cc41ce84011ca2034c0318021032e048c242837f1c521bb40408f2c83df012c03c412988020e7473240a3966a02c459480a3164e07bc59f8bc314c204a403d40a38482018c06983fd18e22cfc20f8425166e2cf40428335070a028c3768e290d8a0dfa051c021032e06040c58b25164201cc0fc8a6120a61bc43798e070cda0c4405141ef84ce030c0cb86f70cae29820e8cb3f083e2cdc2128b3d070a0cd404281bd00c6034c1fe8021032e07bc0e481d1164e2cac11f823505f21a0437687e50d7638a4799837f0702168c855848f091a124439c8b2105ee42ca17ccef30316063485a424b849636da12ac19708420be412a83871f250be62108b2d086e0be41cc443796760ebc0698031065e0cdc19f8b33166e0ffc4548fdd16562cfc2f2871e870f00840cb80e9164a42bc0a58b2f058a350a1bdcf67164d0ca601c80c7029a01c4592821701d22cb2192c0211e8a05447028b2e8647090401081970cd21a9c0528f4506230aa4090430f866e416c21a85e5128e2cfa186c66d06ee41c42428685167a0be624e8f4485bb2cec122905b074e0b445948e0318ad0b465db82c51e890b261d383ad166a144459942b38a821582156c039048a416c62b80711652199403486b3032e09147998c5716564154594424786861582113c2b301ce29841238b2d044e0ab437742b39676089c1238b2d1daa298426382ad8832065c03980eb14c20ab410882d116510ab659d80eb20b6106415982c91656199435982dd1652098c15642c980e6298420c8021032e0be40388f45006a00ec01c868f02462ccc59382c9057e0ef42af8f0d1d3d0be61d683a716662cd42b98ecc85bb00840cb8e151bfe0aa43478b2105622cc41328e88856701cc53080eb0832022c12f8e7d1e89089e5978227078639c453042ad832e01a42ba90551ece17745958b270b3e) (ReplayFast.packedGroup 6 0x10bc21a830f1e8e17945998b37167e04542b9830c801f2cec0228a61000a03ac2634003965a00345948241008a29841088387090a000c33286e91c2a0ff4007807703ea004c1c1400f870e121400186650dd20ff4596800d165209040228a61042238540108197167210041bf8013062207ca001c021032e04840228a61165a00345948211070e121400280c7015602a401082a90c46000c59e849716760e9c1948071164e00ec0d681cd1d462cca001c241008a29841088005081a000c0c08b2505760e1413c80a5000e3b6c3564003800a031c0228a6100ba060c03b8b39074a3a3c0018278801b011453081970042048416282ce800b01145308f45000a0e1a005c337072100160028b31008a29841928b3a800b002c0028b3503120634069400b80162ce40518005166a01ac157800f165209040228a610422416c010819702b62cac0088b3300760eac08a867d0cca02140068e15166e07cc20d82a91e7a1092008c15b1656022c0058b390146001459a806b055e003c5948241008a2984108905b00ba065c19b81190dda021459b841b1e7a0314598825f02c2158c00886bf073637320b0c005166a021459b841b1d9904660ad8b2b0116002c59c8005166a01ac1578197023205841c98f3d018a0e44598825f0021058608c80a3000a2cd40228a61055e003c594821120b6106c59b808502c20e542b1817f16b22cc20b0c15b1656065c2428161166205dc3168f0482ef1214157800f1652090482d804514c201740518005166a106c59b80850d061c940058b3908422cf46b58b3a82c30abc0078b290482416c0228a6100ba028c0028b3508362cdc04286830e4a08442108b3d1eba1af40058b3908462cfc2f2862f064e13f4592851d1ba5056e0058b390146001459a82af001e2ca4120804514c2084482d805d032e020c0e387751ed21bb42b186bb0e4619a408a8b33066e04641bb8f9f07262cdc59f80c30b4217946fe822b0b8e0c1c7438b308233011453082af001e2ca41cd8322822b00ec1d584f28017089c0028b35082a01ac0228a61055e003c5948211032e05dc08c81791e7a2cac00586fb0d4e04546ff400b82ee001459a841502b6158c1c9832f00162cdc59f819700d604640bc8f3d165616840518753079d056e0058b37167e001459a8415032e01ac0bb811902f23cf459585a1001e2ca40e380a3055e09040228a610422008435586a51c3a1be4115844907c60f44268815b044104660058b37010a001459a8415014601ac157800f165209040228a610422416c0cb81190eea05fc0b04119855e003c594824120b6002c59b8085008a29840518005166a105410881190ac60b2459d417f81460abc0078b2904820114530821120b600840cb81f705520ac20bccb31031a05fc59e8db9164905de00281c08017001459a8177000a2cd42b183b902f22cc40028b351b9a028c157905b001e2ca4120848500162c8459d8499067e10543b381ad808a2984010819702a2048415f8b2e82f3001459a841500d6011453082af001e2ca410881971e7a2cac1dc83770ac6102c3558b331c2a00ec3328257075a2cea0bbc3b906ed028e0228a6101463d120b4c5731ea1028e0028b350042065c091849d167a100c20880a3167104561548021032e045485640d18826102a03bc565014500160028b3900ee028e1138b3e80ef011453082af001e2ca4120821120b60342002c379055e003c5948241008a2984108905b032e2f0c05183a508022cfc32a856300ee2cac045825f018a019c59081690ed20174376867d1d1e1a9c002811703e505a60c48177166101de0078b29008a298415782110482100482d83a50caa158c5e18b3f06f2028c0e38077166209940b4817716423b1c044808d16462cdc0c38335167a18d47ff83230b3e1adc37d822b02b60f4a0bbc18b02ed05a60078b29038e020c200804514c20e9415782410422416c02e8021032e1bb474786a7090a07cc08b838880ef003c59481c7010610040228a61074a0abc120821120b60174010819700ee1bb474786a7090a0bdc0f940778802011453083a5055e003c5948241042200840cb8189164201dc0f986ad1c2a199412b80070246121476d407783122c840078b2905520aac18f400f855e416c0228a6100ba008403481d1016a08f4131825b04c22cfc5958b31010605a459c84050bca074c59a83a500ee2c9c0e4827b035a158c2bc800f0b92171410d862f0b422cbc59e8b37049605e47158b32835b011453082af20b6074411e8263167e096c5958261166205a459c81d3166a0e9403b8b27035a020c05a802105f22edc599803b03f2086c1688b2e83f3011453083a5080a416c0fd41d3835a05a459c81d104b62cac1318b3f01860114530905d0af62ccc1bb8249166d06b60e88263167e0abc0b48b3904b62cac0418261166208f405a905b008a29841cd8077164e06b40fc81d3166907e61cd840520b60114530800f0ac62edc0fc81fb84f219f43358c290d8635ca0fcc1c900d201145308021006a00ec0198b3306b639ea007c00f04cd06b60228a61055e416c0e8823d04c62cfc12d8b2b04c22cc41cd8077164e07240b48b39010602d4034802104362cbc0e98b35035a0b1c2bc824a83a70114530857b03f2095459e41ad808a05a41bc83c482d307441308b3104b6)) (q (ReplayFast.packedGroup 6 0x1a4032821704122b5a304c63318c9159e15a86510f19114615a864d200e0ad43238dbb056a19443f642b588a21e9c15a877d0ace0ba43ce456795ee29e42cd420f841e2ae2228c4510ace1ee2228c0bb01560a143be84510f621ecc15a8af70b221e743d781f11abe07743048dbb0f79159e32487b288a31a543d942b58f661df415a86490f710ad615a86810f7a11442b387ab0a0a3d0a2b3c2e10f4e163c3d880bb01560a14034806700ca0bcc3ce811703e2311461e87c705461a7c54842b585c21e9c32487b90efa0ad42c887ae856b1a743d8853909d619243dc8f430f561a043de8fb50b6e395418082e105e61e7408b856703e20ad234ec2e10f4e1a56324858f0f711a4e2a385cd1e3d1a3610b8ad68d0b18cc63146818c861eca33cc5ad0b66097c8424453821a114a335c3e70e9106860d08f91063119963328b6482df19ac0b7816d17b919ae001816b16e5199656c817102d62d42190c6370641198e33189850c92261a331c64d0ca227fa317c62f03dd107626e841d2069197e63c8ab6863b02cc18e45c9922209bc4e445a1886a1c2420282450bca17221c4c5a1071119761378275121d196e1ff83e7085e38ec04b465984ea09cc3f944d7933227044d2898d104e04341e484d68caf0c2c4ad465582562fea319c633092212246c046339b06122c6c545f3a04a3f747cc424b9692092c2f98b4a8c5f012c6df80af1ece163473d45f387d631ba2f1c6390a35177e462886504e6223a21ac4050bca10d22edc0f51c6a048a2ccced1018616622eac4ad094d173e29a81950a5912862a084a10599172e23c8dc6802318ec29780110a59171e1608f988b8b1714576812f14fd1716096813917f916f65da8c55028a2a5a2dac41f208d01ce1dd8fbf0af600c403980af0401126e0458ae481030204711444d815a0304226441b8936106c40d45a989de13b44f044b5896a37122d1cc750005020e041823f0dd91666076844c8b2712147ec84b713dd161647b864f11f1160e7ec89df099228ca243c4870912317a2c0c3f70fa20fca2bfc5310afb02c406081b28af30c4c7f3455984ce1622291d0910bf23c22287c3610b3513fe71683fa89fb06ac25f8de689f7109463e83e889ef186c19b83f9072513ce489896089e3186c282863b178a13a60c9822089ab29fc09d8bb489972eac0a19080898f105418d44c18a0a02f225aca2f096912b62978191017912862e78ef4864b056422a82618daa0bf2052c0a504c20c9224dc80f0837106c415830b1021123e52489a8817b2dbc05e448d8ada3b3221bc5050c6e18ec76f8011178910c63288972884b0c0c17e441b860e0c0c40a440b8a162c6430d863b0836188c230850b0e762c6431d840b0626138420f8ef10b4e12b42be85dc884718ec20dc1990441103e5fe8cb102563152206c56f05b5102e230850b1632186c31d8fab08130664081440791ba246a1fec0e301450fe62868f40802303ac00841fb81ea07ea1f6c0d71f390fa61718bd887a7065476243d1880a39b21e3c40714cd0e261f2817c870f10047534385806e31fa1c1c45920810e06070909c86f700ac52f4293852640ca1a6c131206d0d0e2a18fcc867b27644f484f113c50ca602a8dec864f097c2d58efc864b17d45b8418d831a18bc7bd40a3814625141d383a3073e2c1a051c0a3064a0eb41d48b0e864b363c1d78b048147028c6c84323887a0d841f942e584c2081215cc2e506060ae218fc10d17bd0ade30682b6862307f40ed42b985120ae2187d0791d4211f2186c5390acd004620c8010860b12ec80640a38146366217ccb6f089214b217bc36d06e6014c1fb42dd977e2bb2168c2091c910b3e2e68ef4809f0f6457984690226015c0278f84859b16cc2d6825f0bc10b264e78fef13a212e4508408f811e2d045a142c7895203d480a42bd993a30fc0998aca82e705640d4830302e61a4c17e42bb939a274c1a68a04856304cc09b8a6e855f18d463d42ad8aea4192155c6190a0e09ee2ea863682b710740ad424b9692319a0ecc24b03b2228a047c08f168230cc11d8c4884cf3b741c8425b803a00b4089425784c23ac212ac0af1d6907660ec824b06962262127c0571d3d092e44981d884930fac1f48d848457037404f42278c3218ea110ce670c7507ee8338e450a1e04820fcc303061626220fbc41307b907d62048f3e83e703047b141d381f63cba0e8c5a50da60bea0e4c0f71be5071e07b818f1be5070676e8394835b40b42ff4197922e24920c1c031045a08cc12f85da82ff2b746a283ab1a8105e60bc817f1552083464d417f842e08245534179992e2a941088c9482ef00b400d81ec82c317e40f5836b0ac1056e19c83e08233197c08c84c50996284208cc65f023228ca0a4c43d07f5046632f84bf1429034e5ff802301a62ecc0a38a9481a704ec0988a7c814b17d42fe82d8814725141d58b10800b01a40024085953e254a03bc459212101ae0d48273195232bc2d08ca0808b0fe4070809a807717ec2f982d680471e1409e815102910086201818d0e5500461328f54801f035c765400d8bb2178420f85b2800b072475140038046001400180e9164a01141278a6080072cec0228a6100060ebc0078b3880070e1c0018b35093a2cf459d804514c22cb40068b290422001406383230e0a003c59c84030a3e) (ReplayFast.packedGroup 6 0x13de27b900e81af035c3cb479181ae1e4239ec5f70e79172e0cc816486770cec2e543f98c360fe21e9c0eb07a50b4612082d0801f0604007479788023aa23c8c18121191e3641281af107d15662fa85588f17386c7b047859b2635642f28d968e7b17f439e90688e6f186439b42e78c920b9a1b7c5ff1c4e11e41b746d18dea11ea1c1c4591e1a0e0c08786d08e6f1b6439b44638bd63d8218ec0b50639108e22d8503084641a21c6c02f071a118a274c4e90c751bd61b383590e1a1bd23bec47b09061174386430585d60c123bac28921310e2e1c58ede860b0bb418242eb824a419c22f847c85cf0b9c44682eb125d1da625d84c514251d9630c85ee871710ec1c587639d863bfc70d438b88860e2c76185051c3638bc255475d98aa04ec576419d833a18ea3acc8d512391d5e5e0895714da31da3aac02f08c7118c80a45a18bfa0a3c80a441181b216820c6c41103191d4e02a80328e9b02443a6473d8a061d4a17dc6cf0e7a0bea3a9c4090c751d3e1ae828d0e191d3608680028e971934446474788ca11d231bc647136907860f08ecf0c6d1d16326895a8e83413474e85d107b91cfe07c811289af192432684d68e771fd443b81591109098e30e82250c72098c16f450d86ba1432390ce3d0a6a110c6e8444b815e030c225450d8a7e0dac39044b58a8612d218ac61d062a143239cc031003e07b239bc4370bfd145e05680b10a2d146605685188e47116c2ff4721886e1b0a38fc17708d50dee00f837a8a9317e42a4847d0e1b0444386471d9c9a11f238bc41504cd1c4628280108e1b043c01947098c9219344da4293852640aa320c4630da1129619e84ef09ea276a1bbc4ab094a0e341bb44f3834a19020fcc4f3124213cc0fc894c89e713cc1818913126d1bfe6318aff026632ea192c3251de9136e144822309b51bde0eb82328de33b743b344db8792115c0ac8f6509b50986047813b14d108965ed8638834b1bdc4bf881d034a198c14389210b2e08944a687a90bd61bc41a9897912f613ac22b860f02b209846f283010a761a242e689828dfb116436846f7844a198c0d286f10bd60a1c32887c912be20cc49a89dd13ce0d4c144830308ae056427587208deb10dc23e4011802218da378c45b1e2e41a42818f6a8a6341ec298456b8aea15ac7c7463d8c7a064c54546ef8322049a376ccc11f86331a286c5090c7509ee30d850d04f51b968448cac86a718440088fb4844b08941a946dd8b9a369a36dc27d05bd15662fc85fd0ab1126e0ef8f6d04de367a00bc0170935004600b80108653005c19441d3802e074a36cc01715d51b4600b8ffa835b005c0d646cd802e3a8a362c01715111b0e00b8d468d7f005c78046bd802e3e92350c0171f191a5e00b902c8cdf005c7fe4633802e408a2f6c01715dd0dee00b837a8aaf005c7a944e5802e3cf226cc0171ded11d600b8da8818b005c0624467802e368a019c017006510de00b8da0884b005c30884368797140c834846709c90c966e68588834b06941a98225034b198c31981a485870b0c8314105820a139217fc5ed20150bf60ac84fa85e3151c77541d182b22d5438882fc834b1b0c2ce86bd0d8a115435f82ff130a23c4143893505120c0c0e889fb10660564192842509d61b4484789f70a7206920e8c303051214ec11182f103a2194c36885b713da1cfc70d860f13b90bfe22a83cb0ca2089446f881d02b20bfc4c1847506021a2472a8ec30b9a13ac4bc89810c1e1a8223ac01702b21ea422a861104c213ac0088fb485ff0a2429d82231ede0bfc2db86d11c361cfc307897887971944143892086a7261432989ec844b193c36c41a780a630720d2c60d0e7d05d622a810d08ea0d4c0ac853b1bd2379c389870d0e2e069c0d287310e6e1c7436686970aae136c26c817503be0f2c275866f044a0bea36cc65112f91b5601686f48da717d481a841d1d791b164f3865112f51b0e4e9865112ed1afe4f9865112fd1af64af865112991ace0508f8300a20aca34ac54f0bfd18ce30885ee8a9f005c2a745ef802e140c64380110b27140c31b45838b26160a2d2c5030a5d159e28584a685f718641138637060216dc17d85ef0b49132e2e68f9088a3063c0d942b581ea048a13ed0b1024502ee198835480d30cc4824406795aa2b141048ae680cb2b0c66a8d07042e2b4a02dc3bd0a59005e22880bb00ce019400b805b05461a8c6d784cb00ce01945748ff317f5016e00b856700ca01a4563863300b62ba2034c0690ace084402d86b280d3005c2b380bb00d21f4c66b8daf0c66342200bc27d002e0ad41508450856b159c05d806700ca1f1c34a8daf056a1ae61048c528d2b051c09d820d1759005e13e84510176019c1518daf002e0ad40a3813b17610ad60338065185d005e2288567002e0a8c3e382b504ea1a543f4858f05e61e8234ac2b50ace09d425d84c50fae3c343e744cb8ace0ad413782750f2d09f6228806700ca09f415184cb0d2909f602d856700d2019c03280b982f242240a68137187602ae1048a90802f159c22882e1056a02ec055806700ca09f400b826f211202e435acaa9184e04ec65646b38ace01a4359813b19d6083468446b380d2019c61a86ab841a30f2354ca6916fa04ec047469f89a20f72240c5fd09011a7608b8c2c8d2b019c0328bab0d032a340988a748c67))))) (q (q (q (ReplayFast.packedGroup 6 0x194452a47a58cde0fda399c4611f551c663f18560886310c44ae45b3938e213c80d81a90b651c5639987150ca21e9438c463d87c2372c2bf45dd9e3a0d7c25d81488b4b270c4268971148a40fc51445038afa09542ee863c831f17bc28185a50bea02f40c784e28f4b20a4086899a83a3234c46d880d11f623b4481830303a11e8e81e85dc8ea31d44296479b8f3619443298a4c8f3726ac32789b48ee71f9c3b987a50f361f2c3d187dc89b7136c328863a8dcb28dc37284b314411e8624183bd0fd202a440d45318a623d82141c4650f4101ae05480b5050601aa3b1cb5d178e000a38cc9a10e32266a3a6c6a3175629d41a687b889b723b44148931131e26844ae89a709b6270a343c8ed1052263c3a6899a8c7f19444de463b94b6283c4a48a3f121e213c52384db12e5189e75f86268b63369c7008638844b0c5c112406b816a02dc3b987bb0f361f9c3f585dd00d514c63b18ec30a0a030473c419b9fae049c0c8853082cb05940c7819b0a6116be1168de1017e030c2e985e30c7d05ce4278973138e25240b98a468a9b09742d785b10a9a0f72313ce050c750b0e16186268b5b05940cc8686882f243c32888ec83a700cc0e980f5094d0f6e1ed85d10b5904b66ca8bd3155204b461342799056401420b881a807300e413c483f8b462f823f1ce270fc519e62fe85f70cf20ce439e83dd21060304110482b85f2030405e46318c6223fc2d644c1862a13023a8d00510351d160d7882a85ff192432685e905fe1c221c5c38b07e5115632686490f4e26344d2899913760a2422a83510ea1142e324874488a7173430c84cb04ae18e20cec50b0c36114c0ce8220905706a44034815902a246449347ed8fda20ac0d7884490571fb44144309860e0c2448f4817902e053409b8a96902f2ab409d8c2a8ed31da480d42078186081a047c08f025a29a2372ca21148625a4424903f136d0ac61588d2f04761b92224c4491035198609f8c06867b1984537414b867a205a0a2c14514fe052c5eb4145828a050455648258d9a0a9a187c191061d103e2218534825f103c0978141026a2ed2097cbd7025e30aa40dc5cf036614d240bcc09197a04fc58047d79036205c3eb481b9aee2be41d38d7a86bb0dac1ae4817875a0e7c57d45c59f5a17146bc83a31aed17161cf83a91afd16f62e285bc87af34f467782391731060e2a6818307ad20564b389b30606250a408c0af016217820cbc93d032e0c2c48b89508b7716ec51184af147216fc51e480f901e0e8c1d78b14901f2c6c1d38d9a8c6f190c31b475d927604f64a783070612245209cc139027a1d723f6c1ab035226c23f4c4370da11f963288647140111de4998643125d054620d8407145a11dc52e413998c62bfc09c8d68827b04f40a88a968fc3361c57f83a51b011d3e2fe874f08f50b7616e87e1029604d454b47e1985604e455647d795fe0e846c047d58aea16ba3e9c61b0ba23fd23e8c4fd12011f3e116800c8b6728ac4278a471bce25ca1ebc3d70b651f262b98fb48f8f0a7476e46618cc22e9a20bc41708910f261e488c28f7b187c6ea82c68b5301642d447479f563fa43a346418a8e19023dcca8d14e205c453146419726190401947b7982a3f1460647b3805e0dca214c7b3085210b445247b3917210ac450467595d235741d28d5a83cf00fc11d80930cea079a158cb4f05622dd23d8c2c3020d19861d783a51749181e83b82ad2099160e3308582889f181c22746619fb21982302c6051a2e04ec61f460582a204e462240c98c0a19f40648b96801b00342d7475784be08b2346c1f10ead14a63468529158e0844675468d9a121a3466b47a9958e33ec1d28cf88f3b1e7456a83a315a11e761d383af1a511dd656b8d2b074a34b22d4cff906e51296017801f0225086e462864f117506d670781b48427086c10c8213199d0cf6252833d0b5227c2303c9f90c0d1d7e20b852e8e1f108400546c381222d1218dc31b04cd198626484b91465170e7958f511f6916ee2dd8a250b8612bc51d464ba0c6189e7eb863a8793229c1e488b48b27164c6b64477821a0d3c23b8f888c0f3bb4500459395ea0e846b7444f93ea27f220fc61d0bdd0f2e3f0809b86d233647cb8051013602c407083e1089d041618a861d0a06164c082841f07be0f2c01781628acf18742c944c59e6e1b6436144bb9bf6026c220853489031204153445388c2186c2b3438ba0e20f12182c3691e2905ae1af879c82a7054c0b5864d098a42820b5c64d02d50bb64c28643131105ae0a984bb0c4a1924231899e82a73d6c3d3864902a505560d588e682a719341c5860705da189c3af86610eb61c3c3678625104e23ac32589af02a626644e5845316aa267c4d2861b0bdd054e44682ed0c4a0bd4182898500de1ea44cf811702a605540b5877512b50c167bb83048f5f06a43cb47ab84de23f2279c27111c50e2e384864d0c921eac30382ed0c4e1d6c3978a170e1e26643db88271f12114c279899f07163d323d5c6490c0e0bb4313875b0e5e3e1c1a4864d1da6189417a8305860a267a17fc99905fe26321aec35d0d2d1ea67868f8b15e91e9e3268649125d1e866f18faa88c7118c4e545a18bee16823cec43d08f60fcc1a2852c8f2f209c0d788428f1b1e340d48f7513550d061a0847a896b14fc25a47118c361c4221ac0d90869) (q (ReplayFast.packedGroup 6 0x34c0c1805100ea0664017816100463c2c17081f7020905867b08051004617e4017861d0516120c0b0829f00b239ec1494161890600bc02885f90046060c03a828b062216741b387a080473d84017805100ea17e420f8161043607dc7d7802f083e05940c1805100ea0664017861d0bf20c5413e841f051605ac17082930c5e008a10dc02f0c3a0a2c2c687191bbe15820b0c0750556014422e845f1e1e058423a80a90891058610d805102c23c3c22f802f083e01d40c181990bf20a2c0ed83110e6e088e3e1877283b709fc0a4cb7d0291066e0ed843680eb01d47b040d38e721c7a03ac595005e187402885f9062a09f420f81830516088c03a8faf01a6098c189859b03ee0424233819b0a0614ca069c6d31d3901d60288223005e09fc30e85f9062a09f420f85ad03060a2c78585611c4e01d43a0826301a60b040fb852884473c3c2cd4199899610747bf416b8f26135c804875b09d6142c7ad822305f5042663c8772814b07a414f85f905160a4c0528200820b041408482ff0dca14ec2d24149a012105a028c02f02d60c9414d828b0c3a17fc2a38e5f1e6e05247b0841f062a15e415583e103da006402880590f750526017828b0536397c192847d02d6060c0cc814904fe0464706835b0b390666017828b049a0bc20a4c02f083e0a2c30e85ff0536151c19282ab0af20c547858f3702d625542ce8199087a052440d8363015217b21adc3c109fd046608c81b70a5225941918c99194608d465643259ec200bc0b5829b064a0c540bb8123051618742ff829f08190c967b0802f08fa3c2c170828b0c3a17fc14d854702d614dc0c1841f03ee04220a4c43d07e6052431e84d91e41042630e85ad05fe16cc3728a190b4a0d6c38a85551ee6202408488fa864721543268864860b02b46c442f1805e171c78542cf88963b4214dc16b0b2909361268fdc82d73d84017828b0c3a17fc2a28f3508fa05ac7ee90250c7105ae2ae816a84bb35d4115ce2d0a69086e1158b630a6905ae0b5802e80eb01346e0807481a7034c1ad416b8a86107c2a08315017a372c76784eb0ab6166c3ee83231c5a2d8c0b581f7a03219443b4416b84fe135c294816a833713ac26b8164833318e42d687b08307060c017861d0b61060e62d802f0c3a0a2c0c185f90332072c6ee8de1017e1b6a0ccc02f030606640cd859509961374167419b805e060c2fc8c5b0c3a16bc016803108d6120c017861d0b2a173417883b50649066601781830c3a06642f78f60833317e4017861d051616bc01687191e1e3c2436982cf0b35060e30e907d210a174c7cc41758f062b441048ae282e719744e3865d02e905ae13f83c910ca1ff445385df0961042e2e985d10189005608580148123024418641538c1a07c48228f6c81233c8c7b6402f82e600bc04889c709e22942048c02f012205ac0a9417382e63d820bac27111d905ce3248651111e05d4017861b033216b42d8827f11da09c40b94175812200bc0b5c5cd0f15056632988b881a719243a54091805e14c47b0802f033202440cd802f0332186c2d68e1b20ca09fc0c180d304e207dc328895d126220a44d381f102b2322a048c02f033217ac28580910bd205ac22a8708812300bc285861b033216b470d90650c921d2c0b586b3201219343d389bb134a209c048898c82d7186c28284e91efa166a084c471021a11cc389873116da077c3cc890302ea236a017cf61021205ac0174173905225744e1829b134d05ae12e81530ec904267b0802f0c32086c18281090846136c0b5859c82130c1410d802f0c3216c421185ad06b609fc17a8873021210c432888ed138609c41118d32821318ec0b9810905110d6e13f8865118621fc3fe85df116a0a6e1118159191d086e017825d060a086c30c85cd0536151c229827f0b1216741da83bb1e3642542d781cb05ea21cc55d430582a600bc2e686190a8e114c2c4829b060a16741da83bb0906419c17a81b701090c160a9825d899614242e68fed062e097484b429b9e0e0bc42c68dcc83ef18fc52b410788ce14d2017c595005e041c14d81f685130c141e541f78bf607462878560820f3d84083829b005d041e01781f70e7a074408341f78bf619e415941d1851a17f40e881530ee61b442cd41d19b860d74159402f9ec200bc2ca40d383a223b2017c02f01a60a9429181f7031e041a0fbc50f0565034e0fb818f01a507de0c7802f054a1504159833b0b3617fc1ad83bd0c6214b20f5ce3d081e36fa0e8c8d3121a236c40682fd1205066e52389c7118a295c4b9894905fa213a0c1c651111d034e0a984da805f3d84069818f005d034e00c80a901663b240d98dbf05ea2aaa048c1f102b202445a9409b82b2307a017cf6105ea0a9c04d873919b2041c04d82f5054e1ce401781250a86060c1ed8f191f3641c42cd80d31b7a1f720b2c6870ca216ca069c2f501a5026e0fb809b020f054c80085b31f7a19440e88931137a25744e1888f0c020a240f8853c813707dc17a82a70b2a07a40f5847501363c3c21b819b02ca041a3f1c5410b2907de2ca82f5054e3c64838855f0b3607dc3eec3c50f97415c40d41f7887a07da3ddc66f07e91bf608886fc83333b0c66e81991c411d9630c876503a3192c2d885ad0b6607443dd843083a323d40e847bb8ca220a449889a1134e270c0ac8c208f73) (ReplayFast.packedGroup 6 0x5940db82c90a52259465d8bdf083604343ae4165852a15042ff81e7062a059416685150b9e0bfc29641e786ca20ac20e822282cf40e41ae836b06d20dbc7c1816682c307042af81c1013640e480782a105ea079c13f822504f20e042ec85530c52405c1bd83e307e614a41be8cfd1a6235840b08ba887e7417c102825501410df619d88c086f709fc7ef8203046614a45be886284f30c6413c87e108361d643ae8197021a3a1213cc5d9101e16ec4eb422586321764227822483cf40e41b583691f06157c0b3cf1704fe154c23e8279086e117c0db81bd024a059c0f342c380ae18a42ad873e844b07e46c68c0b028e2c0a0e0c29f0542026c1598483063209fc0e08e2d17a208943eb841b0eb21d740cb837d021a130c60942258bb20c6422781f91b1a35546058cf71afa2c0c23782171129070617a827f063218a415982950ac207042fc86f7044a0b0c05185c50592383417ecb7d11950b0e296853510363cac1fe42258bb20c6422781f9202e363204dc2a1013502ae0bc806f026e30ec055908881f3053409b8c3b211208ec531409b81360bd430882c3053e184415980f909060f6c0f2c07b015e02b411240f989060794057825500f6028204dc2f50c22156c2af809b0532015c1b780f90a46044a04dc2f50c220b0c04d412d82ea3392050c6a313222eac41781a90d01026e09680a10c22157c2f785ad20720b942e185530a6a09542e781a7062e026a0f2c61106f6089204dc27f03ca0c4c17e8921129a25ec809881d130207c404d42fd8ca220cc4fb893512be0bf44f343138a5201bc3ce86b906250cf613a87aa862729ec098908683cb09fc03a81e50972220c32888ac83cb1dd433a87a9067a1f84120823b007e07940e2c8550606214a050c55f0ab640e430881b701420b2435140a1836e09fc81c855306ba0dac1b487230bfe028421b85ad07e904b62af9039069218442a983f30bde16b41c0840d025a070e1e98010825b09fc351812d03ce26445d5879f0f1219640e281c31066212c41e8313107110361f983810c22157c2f785ad2072154c1b5847d06a610dc13f83d307eb06f40f3c6a3025a2eac3cf878903ce000c0988a6287e7157c81c84450a460f6e16483d9836e1a8a172c2e520ca1a221eac1ab035225f21bdc0c10a120dea012c0250b250f2e40f865110690f266dd8022873b0e741378dea873b217c13988bc843308640824045808a11121bdc7a31f6905be3b18a6b073a05bc641816f16c22f2a1b2c54106ca0aca17fd00505fd00362a0800c847308e469c43678a8e316c3ea43659fbe1f3a084c109111d0d8e2a9859486c3043c37e435b8676231c1a2c64711190cee321865111210c963238a3484330b847e742159172194444342138ca6193c446420f8006168c11d8bf28417082c109820f1569082e10a820b04322b2218ac0b107aa10e42c04313895e17c2188c1131e150bfe712858085f7039c1fd403b863a15bc01d4265818609941c8858885e301341b942db877a11ea14dc6e31cb50a4e0d588208513173470d41538a72054a131c28b0b410946310856a831b09440c6424d8a961522111c0c30941086e56d837e83ef077c33241eb819e196a0edc75f0a6907460618df083371e0c0ba8ac0833307f416f4183832e07e41be875882e7119430d901f1f5505ae6768d0d041234fa0b2c3d915460b3440884190b0105860df81e28293189408241199a6a33b2084c6471191041601189ca81f705cc2ef4051810e14a402840759102194444e405196fa1dda017ce0d1c5a0fd2011c02f004613047b0404f833617fa011cf6101f6013c01780230aea159a011c023005e0a2c30e8051009e03ec252807481f73d8401780fb004501d66e38aa0809f008c152802f0046014412d85f3005e09fc03a802300a2096c027823301f604642ca8e0d1f160d8427f404f80ea00bc0118051094a1874145804f1b8e1f8c2ff40fb8c3a0a2c18a82b505420b6a03ac02f0046014412d85f30046424c01780510c3a0a2c03a80fb01ea0b7c83e827f03ee0522069c5af046501d6011802f05161874150902a80a33d84011811100ea01442ee859c80a300bc20f80230516187418a810f024601441bd807501a60cec2fc811100d602f42ce82a1052615ec3ee852b0109034e088810f08f617b41b880a9077a206a03ac02f0516008c028837b083e04440878f350676029403a84bb1f2d01d60119093005e1874087828b00a20dec20f8f35067602942d8853f0b1a0a9418881db04461c32028c0510b2901ae0f58f8a80a3014403a909080a300bc30e8315017a141c1458a1b0046043c091841f02220144069833b08ba107405285b104c60c4c05e859b0fba14ac2338c7900d5034e2ff847b0a821afc1b2822280a3008c849802f0c3a0c5405e85070516286c0878123083e044402885f90676117405285b104c60c4c06982a31bee0a4a069c27f16fa166c80487dd0ee6119a052cdc308ea0aca028c02f0c3a0a2c2ff854102121afa011cf61004601442fc8183005e107c18a80bd0a0e029484a8579068a034c0288023005e107c18a80bd0a0e060c2fc80a5212a15e41a281051e3a1672082c28901a7034c013802b08d5034e33787a509b214d2052c02300a2165403ac02f0c3a17e418a827d014a0742011cf6102c2008c028802f083e))) (q (ReplayFast.packedGroup 6 0x1a9c33886c1006a2e840a1800281270a7c09a402f9c5a394c09a8e0d1f160eec01782a3045500be7c583bb1c5a394c00a814105523834017824104121f6435286ad0d4e19c437986c1006a2e845cd8b9f17322d1c2008fa9090a176a01ac0d50476024c0d48276805f0eec1cd8e2d1ca600540a08135005e3834094814f049a09741f5803484bb34846c382c5026e3182126cd7b1a3a04dc1628c5c806b00fc3ef8677006a1c2c06b8d7a829f053c5a341299a3e3604162813718bd00d633986e71c520cc409483570ac60d8a00ace53049a38c40728dd900f636fc00a83c31b0e050c602401584ba04d40a08227058a092c0ba81bf00c200d470683bb002a000c6018779180d00562138143174201fc1f580150ce6032a12ecd7b02863002126ce0d171635246a8814317ea3e2c6e880e71a9e1de41dd8d4a829f0b145c04141826a00bc17a4135805e04d410c82e710e504d67068d69028604dc5fe8c551f161d0c073814e805f383401781350282039c6b4814317fa3e2c0a7ce53077609320a0c02f026a36fc0248bfd028635a209ac14f028204d46df8049180d04d60568219026a053c0a08c631c16301a126cd69172a359c6b187791ac9092e691814317d909260df82d10412427a115ccf319e22de4677877919e907e625484ab08c2145a017c02f034608aa0baccf502862f9200ac6e71af617146c080bb06620052017c1a304ba05d41798227190209347068b5b0c52049c716802f1b7e006c75f86270a42208c423402f849a09242c883bb0eaa0f04131820b1c5a089c70680ad024200b423285ff0aa2190c42386890b4e00bc1e581f90f6e050c6bd417584ba0bcc4b282a3049638347c590751ba238c405780e7040a0eec1e081751aa233d41048d2282eb04dc0ba812d04123102125c2a304ba0bcc4b280b320ce382c30a905f1c8e092c0a68175159a082456f425d85e6184c2c5858f003209240598ec9049a0a643de8e0b06c2126424b844d049e028c290825787aa20c2126c2610286053453f424b9aa2348c1088afe849301ec03c8f8b015a006c0908227844e04ac09b8c06844f2ed40a18c6284171e5c0d587af135d07de1058aba82df07dc41340458046162c113840b02de01146dd416f8c2216b413d858f034a3834716807900f640e41fd801b003e02b40d080e307ba0484344857302de0f2c3db824b026204ac37642278046163c0cec0191b75011614a80230b1618442c78019034a3c34278827b033a06dc0a88ec90c4e00b400d8165172619042b68347008a028a112c2f31e1507e61248b9d173d07161c985770ece125413341c3892a1d9a0d0c0af015a0c5a0bac1370286053461b8be520ea2af2066c4b50ac1020e0668082824f0494093801b20c102e605c81a1038608240ba848b1521070e560848b151d06863c1821704221f6a0c9c193032a39520b3cdd310223aec2f04161828e311c09d8bae82a31a8c5d58151069a29ca0a8cbab210229d20a5c14b04ea09c4470414b91f209bc4cc412d825a31346278b450ef2312a096c137013903e676e81e0817304b42458c350d562a4a059c8170dfd02ae2438608813f0f142968421143502766558b69194a1de4653409b817214a200cc29f0031021e028885b110609cc4564051867a13cc4cf4019852a0bd402882ad0032294c34482571f69006617a80190c2601442b785ff05420d9c156907704fe162c07c825d0136120c043868904ae3e42043cf170ea20e04043831902ce0bf40e0409b813617bc34486d51f65026e043831902ce05440e04087863207e40e0405185ea0064150827f010e06dc0288e0d00f601e481c8e2d015e02b400e801b09060fec0b1822d05922df43d68803100e200425e880480a3162c309805119023f5c09281270202138c00d844d1b9e11f40a58e9f014501460db861300a2294c0d283db1e2e120c126809b0e2e11342c4822116be144a04dc6131c4e06dc13f809b04ca0c5c05681a10b9a3c942c083d9013e02ac4b28160813709fc3098f570d12089c13385cd1e4a1b741828581013a08941ec408785420bd400c858b0c2603e412e809b010e11f40e182ab04ce156434985d70dba071405990a30c6a0042059c27f044e0f4c0e080b30d45071613f852d0a6a173c15784d9044a14a43f08b7d038a21420e1c48306923c5c18c8751084e070420388cb02ce0ec40adc8690143224432888c6810f0bd415080190b1603e412e809b0c260ac414285ef055600441338693010e070c0504087810e389c0ad82f6850b026c13f8167044714a41ad40f99fae12b2043c31b0145014601480b503fe02a4043808b050a014411180870efe03e43ca40ab836e02aa059c0ab097202cc441830310f102ce05584b910d9026e0d287e5034a0bb200cc09b016602d418b8027024a006403c80a9010e02240d982a10d46205c5d5879f0eda1dbc1818770856302a405981b3004e049400c8113014109e66608cc507422aca0a5c1a503f20c640a542618cc22bfa111c0ab0445059e18c81670972065a111c4b90445089625c83130447098442d41e79e560e5c5e8857e838340740b3c4d5028e04c454b414b836e0efc0a540f982f203e4158409b8136165a0b2c01b0f65058625c874d099220ea04dc1c10abe09fc0b086070a82070481c809b05ea18a40b382c30632) (q (ReplayFast.packedGroup 6 0xffc14d8a9a800f036c5bf82891a2a010c68783eb000e344468b80e3193a03946808009057a2eec33b870b07a2346c09b83bb02d2127461f4043800e344400480b1066e0edc0e2400781b62dfc03f80e3193a03946808d1700120a2468a80c70152010c687804d000e0f8c1f38d1306721074836908303521344646816d02f601c40af80ef01e61a5461f849f1e5101c620080630a4e1a4470b868b0e16029c34c83ed04da06c2003c2891a2a10040718c9d01b62dfc68b8009057a02b406b87050e0638a437c867101962fac009800706fe121424582aa8027036c5bf80e3193a032c5f580c7015a0254009816d09a2017e0e48c8c8087038c64e80db16fe0af41448d1507d6010406b87051c521b9c82c80bb008630fc23681bb17d500e66808cd10072390c3ef4013818e02b40658095078e0b32004c2891a2a3464004851f1a2d002668c80091a2206e45bf805f193a038c07480130346344a009c0e3159600dc0748d0100e20a2468a8403057a031c009842f0dae1c0c0fb86710e9208dc157401381d23404071807f00c60a2468a8403057a031c05880ad01520f8c1f580810c06343c67f83391f3608fc1ef859f00261adc70e86bb0cd219ec7c08039030e30fc02c8c8d01fa00ba009c237047e0ce403182291e6606f40098cd10d8a11a406f8083030e062c64680fd187d037e714837f090a12447089043187d017e038807f00c60a2468a8403057a031c058818100be003c33d870104c238742178acb07c60f9c1f580e51a26343c680804d07820ae202fc0710512345420182bd04c22b2c0728d01047e33fc02f87050e0638a437c867101be344c19a83e720a607d41e68491191a13447818c3e81bf0a2468a80af0b5602043ef8efd19a102061f183eb0b6a0ce4687405f857a0a2468a80c7085e0f8c1f3805f1a2501c668d807100fe018c1448d1508060af40638245086a1c0439580210102062c6868c8d187e03f47ac4039959607dc01c8cd080bf16d439485711ef100261448d151a32100c00482771a260cfc1348b7f01b6037c5658d01048a08fc02f8d1b19fe1c142da866907de0c9c68781f7022909a668c800904ee344c1448d15080609a433b870b00be01c2134cd19001209dc689833f015209a456580e501c6340464e8245047e346c67f85b50b560f8c6eb87df019633445f5908b03961d4a134c2771a260a2468a840304d23404074828484d30cfc15e8245047e017c68d8cff0e0a16d433483e3070a09a43a442778512345420182c90e061be413b80719a0203a4072807085a7098456542778512345412182451a1a346c13b8a9b09a2134c2e58c8c85930af41448d15018e10bc1f383e516fe343c06f8d01048a0b4a004c009058b2dfc0dcc0db01ba01c61428aca80bf0af41448d15018e10bc1f18dab057a0a2468a84351a3615cc30190710e662042004c2891a2a346420182bd018e01fc0048c3f00be062c39586830e021c9421783e307ce344c6d584d109f2122468b40098512345468c8403057a031c05880af0152002464e80e303722b2c680805d006e068c689833f058a020464682c900e21b5c33683eb0e16343c21a82d385a6346a164cacb015207dc07e8c811d5a188c24c8d170652051c5f542c5857a0a2468a80c70e0210bc21a83eb1a3609de1698d0e83472b2c01b8d010512345420182bd015e0f9c0f586d7046e07dc6ee8cfe801301fc1448d151a32100c15e80af0346121413b86e3001e017400080091596039468082c51a260f9c0f583cf047608dc2cf8cd11dfa33fa162c05d15960eec6e64277857a0a2468a80c70e0210bc1f583e71a1e344c6e68d17076e09da0d1cd19030201fc1448d1508060af406381a30e56393c38084d1085e0f8c1f382c48347068c15e828900ba2b2c1dd85330f890af61448d1501620e6c68b83af07520e8c5658d0f1a22039406d80e3066e0b4c6808b7f193a0e4468d85e50a4e121412282e31a320af40c087670592126402f8c3e85c70a2468a8d17075e2b2c1d18d110752343c1cd80e3193a3b8c168c137187d0b365f580f71a250af61448d151a2e0ea468783af159601341d18d11066e02a431980e3193a149c1cd80b107223b342bb82d30a660af46868efb10290b261448d15080601fc06384331c9e0f8c1f384d1058b36ac68942bd815a02bc054863306410ae619c85b507be0dc467f859f0abe3ccc66842b185a6344207bc16d191a03dc3f842af864e33fa155c2b5187d0a260738acb01d60a161308c9c84f7053464e4277829a2b2a132c3b90ecd09860a68d1684bb327456582bd027e382c5f5424d8c223ed47588638849709c40ef82e903e209063578f6c802f139400b85e28457204403d4227894612ac232868e841f34b46ae8211162d02e605c8528815702ac34241a989be23fa0ccc3d302a1023e0478175841e20fa0a7c14f02ea2ac41d18ab282eb0e941d38cc8829f330c55783af1989050626883be826b1924094c663130a1f944af889d130a20cc143893505c60c0c09a89ed035223c4137832d0dbe1b8436786c90f820fa415c89fb13ee0a2409441358ca62612094c9790ca22772049c39d012503562fe85f50331024e4da888904e223a201ac287003100be09186a10241005670681350282005401780930552089c0ba82c50496090410487d90d4a) (ReplayFast.packedGroup 6 0x13dc06440cb8046082c0228597050e0b9403a827f01763f8c5fd8d09021a204a064c023050e36ec3088e530ab60b0c063c15102e6189a05ac0230c220fe422340778046165c1438dbb0032184404c845900ee11140408f1101460a641fc86f08103008c2cb82871b76006427b855b04c63f6a03ac023050e36ec00c82a303f60332022c0230b16069401f8dbb050e01bc022858b036e0a1c00c82991f16025c3de808101062acc584878d069e02d44c9403f804636ec0db82870032259403a803f0b16011414c8f8b012e1ef4040808304f212543e4403f804636ec0db8287003218442cb803f05460a5c0f7855d02a21d1c0138626807f008c6dd81b700d6259403a80c70b2e154c14382e50032032422285991c5a01dc041803f1932327c6568279037e078c1f88b748193008c6dd81b700d6259403a80c70b2e0a1c00c80c900ee020c664842d13261fdc0868bdf03f60b0c06640c9885222842648cc8818f008c1438dbb00320f8c21584451992020c04c814f156213dc1d68cbe81771d140aa87fe816b06bc14940a7a09e102472a40999ca63e2c78840978c2a0a64179824f01021ef42cb409586be120c21e87210715023e37a877c811709bc0ef8240810713242618992810317d422c80350c5501ae4468159111a02041a288c7031e22cc3c7808310e2109445684570c1e1fec035858f0b2222fc45e853906a613ac6f2887c80d70d1446380830f1e10940ce402f833e00ba024c04900d5020e1a288c7050e008a040c64d118901fe17482b680e31724463406384e209cc448405f808e01ec81c82fa80bb023c42c405581c606ca021cfb50045010629584e8807f3b5c2888246807b086449982ef10e900e66cf8f26806f036c5bb80e719d2339c1f383ff01c6031c0208039007a19dc3858036807b036c5bb80e3192e031c05680cb012a2f8c0b681c9191100e66748ce707ce0ffc2688a9b0dc61c0401bcceb19d224ac85f402f892e41e2010c3b5201d004e26883e0801f10541324009882a38ca003c58f1d9d00060008007193a00240078aca8013000403d800907863452004c0091c1a00240038c9d00e237ec5f54009800200246878db11596001c64e800f9d821812004c00100120e6c1d5807b159500265bf8007193a003c0098009016a36ba004c007193a3acc6868009159601741f580cf00fe000401787030e021be4140823d04a60964395802119fe346c0c481851a320e2461f8c8d199a344a017c7610a3a06d2009c00f15962dfc680802f0dce003c5658d0116fe00bc1f580410026022c0468cff1a2608dc19981eb06aa12fc68b402f87d619cc37d87050e921f7c1e8823719a2346c67f81cb064e097c1178d130b3e05f2009cacb07d601040038c9d0cd20e140fb806317d6015400980371a22181474090430c4600bc24c81cd0f8e074a01bcbeb017611b4089401397d603d4302400f96fe000403d83bb1a2e1de46884009880a100c68d86bd1a31001e00082611596001c61f812b1ba22faa003c00717d6050c68b400784c22b2c3a18001800e00045bf80db008602b4145825c8003002468c8043193a0a2468a852508060af4063807f007a10bc38187010e0e19c434d80130f220254000803f006e003c6688acb1bb2340413580988027004c5f58043193a00e4056816d00bd00f61448d1507d602046874013851234540048d19008632742928403057a031c01e81710026343c0408ff70129020601c82891a2a02c41f183e71f36344a021c04317d6038c038cacb00c7051c68b40438072002468c8007038e32340c3829d015a02bc05884d916fe01fc0718acb006e03a468082891a2a002468c8403057a031c0fb8cd1070a032411d8667048a08fc3388d1b19fe19ac04b80811a2500e600480070bfa138c00380ad0205004e1f58ff71775002668b8013193a002400385fb0bee02b409b827d187d004e05680e31596002400385fb0bee09f430240098072038c64e80091a2212741688d168013002468780db16fe01041448d1507d612141c386eb0df219c400940398012343c1448d15159600bc6888d170ef20b12017c49d0c0900261448d150012101420082b11a35002668b8009000e00bc565814d0c0a051c64e82cb1d022faa017c0070bee17f415e82891a2a02a407280e3009a340464e8527005e12a419b83b70c6628bc6fc85630c5a18d42088d1a805f001c2fb85fd059603fc24e9014801302c405780a91a1a06e45bf8009193a038c2ab8acb1a02090c68b802f030a32340a38ee717d500be565803700fe001c15e80c70cfa07dc0a3829d17d5002668682611596013468b826115960394680824303722dfc03f8485000e0af41448d15015a02a40a1813717d630fc24e8e0b1a2218cc031832f0435001e68b8007159600245bf80dd04f500260038acb1a2e00241448d15015a00bc6878605028e1de45f58d11093a0ad2017c02f015202c400480af008632742ab80071596345c1448d15015a18140a38beb056a03d424f849d092e389c19480391a2100be00482891a2a0f8c1f383eb1a26343c19c906d2106001c5658d17015218140a38beb00ae00bc07a854e805f02b4054805701ea00ba021c2d3000f345c00482bd0512345406380ad01b6038c5bf8c9d0a4e010c68783eb000e05c40b68beb191a03dc0e48d1309a2)))) (q (q (ReplayFast.packedGroup 6 0x206c1de847b0bf2120c0888299087600fc0c78011009e142400b40658046009c02085eb0792184401a858f012a16441cd82f305d611b401f818f0a3a189405480af015a02c45b7808f020e13ac0188daf01ba038c0f083dd00ba01ac032806d00d221bc42f87f91146045c36140698046009c0c783c905e6184401f80410bd600d42c780950152023c5b784eb015a02bc08380e30c4a147423682eb073636bc01881e101620f7402e806b00d20192036c06b012601a632887f50ca2222c442886b0c1614e422b8de510ed0196328888280bb14a40cd80b9099e1c6c374905300c901061e48295008101460118ed91cde1a22020c04100460f2417984f1004d01061e48023004e00d402083c30f9501061e48023004e0bcc1508611006a163c07c806904fe192c01f80410a5a14d41e2881b09d60374713805d07ee1ca4028405d8792008c01a802705e60a8402083c504fe18440c785910c9600fc1ba801d01a60146028805d0d52214442d84930fe5014629480b900a20584617404180460f24308802705e6192c020815080d3008c1e48611004e0bcc3258689049a068412a881b1c5a054201fc02307920bcc01382e5055a163c70d8018807315cc74d8fb4806f0ba4177892e804f00e43278039004618441438dbb007e164401b81770c4e0a8c0ee802700ea163c170806b00d2242c46889090a723c9c0f8860d0e5a1cd439386b1061a15a410f85b706f201b47da8199078901a632989b5125e26ec0f8815318460de403683c51fd6054201cc023007e16442c78dbb05c20a1c10a8039149a241c5278941011626ba01cc215007209c40344039804636ec01f85910b1e00dc0ee82150c220a1c0bb8627054609fc172807701022414467803911cd02060118dbb05c20a1c05a8f6d0e6a1ac410e81f11fa501de49f8a4b03e22fa46848131187900de0118dbb04fe01d4143803f0b1e0b9401b8077090606dc04081fb0106026406589650d69026601182871b7601d403b848303f600fc2c782e504fe00dc0db809a8107008c143803f0b1e0b9413f8037019101de011803f0b220a1c2c7808300ee084c25f85850ca626644ca89970496248a045c1f1011501de0138023007e163c2c8828700ee281c45088f3141624e41258a0880ef264c0418077006e008c01f85911b7609fc03a82870b1e0b9410a809908de0d4449f8a4b03e22fa456481fb027630f204ccae11a060834671408380ee00dc011827f004e01d4143803f0b1e0b942c885291ab2020c45b899306a22282041c023050e00fc2c782e5006e09fc294821280ef00dc011827f050e00fc2c782e500ee14a406b407780ee01ac0a584bf120e09bc4d740778c9e3f92034c27511cd00de0118dbb054200da022c459058d00de011803f077638341e18075050e184402280370c9601a201bc045013a008c6dd8e0d00ee01d401f83bb0786164413f858f050e184401b82830c4e03ca022c0231c1a01d4241803f07760a1c2c782e50b2218440418b1d0b5a0112041c02300ee383401f858f050e1844325809900d6082c063808304de055c48588d109f6236204cc023050e1844325803f077638341e1827f00ea026204ec0231b76383403b8075090600fc1dd83c304fe0a1c308828f04c6189c05380690106026606d827104ea193c473408380d6082c063814b00a209bc2598e37101501de0c9907280d309fc0db80f2806f167c03a8483007e008c1dd8e0d0786009c2c8827f050e163c17286110fa62c743aa83dd00ee06dc2d685d3006e03cc022c1b70126035c0a580df008a039c137816e806f008c308803f07762c742d68dbb036e01d42418e0d078609fc01382870b1e0b942c88627005a006c08d87571b7e0c5c01b80d70296037c02280e704de2df425f89ae806f06dc706827f006e0264041896500d102666818bf7171a324c69b8d49037e03c2041c1b70106202405d8b668107077c3cd4037806e338a034c09d1959009e03a803f01de008c1438611019e192c6dd8627023607ec01f859100ea05dc110849d0b1e0a3c141827f036e009c172839b078a020421f80830216259406b8c9b194e329404c8069195d03ce0968cad0caa3142067c0cf007e01d4077ce0d07860fea073c9070fa2202a06fc27104ea1ffc47388e509fa235a06dc1b712ca035c0968cac81af01ac32780ca819f008c6dd81b7019b0a840a840cb9fc62172064c64f010101d60118dbb054201d2063c9af133e24bc25b869c816b19444d6407580460a1c30880750c96394c0db815080eb00fc01183bd076a394c143858f05ca16443088b1d036e01d42d6827f0102020c4b280b5018e051c5de86510e75031e13f8ab10bce2aa205accc90bce32b204ccc99154a051c5e74083836e05e43c680bb04e2077c55c813f17c502060db806b041605e203bc6890a9a093203ac023053e36ea022c91f12da1a3440c403f80460a1c6dd80190c2206dc01f80450b2e0204064807500ee0a5c0f7855d016a031a03bc023036e011401f80810192165c14382e504fe01dc30882b303ca14a40bc8083097e06ac416408180460a1c1728dbb0032026422c808108fe0a8c0fd827f013501de03b80831fe101de01181b7008a03244c980770b2e0a1c1728c9f00ea0c7c4094077808a06dc12b80770106264c06580c98046165c1438dbb0032) (q (ReplayFast.packedGroup 6 0x4015808b0069026e0698afe804300ac01040958afa065406440878b1e0412041c063033500de08286150186031c2ea402380220c6200bc58b020900163218017125d00060088a53020a020c01980050b1e2edc011801102b61d6401b800103e211dc328867e8107041401180331d06004400d819702b600dc065806f15e901ee03d808315f603546c04083819e039c57f407b9af62be406d8d76804700cc0088319004600ce1438104804704140028e83054a008c09386ef028a409a011c5bd1cea04ba002c105000a16447e780110632008c13f862b0bee0a9c024803306b5008e13f801102b6101c465803703be337c138826f1ced00160828db5020a0014008831900363a0c01182eb03ce04e400d80050022056c0c1803700de2bc2011c10500360014741801100f6056c0c1803700de2bc401183971f7607da03dc1050036001400883191d0601ec153828f024a16f203dc1050036001400883191d06096c8338203016a020c12a825b00220c647db8dfb045a2e0c431405f84fe02ac04380b6806700dc5768ced042e34fa00dc03300f2006c03d80ad02c602bc00e801900562f3481c8d751f1607bc023800500220c6402f822d011a2d6c5c18803100a005404c8cb6811b1d7420d88cb021a05d2019c047000a004418c81ef1f1601e403d8d7520722f34153801d003602bc056805f090217ec0ff822d02c600cc046815b083600dc494408d817607641eb809510a90226321806a810312dc2768cca80e30224046406d80e23f84053404f8186031c1bb809a805700ac23140279b0e009c3ac404596fa29a406d8080805702a430a8f0d008a013c015806d1d0500ae786858b0b22185405484590222043c02283430bfe0a343a7802b1f4102a614380a881ef125404b408d811a01c207ac52f03b60322079c0a308f903c60ca8a6481df104c34f40638746018a073c3a100c5037e1d2806281b70e9c03140d78756018a06ac3ad00c5034e2618062819f0e7c03140cd875e018a065c4b900c50326268851a80e3139c03840c78a0201c2061c46100e103067a581c28073163c01c40bb806e05aa05ac0370231020605a8081170a08d45c74081810208e205bcd4d1922134c6a940b599b62dec11b8ce481533d8432f87111395029e27180708147116c038409d91a209d4466409b89c201c204cc34b00c501be0378062812f028c1e28062812b358c6a4832b196d023e4cf80110c86268a045c01101163a5c529408b80221b2c75583bf200a10f440d408598ca32f40998b008107056c16e4021872a00841a04019800a006203ac34f00c501b600280191da601b478640718022123c041900280db025c01a40658752018e09486510c8600444c44059883239fa020c9c5125a0c2c4ac403b802228b2019c1ef20721582012c06d0319003e038806311de09d4433400580ca3f3c0028011140604d4002c065000a0864007802503de3c2c7c580050432003c0124005806602140078621000a40e401d81490a7e0a2c79a82f304fe03ec020811f033e12b422685830ce90106020827d170e125c05e84cd0fda32b2020c1b7032209f424b84ac80770a2c79a81010076157c153403b80ae11e42af8310806702143108005001e0a2c008803300ea3c2c02b80f5049e11e42ff803b098900ce03a80590c420a2c713804104a205dc148808b00650016008800505e6272a045c059005207b2002c28b002202143108fb905b207f418e80051c4e0a9c02b870d0e7e00cc29f8164800b07f4310828b000a01042868176810b0a1c2cd400f811602140079039066e2c4c14580110132025418e902f0d9a00cc0298057104a089475782c11bc2334c0474095801e0cdc008828b16260214045809d0136025204ec33716260a2c008809c81330cdc589828b0022026404ec00b018607446db82de81330cdc589828b0022026404dc0c303a20e3c4b14099891a40a2045c00f066e2c4c14580992062022c24c82d48133003c04c856d201d02660078085023a12342fc9039066e2c4c1458011016e030c1c781cf0d9a080414384c70e3a3eec26681490a520422042c00f066e0a2c008802d010a152c0ea8393018207440ae82f30b3502160169039066e2c4c1458085011612642ff408b80160304091408580520cdc1458085011615f41c983830721022e19b8fdf16260a2c00881a70bfe09547e3902101a902160668084801f003c145808b1db902561c9828b1b9e12642bd909a811f026c354832280eb0bcc2ce400f80ca01d4007857b1dad003e76b8e9305163ee424c800e80eb2c4c008808f00f602c41c98391205e0a2c789807505ad023e143821904fe05fc0a480fa8117185c2bb859a806f0ba401b403d8cae272201bc03d0432190c01b403d802200f2041c0111491020611b823b19b501de15f80ff0d1d01d624c858680db01b43da80110f7d01b632880110c8e1fba034c64313750196179810480bb187c1c64007800e3a6a028c2050171013e1da8ed28083157c7a4403f8d1e03fc5c940279b3236742b28d2c80470e541cb8031040d005e183891e80230f2414f8023004e0f2401f82f3031e1474312804108da17ac17580350736163c04a8065103638b41de83b90876014423d903500ba00443bb876b0f0e1dec5ab8780802301041e48023004e17ac01a861100ca) (ReplayFast.packedGroup 6 0xef400c40158632005429780070056120c8338023004b0f0c0594023906e01ea003c02b0766012c0034015800614ac00e80ab082a0132009c01500260086001852d00a600ac00c80011036038c04b4013802a0c64001802b003a008c00080210156004c28c807c8047000c015847b0146374c0a0804d0155005629a8a52801f190c007400d806600342df800f8c8e24ba006c5bf0c5a191c0068019005600ec00d82a9004601ac01e8008801b191c2df862d00d600f44ad807f0d8e1cbc035800b136a3db4475400980de026a000c00100060024006801102cd003601580f31ba603c40494009800203cc0158011012a016a000c0a706b211e402b800901160004773806c8003000402380710002043c14c86948013029c1de8011005606dc04a852c8007021c053800d0012021c6ba801706da025c2bd800f002a0094001827f15c203346ab40259a4a03345674003801e021c6ba8009002e00341b6803700062c1c58680d90bca01ac1048abf000a2a04012803515f1009600080871aea005c006836d0012003c01b8b0d00c2005404b80270ac6009458580791b9e01dc0988a98806b00cc0114003802a021c00480cd028e000a00ac00f010e35d40048017001a0db404b857b006e2c24693827f007208446ac400f810e35d400b800d002a003c01a80d704fe2ba201ac00f002e021c00681d91aea00240378b16801f021c0048065000611bc01d400d800200d400480871aea00440198019004606dc2be8fb704aa2d3429685cf018a1364006822d053e0a8414a808d0182004a004c087014e03ac0438db9004e003c0048033044e006200ac1d900aa09d415d8a0d0132287a007c27f010e36e40228573008635d400b800f002a00cc01180731aa2035456f4015801e00040438d7504fe03ac0228415144e36e42b980430ada005c01380330032008c01f804f094e119400a805901a202245c883f11dea08cc772808d016d01665708c4b0276356200ac0010b520a8c5fb8ae1028e3562007c0871b7201142b98043002e005401d800f00ea01642d480330046034c5c44059810e36e42b9804304fe15ec6ba80d3044501160438db9004e01140198226808b021c00c403986da01ac0ec8784806f021c2b98059012d00c632387b8805b09c404e4029937e194452c401d80560c3a009c01d002603340318afa803b2bf46bf80db1b0d004e57f80df1b01003601b8013015e0814058803107260034056802d00520074008800100321a5c0f4804702423f540fc8535003200ac0578031005a11047ef80a5046100de2cb80138066004c01880b1006e0e440158499001a00b400e811302a100de00b8037172200d47484037812e03840768017015e00446fc807b02b6101c46581df006e00e414f80008073066c29480db019e2afa01bd07718620112009c029005a007436c8027006206b2006c1b701d600c4058800d072200ac1c98017172203741fd82f9051a0302006c01114a6020c00880b1015e03ac0718097014e2e442af801d005a3f7c06e80e9015a00c41fb80bd022600dc06480130072003445481d71e0a00cc033802f02b6070201bc0370031020e07580e3012e00c400e8017172200d41b8406780ce020c2944067841e066c06d80668127010c52940898532093a03cc4210bfa03dc13340738eba01d42034055807601d404c898a80a71084026c02b07323a2c025c45d08f5000e0548002800f001c08240478c52041201cc6150209009e3098104803f01ac008833a80171644082400585460002001c00304fe2fe40028011001d000e001848307822a1c23e845f182e00ac0058bdd027632145dc400b8006120c1e08a87029a305a001cc17003e000c60880db1ca62a1a001c0030042305c069803a8007041400f8027150e0cdc2bd8bef000600ac079800b0e1e00e47dd8c190a5a2fe410880a109ea13bc4554003820a15ec5f7858b0ac6007c19b83731f62014c5f38003049209fc5fc4027820a0cdc6d880b11d9a002c2c5802b05e1007e60b8c0f01aa2a1c03c802717f2305c60780d5150e011c00180cf182201cc5f7801f00961f345f38c1b0412092403585630b7e0e4c1ca83f90141009e6078c1701aa2f345434015820a162c04940058c8a18b40448005002a00cc18c8d86802b02ec3168001053e041401980150b1e33ec1028c25040602bc6ae801d042e36fc58b401586020414019858f19f634b41068209162e35741dd80e51cde009a002c0a9020a001405d80330c5a0c6400a80c3026204ec09e8a870966065c30a83bb044e065402a4015826204dc5ee40058c5a02ec04480150196031c01980051bea37046308bb9009a04f42378c68800b18b405d8089002a032c063803301ce030c08286ef0c2a1a3c2c8862d0b1e1d6482f80f915aa07c400240f9828e2fbc106817717cd039e5dc81471539032e082803300020a8c71e8e8118722a7410b820d0b1e313c6128c42802b02a406580c70066005429a8814802b005465c40cb81962a1c0a18ab0819705340a38bdc818f00cc18c40c3818631840198df51d022bf40a38c04818704c409d8137180a2bf471e8cb88177006c01980230c5a02ec0378b1715fa034c09e40bb803600cc011815b15fa361c09d814d028e318465c8e81180902d607980a985420002053c02b003300640004035820a))) (q (q (ReplayFast.packedGroup 4 0x7c4499800d005a0072009c011006600243ac8007003e01bc01080d30036176402085b9163d002601a801b003e00240094007802600d400d80110066007c003800880030004039402380023ec2010c0010eb90076069806f003a36b45e68b1e803b35841158ae8802b00cc0ef88ca8027000401d40079cee0c244ba400580de2ba2000c01100660002001c0310c6e26e2000c0010a3a06dc000851d0056000c0a080b48007029c04580010a3a0c640158003000a148416d82cf03e6028c22e8d3b09de13b407780b7148222bc13a808e800b000c000802b032e13b405a4003814e0c64000802b000a03cc8338007032e12dc0018cca800f14841e18084800b029c000831900560bac00280250a41001601582eb0002065c25b8081000731cc0d781170c8a24ca000c0a7002600ac0cb8087102a000429a852f000e0ef416d83c30906056c051802f01ea02fc7238205000a02e2000c013102a00ac0cb8003003a029c000847b090617d42fe845d02b60124002809f04aa3edc2e08050802700ac00c802b0026023c00a80210a6a0c92010c02b004228c200ac02b0026022c18c83bd07720f0c16d84831462028c22e9067088603bc05984510a56017a009c3190056004c00a80a70046419c1de84828047022c01583b91ae202aa00ac02b002a) (ReplayFast.packedGroup 2 0x44019894a8013001c3288011014200cc499824b11dd001e0088028800b002c000c0330022006c003801f001200840698001002609d413f80048003007c0088033001201bc01080d30032006c2cb8407000201745848023002a2b1a009c007003e0044019800900de0084069801b002e1d64009860715ae)) (q (ReplayFast.packedGroup 1 0x14019800e800b000c002801f0c8e0034048864311d5001600286370007001c00280110005001e00880091392002400380110142002c24d89108017) (ReplayFast.packedGroup 0 0x2021c002800300d2191c00140058006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23801 : (runProg 6 (evenMask 217) (s23801,get4 s23801 0) p23801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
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
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h90 h94 h108 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s23801 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4925 u78 78) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z966 u84 84),(R Z5706 u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1984 7),Z7137,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3018⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5115 u84 84) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),Z6740,(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7300,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3388⟩,⟨⟨(R u65 Z428 65),(R (R Z5289 u86 86) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,Z6853,Z1553,Z1553⟩,⟨Z2428,Z7578,Z2428,Z2428⟩,Z3689⟩,⟨⟨(R u7 Z714 7),(R Z5593 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1788,Z6962,Z1788,Z1788⟩,⟨Z2655,(R Z7778 u108 108),Z2655,Z2655⟩,(R Z4148 u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4981 u78 78) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,Z5777,Z1023,Z1023⟩,⟨(R u71 Z2021 71),Z7176,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3059 121)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z5141 u84 84),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z6761,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2235,Z7423,Z2235,Z2235⟩,Z3495⟩,⟨⟨(R Z540 u76 76),(R Z5431 u96 96),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1605 u93 93),Z6884,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2461,Z7600,Z2461,Z2461⟩,Z3739⟩,⟨⟨(R u71 Z751 71),(R Z5623 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1822,(R Z7005 u108 108),Z1822,Z1822⟩,Z2735,(R Z4358 u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5037 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1135 7),(R Z5815 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2071,Z7218,Z2071,Z2071⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u71 Z331 71),(R (R Z5187 u84 84) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1372,Z6799,Z1372,Z1372⟩,⟨Z2256,(R Z7464 u108 108),Z2256,Z2256⟩,Z3547⟩,⟨⟨(R u12 Z558 12),(R Z5491 u120 120),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R u65 Z1700 65),Z6903,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2538 121),Z7689,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3809⟩,⟨⟨(R u1 Z817 1),(R (R Z5647 u96 96) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 Z1860 116),Z7055,(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2834,Z4478⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5069 u84 84) u86 86),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1172 71),Z6713,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2121 121),Z7260,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3337⟩,⟨⟨(R u71 Z364 71),(R (R Z5237 u86 86) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1394,Z6831,Z1394,Z1394⟩,⟨(R (R Z2342 u110 110) u125 125),Z7513,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3616⟩,⟨⟨Z625,(R Z5531 u93 93),Z625,Z625⟩,⟨Z1750,Z6927,Z1750,Z1750⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7729 u108 108),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3866⟩,⟨⟨(R Z885 u26 26),Z5679,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1923,Z7083,Z1923,Z1923⟩,(R Z2876 u120 120),(R Z4662 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4931 u78 78) u86 86),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z971,Z5733,Z971,Z971⟩,⟨(R u7 Z1992 7),Z7142,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5121 u84 84) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1248 57),(R Z6744 u108 108),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,Z7309,Z2196,Z2196⟩,Z3437⟩,⟨⟨Z440,(R (R Z5300 u86 86) u120 120),Z440,Z440⟩,⟨Z1560,(R Z6859 u108 108),Z1560,Z1560⟩,⟨Z2437,(R Z7584 u108 108),Z2437,Z2437⟩,Z3694⟩,⟨⟨(R u7 Z722 7),(R Z5597 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1796,(R Z6978 u108 108),Z1796,Z1796⟩,⟨Z2665,Z7788,Z2665,Z2665⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4989 u78 78) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1046,Z5784,Z1046,Z1046⟩,⟨Z2041,Z7192,Z2041,Z2041⟩,(R u116 Z3106 116)⟩,⟨⟨(R u71 Z318 71),(R Z5151 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1341,Z6782,Z1341,Z1341⟩,⟨(R Z2239 u108 108),Z7438,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3503⟩,⟨⟨Z545,(R Z5437 u96 96),Z545,Z545⟩,⟨(R u64 Z1616 64),Z6888,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R Z2476 u46 46),Z7613,(R Z2476 u46 46),(R Z2476 u46 46)⟩,Z3759⟩,⟨⟨(R u12 Z770 12),(R Z5631 u96 96),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1829,(R Z7033 u108 108),Z1829,Z1829⟩,Z2758,(R Z4424 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5045 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1143 7),(R Z5836 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2079 u120 120),Z7227,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u7 Z335 7),(R Z5192 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1377,Z6807,Z1377,Z1377⟩,⟨(R u12 Z2260 12),(R Z7479 u108 108),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3575⟩,⟨⟨(R u12 Z562 12),(R Z5506 u120 120),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1712,Z6909,Z1712,Z1712⟩,⟨(R u121 Z2547 121),Z7697,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3823⟩,⟨⟨(R u65 Z840 65),(R (R Z5651 u96 96) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,Z7061,Z1879,Z1879⟩,Z2850,(R Z4504 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5088 u84 84) u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1183,Z6717,Z1183,Z1183⟩,⟨(R u121 Z2128 121),Z7267,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3353⟩,⟨⟨(R u71 Z368 71),(R (R Z5241 u86 86) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u12 Z1402 12),(R Z6835 u108 108),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R Z2347 u125 125),Z7517,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3642⟩,⟨⟨(R Z651 u93 93),(R Z5575 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1755,Z6935,Z1755,Z1755⟩,⟨(R Z2637 u52 52),(R Z7737 u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R Z3903 u84 84)⟩,⟨⟨(R u90 Z899 90),Z5686,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1931,Z7096,Z1931,Z1931⟩,(R u57 Z2939 57),(R Z4722 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4953 u78 78) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z976,Z5754,Z976,Z976⟩,⟨(R u7 Z1997 7),Z7153,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3045 121)⟩,⟨⟨Z267,(R (R Z5126 u84 84) u96 96),Z267,Z267⟩,⟨(R u121 Z1276 121),Z6751,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,Z7344,Z2207,Z2207⟩,Z3449⟩,⟨⟨(R u90 Z486 90),(R (R Z5311 u86 86) u120 120),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1579,(R Z6865 u108 108),Z1579,Z1579⟩,⟨Z2448,Z7590,Z2448,Z2448⟩,Z3710⟩,⟨⟨(R u71 Z736 71),(R Z5608 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1813,Z6986,Z1813,Z1813⟩,⟨(R u116 Z2706 116),(R Z7799 u108 108),(R u116 Z2706 116),(R u116 Z2706 116)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4995 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5799 u120 120),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2053,Z7202,Z2053,Z2053⟩,Z3254⟩,⟨⟨(R u71 Z322 71),(R Z5168 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1358,Z6788,Z1358,Z1358⟩,⟨Z2245,Z7444,Z2245,Z2245⟩,Z3515⟩,⟨⟨(R u12 Z550 12),(R Z5441 u96 96),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u1 Z1663 1),Z6892,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7629 u108 108),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3780⟩,⟨⟨Z782,(R Z5636 u96 96),Z782,Z782⟩,⟨(R Z1844 u52 52),Z7042,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R (R Z2769 u118 118) u125 125),(R Z4450 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5058 u84 84) u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),(R Z5850 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,(R Z7244 u108 108),Z2083,Z2083⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R u7 Z340 7),(R (R Z5219 u86 86) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1386,Z6811,Z1386,Z1386⟩,⟨Z2295,Z7491,Z2295,Z2295⟩,Z3593⟩,⟨⟨(R u12 Z566 12),(R (R Z5512 u93 93) u96 96),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1729,Z6918,Z1729,Z1729⟩,⟨Z2556,(R Z7701 u108 108),Z2556,Z2556⟩,Z3833⟩,⟨⟨(R u65 Z849 65),Z5665,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1895,Z7069,Z1895,Z1895⟩,Z2865,Z4582⟩⟩,⟨⟨⟨Z164,(R (R Z5099 u84 84) u120 120),Z164,Z164⟩,⟨Z1195,Z6731,Z1195,Z1195⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7283 u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3373⟩,⟨⟨(R u1 Z392 1),(R (R Z5255 u86 86) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1412,Z6841,Z1412,Z1412⟩,⟨Z2407,Z7532,Z2407,Z2407⟩,Z3649⟩,⟨⟨Z663,(R Z5582 u93 93),Z663,Z663⟩,⟨Z1761,Z6939,Z1761,Z1761⟩,⟨(R u116 Z2644 116),Z7751,(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R (R Z4072 u78 78) u96 96)⟩,⟨⟨Z926,Z5692,Z926,Z926⟩,⟨Z1963,(R Z7103 u108 108),Z1963,Z1963⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4976 u78 78) u93 93) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z984,Z5766,Z984,Z984⟩,⟨(R u71 Z2013 71),Z7164,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z3055 121)⟩,⟨⟨Z271,(R Z5132 u84 84),Z271,Z271⟩,⟨(R u90 Z1317 90),Z6756,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2230,(R Z7407 u108 108),Z2230,Z2230⟩,Z3469⟩,⟨⟨Z519,(R Z5424 u93 93),Z519,Z519⟩,⟨(R (R Z1601 u93 93) u96 96),Z6875,(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2452,Z7594,Z2452,Z2452⟩,Z3716⟩,⟨⟨(R u71 Z745 71),(R (R Z5614 u96 96) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1817,Z7001,Z1817,Z1817⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7823 u108 108),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,(R Z4245 u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5018 u78 78) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,Z5807,Z1082,Z1082⟩,⟨Z2058,Z7210,Z2058,Z2058⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 Z327 71),(R (R Z5175 u84 84) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1364,Z6795,Z1364,Z1364⟩,⟨(R u12 Z2251 12),Z7456,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3522⟩,⟨⟨(R u12 Z554 12),Z5457,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u65 Z1692 65),Z6896,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),Z7636,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3786⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z5642 u96 96),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u116 Z1850 116),Z7048,(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z2826,(R Z4462 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5063 u84 84) u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1165 71),(R Z5867 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2112 121),(R Z7253 u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3321⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5232 u86 86) u93 93) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1390,Z6815,Z1390,Z1390⟩,⟨(R (R Z2318 u46 46) u61 61),Z7503,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3610⟩,⟨⟨Z609,(R (R Z5517 u93 93) u96 96),Z609,Z609⟩,⟨Z1740,Z6922,Z1740,Z1740⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7708 u108 108),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3854⟩,⟨⟨(R u65 Z856 65),Z5672,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1905,Z7074,Z1905,Z1905⟩,(R Z2872 u120 120),Z4614⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5106 u84 84) u93 93),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1205,Z6735,Z1205,Z1205⟩,⟨Z2171,Z7296,Z2171,Z2171⟩,Z3382⟩,⟨⟨(R u65 Z421 65),(R (R Z5274 u86 86) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1461,Z6848,Z1461,Z1461⟩,⟨Z2423,(R Z7548 u108 108),Z2423,Z2423⟩,Z3663⟩,⟨⟨Z705,(R Z5589 u96 96),Z705,Z705⟩,⟨Z1765,Z6950,Z1765,Z1765⟩,⟨(R u116 Z2648 116),Z7771,(R u116 Z2648 116),(R u116 Z2648 116)⟩,(R Z4130 u84 84)⟩,⟨⟨Z943,Z5701,Z943,Z943⟩,⟨(R (R Z1975 u110 110) u118 118),Z7123,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u121 Z2961 121),(R (R Z4915 u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4926 u78 78) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z967 u84 84),Z5707,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1986 7),Z7138,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5118 u84 84) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),Z6741,(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z7302,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3390⟩,⟨⟨(R u65 Z430 65),(R Z5290 u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1554,Z6855,Z1554,Z1554⟩,⟨Z2430,Z7580,Z2430,Z2430⟩,Z3690⟩,⟨⟨(R u7 Z716 7),(R Z5594 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1789,Z6973,Z1789,Z1789⟩,⟨Z2656,Z7779,Z2656,Z2656⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4984 u78 78) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1032,Z5779,Z1032,Z1032⟩,⟨(R u71 Z2022 71),Z7188,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z304 7),(R Z5142 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u90 Z1328 90),Z6764,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2236 u108 108),(R Z7430 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3498⟩,⟨⟨(R Z541 u76 76),(R Z5433 u96 96),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1611,Z6885,Z1611,Z1611⟩,⟨(R u64 Z2462 64),(R Z7601 u108 108),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3754⟩,⟨⟨Z758,(R Z5624 u96 96),Z758,Z758⟩,⟨Z1823,Z7017,Z1823,Z1823⟩,Z2738,(R Z4408 u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5039 u78 78) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1137 7),Z5826,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2074,Z7222,Z2074,Z2074⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R u71 Z332 71),(R Z5188 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1373,Z6800,Z1373,Z1373⟩,⟨(R u12 Z2257 12),Z7469,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3550⟩,⟨⟨(R u12 Z559 12),Z5493,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u65 Z1701 65),Z6905,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),Z7690,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3818⟩,⟨⟨(R u1 Z819 1),(R Z5648 u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u116 Z1863 116),Z7058,(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z2836,Z4480⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5070 u84 84) u86 86) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1174 71),Z6714,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2123 121),(R Z7261 u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3339⟩,⟨⟨(R u71 Z365 71),(R (R Z5238 u86 86) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1399,Z6832,Z1399,Z1399⟩,⟨(R (R Z2344 u110 110) u125 125),Z7514,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3620⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5550 u93 93),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1751,(R Z6928 u108 108),Z1751,Z1751⟩,⟨Z2613,Z7733,Z2613,Z2613⟩,Z3868⟩,⟨⟨Z887,Z5680,Z887,Z887⟩,⟨Z1924,Z7084,Z1924,Z1924⟩,Z2877,Z4666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4934 u78 78) u86 86) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z972,(R Z5735 u120 120),Z972,Z972⟩,⟨(R u7 Z1993 7),Z7144,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5122 u84 84) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z6745,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2198,Z7321,Z2198,Z2198⟩,Z3441⟩,⟨⟨(R u12 Z444 12),(R (R Z5304 u86 86) u120 120),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1566,Z6860,Z1566,Z1566⟩,⟨Z2439,Z7585,Z2439,Z2439⟩,Z3696⟩,⟨⟨(R u7 Z723 7),(R Z5602 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1799,Z6983,Z1799,Z1799⟩,⟨(R u116 Z2694 116),(R Z7791 u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4990 u78 78) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1049,(R Z5786 u120 120),Z1049,Z1049⟩,⟨Z2042,Z7193,Z2042,Z2042⟩,(R (R (R Z3120 u108 108) u122 122) u128 128)⟩,⟨⟨(R u71 Z319 71),(R Z5158 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1346,Z6783,Z1346,Z1346⟩,⟨(R Z2240 u108 108),Z7439,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3505⟩,⟨⟨(R u12 Z547 12),(R Z5438 u96 96),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1623,Z6889,Z1623,Z1623⟩,⟨Z2489,(R Z7614 u108 108),Z2489,Z2489⟩,Z3763⟩,⟨⟨(R u12 Z771 12),(R Z5632 u96 96),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1831,Z7038,Z1831,Z1831⟩,Z2761,(R Z4434 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5048 u78 78) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1145 7),Z5838,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2080 u120 120),Z7240,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u7 Z336 7),(R (R Z5208 u86 86) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1379,Z6808,Z1379,Z1379⟩,⟨(R u12 Z2261 12),(R Z7483 u108 108),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3579⟩,⟨⟨(R u12 Z563 12),(R Z5507 u120 120),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1723,Z6911,Z1723,Z1723⟩,⟨(R u121 Z2548 121),Z7698,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3824⟩,⟨⟨(R u65 Z843 65),(R Z5652 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1885,Z7063,Z1885,Z1885⟩,Z2851,Z4548⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5089 u84 84) u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1184,Z6719,Z1184,Z1184⟩,⟨Z2131,Z7273,Z2131,Z2131⟩,Z3357⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5244 u86 86) u96 96) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1403,Z6836,Z1403,Z1403⟩,⟨Z2401,(R Z7518 u108 108),Z2401,Z2401⟩,Z3644⟩,⟨⟨Z653,(R Z5576 u93 93),Z653,Z653⟩,⟨Z1758,Z6936,Z1758,Z1758⟩,⟨(R u116 Z2640 116),Z7741,(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R (R Z4052 u78 78) u84 84)⟩,⟨⟨(R u90 Z910 90),Z5689,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1937,Z7097,Z1937,Z1937⟩,(R u57 Z2941 57),(R Z4724 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4959 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z978,(R Z5758 u120 120),Z978,Z978⟩,⟨(R u71 Z2007 71),(R Z7154 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3046 121)⟩,⟨⟨Z268,(R Z5127 u84 84),Z268,Z268⟩,⟨(R u121 Z1277 121),Z6753,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2212,Z7345,Z2212,Z2212⟩,Z3451⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z5419 u93 93),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1597,Z6866,Z1597,Z1597⟩,⟨Z2449,Z7591,Z2449,Z2449⟩,Z3712⟩,⟨⟨(R u71 Z739 71),(R Z5610 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1814,(R Z6988 u108 108),Z1814,Z1814⟩,⟨(R (R u116 Z2713 116) u120 120),(R Z7808 u108 108),(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩,(R Z4206 u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4999 u78 78) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1074 u86 86) u93 93),Z5800,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2054,Z7203,Z2054,Z2054⟩,Z3255⟩,⟨⟨(R u71 Z324 71),(R (R Z5169 u84 84) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1359,(R Z6789 u108 108),Z1359,Z1359⟩,⟨(R u12 Z2246 12),Z7446,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3517⟩,⟨⟨(R u12 Z551 12),(R Z5442 u96 96),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u1 Z1666 1),Z6893,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2505 u108 108) u128 128),Z7633,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3782⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u96 96),(R Z5637 u96 96),(R (R (R Z805 u76 76) u78 78) u96 96),(R (R (R Z805 u76 76) u78 78) u96 96)⟩,⟨Z1845,Z7043,Z1845,Z1845⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4458 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5059 u84 84) u86 86) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1158 71),(R Z5851 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),Z7245,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u7 Z341 7),(R Z5220 u86 86),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1387,Z6812,Z1387,Z1387⟩,⟨Z2310,Z7494,Z2310,Z2310⟩,Z3594⟩,⟨⟨(R u12 Z570 12),(R (R Z5514 u93 93) u96 96),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨Z1732,Z6919,Z1732,Z1732⟩,⟨Z2560,Z7702,Z2560,Z2560⟩,Z3835⟩,⟨⟨(R u65 Z851 65),(R Z5669 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,Z7071,Z1897,Z1897⟩,Z2866,Z4594⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5100 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1197,Z6732,Z1197,Z1197⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7287 u108 108),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3375⟩,⟨⟨(R u1 Z398 1),(R Z5261 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1424 90),Z6843,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2408,Z7534,Z2408,Z2408⟩,Z3651⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5584 u93 93) u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1762,Z6941,Z1762,Z1762⟩,⟨(R u116 Z2645 116),(R Z7759 u108 108),(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R Z4116 u78 78)⟩,⟨⟨Z938,(R Z5695 u120 120),Z938,Z938⟩,⟨(R (R Z1971 u110 110) u118 118),Z7107,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u121 Z2955 121),(R (R (R Z4904 u78 78) u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4978 u78 78) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z987,(R Z5771 u120 120),Z987,Z987⟩,⟨(R u71 Z2016 71),Z7166,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3056 121)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z5134 u84 84),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z6757,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2232,Z7412,Z2232,Z2232⟩,Z3472⟩,⟨⟨Z532,(R Z5425 u93 93),Z532,Z532⟩,⟨(R (R Z1602 u93 93) u96 96),Z6877,(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2453,Z7596,Z2453,Z2453⟩,Z3725⟩,⟨⟨(R u71 Z746 71),(R Z5615 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1818,Z7002,Z1818,Z1818⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z7826,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩,(R Z4248 u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5022 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1088,(R Z5808 u120 120),Z1088,Z1088⟩,⟨Z2061,(R Z7211 u108 108),Z2061,Z2061⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u71 Z328 71),(R Z5176 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1366,Z6796,Z1366,Z1366⟩,⟨(R u12 Z2252 12),(R Z7457 u108 108),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3524⟩,⟨⟨(R u12 Z555 12),Z5472,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u65 Z1694 65),(R Z6897 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),(R Z7639 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3792⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u96 96),(R (R Z5644 u96 96) u120 120),(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨(R u116 Z1854 116),(R Z7049 u108 108),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2827,(R Z4464 u96 96)⟩⟩,⟨⟨⟨Z88,(R (R Z5064 u84 84) u86 86),Z88,Z88⟩,⟨(R u71 Z1167 71),(R Z5869 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),Z7254,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3322⟩,⟨⟨(R u71 Z361 71),(R (R Z5233 u86 86) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1391,Z6818,Z1391,Z1391⟩,⟨(R (R Z2320 u46 46) u61 61),Z7505,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3611⟩,⟨⟨Z615,(R (R (R Z5518 u93 93) u96 96) u120 120),Z615,Z615⟩,⟨Z1741,Z6923,Z1741,Z1741⟩,⟨(R u116 Z2589 116),(R Z7714 u108 108),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3859⟩,⟨⟨Z859,Z5673,Z859,Z859⟩,⟨Z1909,Z7075,Z1909,Z1909⟩,(R Z2873 u120 120),Z4618⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5111 u84 84) u93 93),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1207,Z6737,Z1207,Z1207⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z7297,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3384⟩,⟨⟨(R u65 Z422 65),(R Z5275 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6849,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2425,(R Z7557 u108 108),Z2425,Z2425⟩,Z3665⟩,⟨⟨(R u7 Z707 7),(R Z5590 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1771,Z6952,Z1771,Z1771⟩,⟨(R u116 Z2649 116),(R Z7772 u108 108),(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R (R Z4136 u84 84) u93 93)⟩,⟨⟨Z956,(R Z5702 u120 120),Z956,Z956⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7124 u108 108),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u121 Z2962 121),(R (R (R Z4918 u78 78) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4927 u78 78) u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z968 u84 84),(R Z5714 u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1987 7),Z7140,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5119 u84 84) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z6742,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2189,(R Z7303 u108 108),Z2189,Z2189⟩,Z3425⟩,⟨⟨(R u65 Z431 65),(R Z5293 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1556,Z6856,Z1556,Z1556⟩,⟨Z2433,Z7581,Z2433,Z2433⟩,Z3691⟩,⟨⟨(R u7 Z719 7),(R (R Z5595 u96 96) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1790,Z6975,Z1790,Z1790⟩,⟨Z2657,Z7782,Z2657,Z2657⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4985 u78 78) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1038,(R Z5780 u120 120),Z1038,Z1038⟩,⟨(R u71 Z2023 71),Z7189,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3071⟩,⟨⟨(R u7 Z306 7),(R (R Z5145 u84 84) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z6779,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R Z2237 u108 108),Z7436,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3500⟩,⟨⟨(R Z543 u76 76),(R Z5434 u96 96),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1612,Z6886,Z1612,Z1612⟩,⟨Z2463,Z7607,Z2463,Z2463⟩,Z3756⟩,⟨⟨(R u12 Z759 12),(R (R Z5629 u96 96) u120 120),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1825,(R Z7018 u108 108),Z1825,Z1825⟩,(R (R Z2741 u54 54) u61 61),(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5040 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1139 7),Z5833,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2077 u120 120),(R Z7223 u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u71 Z333 71),(R (R Z5190 u84 84) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1375,Z6801,Z1375,Z1375⟩,⟨(R u12 Z2258 12),(R Z7470 u108 108),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3551⟩,⟨⟨(R u12 Z560 12),Z5498,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u65 Z1703 65),Z6906,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),Z7692,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3821⟩,⟨⟨(R u1 Z821 1),(R Z5649 u96 96),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1866 u108 108),Z7059,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2848,Z4485⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5071 u84 84) u86 86),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1175 71),Z6715,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2125 121),Z7262,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3351⟩,⟨⟨(R u71 Z366 71),(R (R Z5239 u86 86) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u12 Z1400 12),Z6833,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7515,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3633⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5558 u93 93),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1752,Z6932,Z1752,Z1752⟩,⟨Z2632,Z7734,Z2632,Z2632⟩,Z3875⟩,⟨⟨(R Z888 u26 26),Z5683,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1925,Z7086,Z1925,Z1925⟩,Z2888,(R Z4698 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4935 u78 78) u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z973,(R Z5740 u120 120),Z973,Z973⟩,⟨(R u7 Z1995 7),Z7146,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5124 u84 84) u96 96) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6749,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2200,Z7322,Z2200,Z2200⟩,Z3443⟩,⟨⟨(R u12 Z453 12),(R Z5305 u86 86),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1574,Z6862,Z1574,Z1574⟩,⟨Z2444,Z7588,Z2444,Z2444⟩,Z3707⟩,⟨⟨(R u7 Z725 7),(R (R Z5605 u96 96) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1805,Z6984,Z1805,Z1805⟩,⟨(R u116 Z2695 116),(R Z7793 u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩,(R (R Z4178 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4992 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5787 u120 120),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2047,(R Z7198 u108 108),Z2047,Z2047⟩,Z3211⟩,⟨⟨(R u71 Z320 71),(R (R Z5162 u84 84) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1349,Z6784,Z1349,Z1349⟩,⟨Z2241,(R Z7440 u108 108),Z2241,Z2241⟩,Z3506⟩,⟨⟨(R u12 Z548 12),(R Z5439 u96 96),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1627 u30 30),Z6890,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z7623 u108 108),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,Z3775⟩,⟨⟨Z773,(R Z5633 u96 96),Z773,Z773⟩,⟨Z1833,Z7039,Z1833,Z1833⟩,(R (R Z2766 u118 118) u125 125),(R Z4442 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5052 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1146 7),(R Z5840 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2081 u120 120),Z7241,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u7 Z337 7),(R (R Z5209 u86 86) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1381,Z6809,Z1381,Z1381⟩,⟨(R u12 Z2262 12),(R Z7485 u108 108),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3589⟩,⟨⟨(R u12 Z564 12),(R (R Z5509 u93 93) u96 96),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1724,Z6912,Z1724,Z1724⟩,⟨(R u121 Z2550 121),Z7699,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3825⟩,⟨⟨(R u65 Z845 65),(R Z5660 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,(R Z7064 u108 108),Z1893,Z1893⟩,Z2862,Z4562⟩⟩,⟨⟨⟨Z141,(R Z5093 u84 84),Z141,Z141⟩,⟨Z1191,Z6720,Z1191,Z1191⟩,⟨Z2136,(R Z7274 u108 108),Z2136,Z2136⟩,Z3359⟩,⟨⟨(R u71 Z370 71),(R (R Z5245 u86 86) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u12 Z1404 12),Z6839,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2402,Z7522,Z2402,Z2402⟩,Z3645⟩,⟨⟨Z654,(R (R Z5578 u93 93) u120 120),Z654,Z654⟩,⟨Z1759,Z6937,Z1759,Z1759⟩,⟨(R u116 Z2642 116),(R Z7744 u108 108),(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4064 u78 78)⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5690 u120 120),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1951,Z7098,Z1951,Z1951⟩,(R u57 Z2945 57),(R Z4726 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4965 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z981,Z5759,Z981,Z981⟩,⟨(R u71 Z2010 71),Z7158,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z3047 121)⟩,⟨⟨Z269,(R Z5128 u84 84),Z269,Z269⟩,⟨(R u94 (R u90 Z1315 90) 94),Z6754,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2226,Z7398,Z2226,Z2226⟩,Z3454⟩,⟨⟨(R u12 Z499 12),(R Z5421 u93 93),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1598,Z6868,Z1598,Z1598⟩,⟨Z2450,Z7592,Z2450,Z2450⟩,Z3713⟩,⟨⟨(R u71 Z740 71),(R Z5611 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1815,Z6992,Z1815,Z1815⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),(R Z7812 u108 108),(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩,(R Z4208 u86 86)⟩⟩,⟨⟨⟨Z35,(R (R Z5009 u78 78) u120 120),Z35,Z35⟩,⟨Z1077,Z5801,Z1077,Z1077⟩,⟨Z2055,Z7204,Z2055,Z2055⟩,Z3257⟩,⟨⟨(R u71 Z325 71),(R Z5170 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1362,Z6793,Z1362,Z1362⟩,⟨Z2247,(R Z7449 u108 108),Z2247,Z2247⟩,Z3519⟩,⟨⟨(R u12 Z552 12),(R Z5451 u120 120),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u1 Z1672 1),Z6894,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z7634,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,Z3783⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R Z5640 u96 96) u120 120),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R u116 Z1847 116),Z7044,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R Z2771 u125 125),(R (R Z4459 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5060 u84 84) u86 86) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1161 71),(R Z5861 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z7248,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3318⟩,⟨⟨(R u7 Z342 7),(R Z5221 u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1388,Z6813,Z1388,Z1388⟩,⟨Z2313,Z7495,Z2313,Z2313⟩,Z3595⟩,⟨⟨(R u12 Z571 12),(R (R Z5515 u93 93) u96 96),(R u12 Z571 12),(R u12 Z571 12)⟩,⟨Z1734,Z6920,Z1734,Z1734⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7704,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3837⟩,⟨⟨(R u65 Z853 65),Z5670,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1900,Z7072,Z1900,Z1900⟩,Z2868,Z4595⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5101 u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1200,Z6733,Z1200,Z1200⟩,⟨(R (R Z2161 u46 46) u58 58),Z7293,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3378⟩,⟨⟨(R u65 Z415 65),(R Z5268 u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z6844 u108 108),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2413,(R Z7535 u108 108),Z2413,Z2413⟩,Z3658⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5585 u93 93) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1763,(R Z6942 u108 108),Z1763,Z1763⟩,⟨(R u116 Z2646 116),(R Z7763 u108 108),(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R (R Z4122 u84 84) u86 86)⟩,⟨⟨Z940,Z5698,Z940,Z940⟩,⟨(R Z1973 u118 118),Z7119,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 Z2956 121),(R (R (R Z4908 u78 78) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4979 u78 78) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z992 u52 52),Z5772,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R u71 Z2018 71),(R Z7167 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3057 121)⟩,⟨⟨(R Z295 u78 78),(R (R Z5135 u84 84) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u90 Z1322 90),Z6759,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2233,Z7413,Z2233,Z2233⟩,Z3489⟩,⟨⟨Z535,(R Z5426 u93 93),Z535,Z535⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z6878 u108 108),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2454,Z7597,Z2454,Z2454⟩,Z3733⟩,⟨⟨(R u71 Z748 71),(R Z5616 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1819,Z7003,Z1819,Z1819⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),(R Z7845 u108 108),(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩,(R Z4318 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5026 u78 78) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1129,(R Z5811 u120 120),Z1129,Z1129⟩,⟨Z2067,Z7216,Z2067,Z2067⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 Z329 71),(R (R Z5180 u84 84) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1369,Z6797,Z1369,Z1369⟩,⟨Z2253,Z7458,Z2253,Z2253⟩,Z3545⟩,⟨⟨(R u12 Z556 12),Z5480,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R u65 Z1695 65),Z6898,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),Z7652,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3803⟩,⟨⟨Z811,(R Z5645 u96 96),Z811,Z811⟩,⟨(R u116 Z1856 116),Z7053,(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z2828,(R Z4466 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5066 u84 84) u86 86),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5870 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),Z7257,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3326⟩,⟨⟨(R u71 Z362 71),(R (R Z5234 u86 86) u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1392,Z6829,Z1392,Z1392⟩,⟨Z2332,(R Z7508 u108 108),Z2332,Z2332⟩,Z3613⟩,⟨⟨Z620,(R (R Z5519 u93 93) u96 96),Z620,Z620⟩,⟨Z1746,Z6924,Z1746,Z1746⟩,⟨(R u116 Z2590 116),(R Z7723 u108 108),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3861⟩,⟨⟨Z864,(R Z5677 u120 120),Z864,Z864⟩,⟨Z1919,Z7077,Z1919,Z1919⟩,(R Z2874 u120 120),Z4644⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z5112 u84 84) u93 93) u120 120),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),Z6738,(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z7298,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3385⟩,⟨⟨(R u65 Z424 65),(R (R Z5282 u86 86) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6851,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2426,(R Z7563 u108 108),Z2426,Z2426⟩,Z3666⟩,⟨⟨(R u7 Z710 7),(R Z5591 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1773,(R Z6955 u108 108),Z1773,Z1773⟩,⟨Z2651,Z7775,Z2651,Z2651⟩,(R (R Z4138 u84 84) u96 96)⟩,⟨⟨Z958,Z5704,Z958,Z958⟩,⟨Z1977,Z7128,Z1977,Z1977⟩,(R u121 Z2963 121),(R (R Z4919 u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4930 u78 78) u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z969,Z5732,Z969,Z969⟩,⟨(R u7 Z1990 7),(R Z7141 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5120 u84 84) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R (R Z1234 u84 84) u86 86) u96 96) u120 120),Z6743,(R (R (R (R Z1234 u84 84) u86 86) u96 96) u120 120),(R (R (R (R Z1234 u84 84) u86 86) u96 96) u120 120)⟩,⟨Z2194,Z7308,Z2194,Z2194⟩,Z3427⟩,⟨⟨Z436,(R (R Z5295 u86 86) u120 120),Z436,Z436⟩,⟨Z1557,Z6858,Z1557,Z1557⟩,⟨Z2435,Z7582,Z2435,Z2435⟩,Z3692⟩,⟨⟨(R u7 Z720 7),(R Z5596 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1791,Z6976,Z1791,Z1791⟩,⟨Z2659,(R Z7787 u108 108),Z2659,Z2659⟩,(R Z4160 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4988 u78 78) u96 96) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1044,(R Z5783 u120 120),Z1044,Z1044⟩,⟨Z2030,Z7191,Z2030,Z2030⟩,(R (R Z3095 u52 52) u58 58)⟩,⟨⟨(R u7 Z317 7),(R Z5146 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u90 Z1338 90) u122 122),Z6780,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2238 u108 108),Z7437,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3501⟩,⟨⟨(R Z544 u76 76),(R Z5436 u96 96),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1614,Z6887,Z1614,Z1614⟩,⟨Z2472,(R Z7608 u108 108),Z2472,Z2472⟩,Z3757⟩,⟨⟨(R u12 Z769 12),(R Z5630 u96 96),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1827,(R Z7027 u108 108),Z1827,Z1827⟩,Z2757,(R Z4422 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5041 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1141 7),(R Z5835 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2078,Z7224,Z2078,Z2078⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨Z334,(R (R Z5191 u84 84) u120 120),Z334,Z334⟩,⟨Z1376,(R Z6802 u108 108),Z1376,Z1376⟩,⟨Z2259,(R Z7475 u108 108),Z2259,Z2259⟩,Z3574⟩,⟨⟨(R u12 Z561 12),Z5502,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u65 Z1704 65),Z6908,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2544 121),(R Z7693 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3822⟩,⟨⟨(R u1 Z823 1),(R (R Z5650 u96 96) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z7060,Z1871,Z1871⟩,Z2849,Z4486⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5072 u84 84) u86 86),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1182,Z6716,Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z7266,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3352⟩,⟨⟨(R u71 Z367 71),(R (R Z5240 u86 86) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1401,Z6834,Z1401,Z1401⟩,⟨(R (R Z2346 u110 110) u125 125),Z7516,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3635⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5571 u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1753,Z6933,Z1753,Z1753⟩,⟨(R Z2635 u52 52),Z7736,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3881⟩,⟨⟨(R Z889 u26 26),(R Z5684 u120 120),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1928,Z7090,Z1928,Z1928⟩,(R u64 Z2898 64),Z4716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4952 u78 78) u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z975,(R Z5750 u120 120),Z975,Z975⟩,⟨(R u7 Z1996 7),Z7147,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3034 57)⟩,⟨⟨Z247,(R (R Z5125 u84 84) u96 96),Z247,Z247⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6750,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2206,Z7332,Z2206,Z2206⟩,Z3446⟩,⟨⟨(R u90 Z476 90),(R (R Z5310 u86 86) u120 120),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1577,Z6864,Z1577,Z1577⟩,⟨Z2446,Z7589,Z2446,Z2446⟩,Z3708⟩,⟨⟨(R u71 Z733 71),(R Z5606 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1808,Z6985,Z1808,Z1808⟩,⟨(R u116 Z2700 116),Z7798,(R u116 Z2700 116),(R u116 Z2700 116)⟩,(R (R Z4180 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4993 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1072 u86 86),Z5794,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2052,Z7199,Z2052,Z2052⟩,Z3231⟩,⟨⟨(R u71 Z321 71),(R Z5164 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1352,Z6786,Z1352,Z1352⟩,⟨Z2244,Z7443,Z2244,Z2244⟩,Z3509⟩,⟨⟨(R u12 Z549 12),(R (R Z5440 u96 96) u120 120),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1659,Z6891,Z1659,Z1659⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z7627 u108 108),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z3776⟩,⟨⟨(R u12 Z777 12),(R (R Z5635 u96 96) u120 120),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1836,Z7040,Z1836,Z1836⟩,(R (R Z2767 u118 118) u125 125),(R Z4446 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5054 u78 78) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),(R Z5844 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2082 u120 120),Z7243,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u7 Z338 7),(R Z5215 u86 86),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1384,Z6810,Z1384,Z1384⟩,⟨Z2263,Z7490,Z2263,Z2263⟩,Z3591⟩,⟨⟨(R u12 Z565 12),(R (R Z5511 u93 93) u96 96),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1726,(R Z6913 u108 108),Z1726,Z1726⟩,⟨(R u121 Z2551 121),Z7700,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3830⟩,⟨⟨(R u65 Z847 65),Z5663,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,Z7068,Z1894,Z1894⟩,Z2864,(R Z4578 u120 120)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5096 u84 84),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1193,(R Z6727 u108 108),Z1193,Z1193⟩,⟨Z2151,Z7278,Z2151,Z2151⟩,Z3372⟩,⟨⟨Z387,(R (R Z5246 u86 86) u96 96),Z387,Z387⟩,⟨(R u12 Z1411 12),Z6840,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2404,Z7531,Z2404,Z2404⟩,Z3647⟩,⟨⟨Z657,(R Z5580 u93 93),Z657,Z657⟩,⟨Z1760,Z6938,Z1760,Z1760⟩,⟨(R u116 Z2643 116),(R Z7750 u108 108),(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R (R Z4068 u78 78) u93 93)⟩,⟨⟨Z917,Z5691,Z917,Z917⟩,⟨Z1957,Z7102,Z1957,Z1957⟩,(R u57 Z2946 57),(R Z4727 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4966 u78 78) u93 93) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z982,Z5760,Z982,Z982⟩,⟨(R u71 Z2012 71),(R Z7163 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3048 121)⟩,⟨⟨Z270,(R Z5131 u84 84),Z270,Z270⟩,⟨(R u90 Z1316 90),Z6755,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2228,Z7400,Z2228,Z2228⟩,Z3458⟩,⟨⟨(R u12 Z503 12),(R Z5422 u93 93),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z6874 u108 108),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2451,(R Z7593 u108 108),Z2451,Z2451⟩,Z3715⟩,⟨⟨(R u71 Z742 71),(R Z5612 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1816,Z6996,Z1816,Z1816⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),(R Z7814 u108 108),(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩,(R (R Z4242 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5012 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1079,Z5805,Z1079,Z1079⟩,⟨Z2057,Z7206,Z2057,Z2057⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 Z326 71),(R Z5172 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1363,Z6794,Z1363,Z1363⟩,⟨(R u12 Z2249 12),Z7453,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3521⟩,⟨⟨(R u12 Z553 12),Z5453,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u65 Z1689 65),Z6895,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,Z7635,Z2507,Z2507⟩,Z3784⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u96 96),(R Z5641 u96 96),(R (R (R Z807 u76 76) u78 78) u96 96),(R (R (R Z807 u76 76) u78 78) u96 96)⟩,⟨Z1848,Z7046,Z1848,Z1848⟩,Z2825,(R (R Z4460 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5061 u84 84) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1163 71),(R Z5866 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),Z7250,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3319⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5222 u86 86) u93 93) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1389,(R Z6814 u108 108),Z1389,Z1389⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7497 u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3596⟩,⟨⟨Z599,(R (R Z5516 u93 93) u96 96),Z599,Z599⟩,⟨Z1735,Z6921,Z1735,Z1735⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7707,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3840⟩,⟨⟨(R u65 Z854 65),Z5671,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1903,Z7073,Z1903,Z1903⟩,Z2869,(R Z4610 u120 120)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z5102 u84 84) u93 93) u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1203,Z6734,Z1203,Z1203⟩,⟨(R (R Z2162 u46 46) u58 58),Z7294,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3380⟩,⟨⟨(R u65 Z418 65),(R Z5270 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1458,Z6845,Z1458,Z1458⟩,⟨Z2417,Z7538,Z2417,Z2417⟩,Z3661⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5588 u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1764,Z6948,Z1764,Z1764⟩,⟨(R u116 Z2647 116),Z7769,(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R (R Z4124 u84 84) u86 86)⟩,⟨⟨Z942,(R Z5699 u120 120),Z942,Z942⟩,⟨(R (R Z1974 u110 110) u118 118),Z7120,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u121 Z2957 121),(R (R Z4914 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4980 u78 78) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z994 u52 52),(R Z5776 u120 120),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R u71 Z2019 71),Z7175,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3058 121)⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z5138 u84 84),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z6760 u108 108),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2234,(R Z7419 u108 108),Z2234,Z2234⟩,Z3491⟩,⟨⟨Z538,(R (R Z5428 u93 93) u120 120),Z538,Z538⟩,⟨(R Z1604 u96 96),(R Z6880 u108 108),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2459,Z7598,Z2459,Z2459⟩,Z3737⟩,⟨⟨(R u71 Z749 71),(R (R Z5622 u96 96) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1820,Z7004,Z1820,Z1820⟩,Z2719,Z4342⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5036 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1132 7),(R Z5814 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2069,Z7217,Z2069,Z2069⟩,(R Z3263 u125 125)⟩,⟨⟨(R u71 Z330 71),(R (R Z5184 u84 84) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1370,Z6798,Z1370,Z1370⟩,⟨(R u12 Z2255 12),Z7463,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3546⟩,⟨⟨(R u12 Z557 12),Z5488,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u65 Z1698 65),Z6900,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),Z7688,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3806⟩,⟨⟨(R u1 Z814 1),(R Z5646 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1857,Z7054,Z1857,Z1857⟩,Z2830,(R Z4467 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5067 u84 84) u86 86),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5872 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),Z7258,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3328⟩,⟨⟨(R u71 Z363 71),(R (R Z5235 u86 86) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1393,Z6830,Z1393,Z1393⟩,⟨Z2336,Z7512,Z2336,Z2336⟩,Z3615⟩,⟨⟨Z621,(R (R Z5529 u93 93) u120 120),Z621,Z621⟩,⟨Z1749,Z6925,Z1749,Z1749⟩,⟨(R u116 Z2602 116),(R Z7727 u108 108),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3863⟩,⟨⟨Z877,Z5678,Z877,Z877⟩,⟨Z1920,(R Z7078 u108 108),Z1920,Z1920⟩,(R Z2875 u120 120),Z4654⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5113 u84 84) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R (R Z1230 u84 84) u86 86) u96 96) u120 120),Z6739,(R (R (R (R Z1230 u84 84) u86 86) u96 96) u120 120),(R (R (R (R Z1230 u84 84) u86 86) u96 96) u120 120)⟩,⟨(R (R Z2186 u108 108) u122 122),Z7299,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3386⟩,⟨⟨(R u65 Z427 65),(R Z5283 u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6852 u108 108),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2427,Z7568,Z2427,Z2427⟩,Z3670⟩,⟨⟨(R u7 Z713 7),(R Z5592 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1787,Z6961,Z1787,Z1787⟩,⟨Z2652,Z7777,Z2652,Z2652⟩,(R Z4144 u84 84)⟩,⟨⟨(R Z964 u84 84),(R Z5705 u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1981 7),(R Z7133 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z4924 u78 78) u86 86) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23801 ok23801)
