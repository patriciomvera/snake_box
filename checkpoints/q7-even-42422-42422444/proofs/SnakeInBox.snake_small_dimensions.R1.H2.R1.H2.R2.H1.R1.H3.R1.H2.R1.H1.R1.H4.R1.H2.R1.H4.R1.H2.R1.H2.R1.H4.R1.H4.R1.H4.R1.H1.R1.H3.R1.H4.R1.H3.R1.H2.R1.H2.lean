import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s38721 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 57349) (lf 57349)) (node (lf 126455045701766) (lf 1026915279751708712) (lf 126455045701766) (lf 126455045701766)) (node (lf 8707800064226900869260) (lf 8265105231896812109908) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66527500738601) (lf 7674593209172499939340) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 80999653353768227677749252) (lf 3892641803) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 7896017206044386557996) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522515988) (lf 9150666049822886068324) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 132506990739664) (lf 1044953867785797664) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 46732801122323) (lf 1035940071326973963) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685058221) (lf 1053941275965210676) (lf 12685058221) (lf 12685058221)) (node (lf 16711950553) (lf 1103490771363348516) (lf 16711950553) (lf 16711950553)) (node (lf 3195139) (lf 7969885253729721565240) (lf 3195139) (lf 3195139))) (node (node (lf 121506572230805) (lf 1080949679992406044) (lf 121506572230805) (lf 121506572230805)) (node (lf 15638143175) (lf 1053962166686400566) (lf 15638143175) (lf 15638143175)) (node (lf 123709958095056) (lf 8559982879317617229832) (lf 123709958095056) (lf 123709958095056)) (lf 3440941))) (node (node (node (lf 1204359) (lf 3506533) (lf 1204359) (lf 1204359)) (node (lf 31338833158153) (lf 123151745204264) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027448519) (lf 8634112170965712289876) (lf 14027448519) (lf 14027448519)) (node (lf 1925227) (lf 6125012668180596998164) (lf 1925227) (lf 1925227))) (node (node (lf 918828892453707908) (lf 981879282806915083) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3959857203) (lf 1026915279751823404) (lf 3959857203) (lf 3959857203)) (node (lf 47834326425623) (lf 1103492968507588616) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023635) (lf 7674674287159932289060) (lf 2023635) (lf 2023635))) (node (node (lf 99516339626117) (lf 1117009263874179083) (lf 99516339626117) (lf 99516339626117)) (node (lf 13624729795) (lf 8265105214304626065460) (lf 13624729795) (lf 13624729795)) (node (lf 999920078253867162) (lf 1103478677137915946) (lf 999920078253867162) (lf 999920078253867162)) (lf 3326217)) (node (node (lf 10625756950164884652048) (lf 954848888547098652) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1044953874094915720) (lf 1080976068271767610) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 15772442819) (lf 7453250292487068925960) (lf 15772442819) (lf 15772442819)) (lf 3408183))) (node (node (node (lf 4630683653) (lf 3309935) (lf 4630683653) (lf 4630683653)) (node (lf 128654404575394) (lf 1008922871206674472) (lf 128654404575394) (lf 128654404575394)) (node (lf 15101206735) (lf 8855464093750886432854) (lf 15101206735) (lf 15101206735)) (node (lf 15906726061) (lf 6789149499130388987926) (lf 15906726061) (lf 15906726061))) (node (node (lf 1140957193) (lf 1026919680147488820) (lf 1140957193) (lf 1140957193)) (node (lf 99517816152213) (lf 8265105209906579554348) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 1103472078591655956) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986667575) (lf 7674674288259443916838) (lf 7986667575) (lf 7986667575))) (node (node (lf 14564139159) (lf 1026943869403299936) (lf 14564139159) (lf 14564139159)) (node (lf 125908377182403) (lf 8486529193584326639668) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690034775) (lf 1103500668310323256) (lf 53332690034775) (lf 53332690034775)) (lf 3211543)) (node (node (lf 8338730055520019054755) (lf 8486457122796149047324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129207314800843) (lf 1080987063388209210) (lf 129207314800843) (lf 129207314800843)) (node (lf 130307497435301) (lf 7305577262904345001996) (lf 130307497435301) (lf 130307497435301)) (lf 3211591))) (node (node (node (lf 1368199) (lf 3539321) (lf 1368199) (lf 1368199)) (node (lf 130304007577771) (lf 1026943867054456872) (lf 130304007577771) (lf 130304007577771)) (node (lf 6107619411) (lf 9150639022727563657306) (lf 6107619411) (lf 6107619411)) (node (lf 13503521126143666798638) (lf 6789167515727921758234) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 936845489248239752) (lf 128649974431755) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 66524279136309) (lf 8855473077860397006892) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709622509781) (lf 134701180551200) (lf 123709622509781) (lf 123709622509781)) (node (lf 9187586568371679461560) (lf 7231952432688632627242) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 120407060603027) (lf 1053968763756265483) (lf 120407060603027) (lf 120407060603027)) (node (lf 12027736550504854511622) (lf 1080976068271767606) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1008928926708973774) (lf 1103503968455868496) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3244321)) (node (node (lf 125906229436549) (lf 9150593952646429409308) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912724082885) (lf 8855401037858544992332) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108608413863) (lf 747674506507845644) (lf 128108608413863) (lf 128108608413863)) (lf 3260753)))) (node (node (node (node (lf 548869) (lf 3490139) (lf 548869) (lf 548869)) (node (lf 31338833174565) (lf 1116987273641295912) (lf 31338833174565) (lf 31338833174565)) (node (lf 1695823) (lf 9150548947436481200212) (lf 1695823) (lf 1695823)) (node (lf 13282196226605860044840) (lf 7969759128750899150860) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 112709673787525) (lf 125353386082344) (lf 112709673787525) (lf 112709673787525)) (node (lf 1450033) (lf 8486313016404165951532) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 1103458883646619656) (lf 117112149942421) (lf 117112149942421)) (node (lf 1085497268139327664) (lf 7674593222366639472676) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10182981059645083369476) (lf 1117004865827602443) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548465) (lf 8043699249423435006004) (lf 1548465) (lf 1548465)) (node (lf 1558297154224275530) (lf 1103509463061299236) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3318163) (lf 8560289150480558047288) (lf 3318163) (lf 3318163))) (node (node (lf 846763051944411276) (lf 8855211860285916020764) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15638077637) (lf 1035951066443415606) (lf 15638077637) (lf 15638077637)) (node (lf 6913040483) (lf 6789140484234552836104) (lf 6913040483) (lf 6913040483)) (lf 3178801))) (node (node (node (lf 1597587) (lf 3457383) (lf 1597587) (lf 1597587)) (node (lf 57728186064937) (lf 131948911968296) (lf 57728186064937) (lf 57728186064937)) (node (lf 14966972615) (lf 9150639019429028773972) (lf 14966972615) (lf 14966972615)) (node (lf 1630363545428901930) (lf 7969687075554907602964) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 253963) (lf 1035922479140667403) (lf 253963) (lf 253963)) (node (lf 3691405347) (lf 8412634126500250615852) (lf 3691405347) (lf 3691405347)) (node (lf 103367511432038939215151126) (lf 134699302109192) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1728691) (lf 8560262117887677497380) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 1080981567373705302) (lf 1237015) (lf 1237015)) (node (lf 15235375299) (lf 9150548929844295155764) (lf 15235375299) (lf 15235375299)) (node (lf 15101305051) (lf 1103509463463952426) (lf 15101305051) (lf 15101305051)) (lf 3260685)) (node (node (lf 2617548835) (lf 1053928081825644572) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 1026937269984591930) (lf 58829979623499) (lf 58829979623499)) (node (lf 57731139264581) (lf 7674737322161552801800) (lf 57731139264581) (lf 57731139264581)) (lf 3391803))) (node (node (node (lf 10000375941) (lf 3391859) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 1080980466318344232) (lf 1417261) (lf 1417261)) (node (lf 14027432081) (lf 8855491115348650704982) (lf 14027432081) (lf 14027432081)) (node (lf 15906676941) (lf 8560262110191096102934) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731785) (lf 1053941275965161483) (lf 2214731785) (lf 2214731785)) (node (lf 9002857885867424759956) (lf 8265123224305089069100) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076770979996205891734) (lf 1103509461987557396) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023655) (lf 828753598283710502) (lf 2023655) (lf 2023655))) (node (node (lf 14564139145) (lf 1053965467167572064) (lf 14564139145) (lf 14564139145)) (node (lf 15369674949) (lf 8634112153373526245428) (lf 15369674949) (lf 15369674949)) (node (lf 12913153249393756454942) (lf 1103496271069052996) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3326231)) (node (node (lf 24741763391493) (lf 8043744272225569259548) (lf 24741763391493) (lf 24741763391493)) (node (lf 1053962173398221003) (lf 1080990361923141690) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 9003074083391570215076) (lf 8191020978444014092300) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342663))) (node (node (node (lf 1188959098322862084) (lf 3383707) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 97318390243469) (lf 1117015860944044072) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 8855464099248444571744) (lf 14295916691) (lf 14295916691)) (node (lf 7584211049) (lf 8560262112390119358490) (lf 7584211049) (lf 7584211049))) (node (node (lf 1812127763) (lf 116553870163979) (lf 1812127763) (lf 1812127763)) (node (lf 16711622837) (lf 9150666019036560490540) (lf 16711622837) (lf 16711622837)) (node (lf 15101272279) (lf 134702522892320) (lf 15101272279) (lf 15101272279)) (node (lf 2007229) (lf 7969903260431649685546) (lf 2007229) (lf 2007229))) (node (node (lf 119857237680274) (lf 1080992560946429963) (lf 119857237680274) (lf 119857237680274)) (node (lf 14430101703) (lf 1026937269984591926) (lf 14430101703) (lf 14430101703)) (node (lf 6510338129) (lf 1103509466550960216) (lf 6510338129) (lf 6510338129)) (lf 3162407)) (node (node (lf 1026919682161262724) (lf 9150611967044938924060) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 121509793849541) (lf 8412724216084984234060) (lf 121509793849541) (lf 121509793849541)) (node (lf 9076843046387410583718) (lf 6125057699778824273932) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424597)))) (node (node (node (node (lf 286739) (lf 3277151) (lf 286739) (lf 286739)) (node (lf 26940786663433) (lf 1008905279020367912) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449747535) (lf 8412724220483030745172) (lf 7449747535) (lf 7449747535)) (node (lf 136905372803303) (lf 7453313345080875483148) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 95118293049477) (lf 128649974317067) (lf 95118293049477) (lf 95118293049477)) (node (lf 11216124826914795094032) (lf 954857684640120876) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9003002018649834406036) (lf 134699301470216) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 811091) (lf 7453250307880231714852) (lf 811091) (lf 811091))) (node (node (lf 99516339626131) (lf 1008922873824018516) (lf 99516339626131) (lf 99516339626131)) (node (lf 1597507) (lf 8855355988668131672116) (lf 1597507) (lf 1597507)) (node (lf 12765570287405265141786) (lf 1103483074916057126) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3514795) (lf 8560262138778398425162) (lf 3514795) (lf 3514795))) (node (node (lf 990895282651824268) (lf 7896017197248293535772) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 15637979273) (lf 1035953265466703926) (lf 15637979273) (lf 15637979273)) (node (lf 6913024035) (lf 8560027915313891016712) (lf 6913024035) (lf 6913024035)) (lf 3326257))) (node (node (node (lf 872488965) (lf 3391851) (lf 872488965) (lf 872488965)) (node (lf 89464347826474012186542088) (lf 123151745237032) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 62128917192781) (lf 8855419057754612645974) (lf 62128917192781) (lf 62128917192781)) (node (lf 129758144512202) (lf 8560027921910960783380) (lf 129758144512202) (lf 129758144512202))) (node (node (lf 647199) (lf 1116987273641295883) (lf 647199) (lf 647199)) (node (lf 1482805) (lf 7896161321232462676012) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 1103472078054785036) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007253) (lf 7969759143044550311974) (lf 2007253) (lf 2007253))) (node (node (lf 84023517546408279781031942) (lf 1008926169741606923) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 55531042021381) (lf 8634058110177997701172) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101305045) (lf 1103492971191943216) (lf 15101305045) (lf 15101305045)) (lf 3260687)) (node (node (lf 11476967587) (lf 1080949679992553500) (lf 11476967587) (lf 11476967587)) (node (lf 113813212455107) (lf 1026938369496236090) (lf 113813212455107) (lf 113813212455107)) (node (lf 1603338648727339044) (lf 5682263784414951669772) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3522875))) (node (node (node (lf 13221666949) (lf 3539315) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 1080981565829988392) (lf 26941055082509) (lf 26941055082509)) (node (lf 16175079633) (lf 8634085152666482901082) (lf 16175079633) (lf 16175079633)) (node (lf 62129856929895) (lf 6125057707475405668378) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5436088337) (lf 1116991672695062580) (lf 5436088337) (lf 5436088337)) (node (lf 11437233557518980268054) (lf 8412724198492798189612) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 53332287348821) (lf 1103489670912180246) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121032793) (lf 909818391576526886) (lf 8121032793) (lf 8121032793))) (node (node (lf 972878684649324680) (lf 1080987063388209163) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 117111747289221) (lf 9150639001836842729524) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025195727) (lf 134703328641092) (lf 123710025195727) (lf 123710025195727)) (lf 3375389)) (node (node (lf 55528894341157) (lf 9150548916650155622428) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921925) (lf 1117024657037197370) (lf 44535388921925) (lf 44535388921925)) (node (lf 61029942616135) (lf 6051225687487578062860) (lf 61029942616135) (lf 61029942616135)) (lf 3375437))) (node (node (node (lf 1122437) (lf 1080949681536499740) (lf 1122437) (lf 1122437)) (node (lf 6936768500368374268044) (lf 1080990361923141672) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698569923) (lf 9150621011627589025888) (lf 14698569923) (lf 14698569923)) (node (lf 7584210993) (lf 1044925280483049504) (lf 7584210993) (lf 7584210993))) (node (node (lf 14161191059) (lf 126450682773515) (lf 14161191059) (lf 14161191059)) (node (lf 172627285393450) (lf 1008905279020384308) (lf 172627285393450) (lf 172627285393450)) (node (lf 16711885015) (lf 134704670638112) (lf 16711885015) (lf 16711885015)) (node (lf 134156258083004) (lf 8560118009296671146032) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 18143888236557) (lf 1117024657037197323) (lf 18143888236557) (lf 18143888236557)) (node (lf 8486466157489704943750) (lf 981902372551442486) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 53332287299617) (lf 5460866824533992112136) (lf 53332287299617) (lf 53332287299617)) (lf 3326247)) (node (node (lf 30239724216359) (lf 9150638988642703196188) (lf 30239724216359) (lf 30239724216359)) (node (lf 130305886871693) (lf 9150593979034708475980) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129454243941) (lf 7453223273088327909388) (lf 62129454243941) (lf 62129454243941)) (lf 3359063)))) (node (node (node (node (lf 1106053) (lf 3375461) (lf 1106053) (lf 1106053)) (node (lf 57727112241161) (lf 1116991671687872552) (lf 57727112241161) (lf 57727112241161)) (node (lf 6375989319) (lf 9150593983432754987092) (lf 6375989319) (lf 6375989319)) (node (lf 16175145189) (lf 8191264172823892541452) (lf 16175145189) (lf 16175145189))) (node (node (lf 774704907479523460) (lf 810742494416699403) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16174686353) (lf 1026915279751790636) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 1103478674856214536) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 6789194542823244169252) (lf 2023669) (lf 2023669))) (node (node (lf 14295474325) (lf 1053958868151468043) (lf 14295474325) (lf 14295474325)) (node (lf 13356277955) (lf 8412670159695316156468) (lf 13356277955) (lf 13356277955)) (node (lf 122610245066955) (lf 1103496269055787046) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211529) (lf 1044953868188581976) (lf 3211529) (lf 3211529))) (node (node (lf 2080595991) (lf 8633886960198017777692) (lf 2080595991) (lf 2080595991)) (node (lf 15638143113) (lf 1117019159478976566) (lf 15638143113) (lf 15638143113)) (node (lf 15369789603) (lf 6789149491433807593480) (lf 15369789603) (lf 15369789603)) (lf 3473717))) (node (node (node (lf 1409392645) (lf 3539307) (lf 1409392645) (lf 1409392645)) (node (lf 58827831894059) (lf 1008918473160097832) (lf 58827831894059) (lf 58827831894059)) (node (lf 12396716473473078771728) (lf 8634085150467459645526) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 129207784521898) (lf 8560262109091584475156) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1695889) (lf 954862082686615563) (lf 1695889) (lf 1695889)) (node (lf 1387137825643986964) (lf 8486457131592242069548) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 118211661586583) (lf 1103489670241091596) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 8560081975002093977638) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416376981) (lf 1080983766396960858) (lf 12416376981) (lf 12416376981)) (node (lf 14295802051) (lf 8486511179185817124916) (lf 14295802051) (lf 14295802051)) (node (lf 14832803997) (lf 134701986463792) (lf 14832803997) (lf 14832803997)) (lf 3227925)) (node (node (lf 12013854883) (lf 7896161312436369653788) (lf 12013854883) (lf 12013854883)) (node (lf 129206375243971) (lf 1080983764853276730) (lf 129206375243971) (lf 129206375243971)) (node (lf 128108474425509) (lf 6272559594774731063308) (lf 128108474425509) (lf 128108474425509)) (lf 3195205))) (node (node (node (lf 319495) (lf 3424633) (lf 319495) (lf 319495)) (node (lf 1351104630041640972) (lf 1035947767908483112) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8855446076609906966672) (lf 8855464095949909688410) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 61030076833871) (lf 6789149501329412243482) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14026940557) (lf 123151745204235) (lf 14026940557) (lf 14026940557)) (node (lf 11437512781245968597014) (lf 9150593961442522431532) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1549291054346977364) (lf 134700509429786) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 136904835801273) (lf 8560289140584953397286) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 50031738724379) (lf 1053967664244621323) (lf 50031738724379) (lf 50031738724379)) (node (lf 1630279) (lf 123151745237046) (lf 1630279) (lf 1630279)) (node (lf 122610245099727) (lf 134703462858822) (lf 122610245099727) (lf 122610245099727)) (lf 3490077)) (node (node (lf 125906229436579) (lf 8412724189696705167388) (lf 125906229436579) (lf 125906229436579)) (node (lf 1495239061920104516) (lf 8855392030659290234956) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 108203214782563847118798886) (lf 7231817308207136849932) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539277))) (node (node (node (lf 352267) (lf 94560953106443) (lf 352267) (lf 352267)) (node (lf 8707709974640019669132) (lf 1117024657037197352) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933972369477) (lf 8855473108646722584676) (lf 48933972369477) (lf 48933972369477)) (node (lf 7583965233) (lf 1044926379994693664) (lf 7583965233) (lf 7583965233))) (node (node (lf 12013756563) (lf 136348502523962) (lf 12013756563) (lf 12013756563)) (node (lf 1414162721943142426) (lf 1080962874132054068) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1777877) (lf 1103475378200330276) (lf 1777877) (lf 1777877)) (node (lf 991329) (lf 972874283917967408) (lf 991329) (lf 991329))) (node (node (lf 1279039888305635340) (lf 954848888546983964) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13356277897) (lf 1053959967663112246) (lf 13356277897) (lf 13356277897)) (node (lf 123710025212113) (lf 8559919828922833928200) (lf 123710025212113) (lf 123710025212113)) (lf 3162411)) (node (node (lf 88858040197222780681601030) (lf 954857684640038952) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121509793800333) (lf 9150621000632472748108) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454243881) (lf 738667312084975628) (lf 62129454243881) (lf 62129454243881)) (lf 3211609))))) (node (node (node (node (node (lf 90117) (lf 3391835) (lf 90117) (lf 90117)) (node (lf 15436406918) (lf 1035922479140667432) (lf 15436406918) (lf 15436406918)) (node (lf 8707854109071898132620) (lf 8412679184486756958292) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66528037642281) (lf 8560036924712169029644) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 81000833945388945089052676) (lf 112155286634507) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 8043591158634331406380) (lf 3154468903) (lf 3154468903)) (node (lf 1531270608053633044) (lf 9150639029324633423974) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 132506990739632) (lf 6494001601647080685604) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 46732801187861) (lf 1053954470104891403) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058205) (lf 1080962874132086836) (lf 12685058205) (lf 12685058205)) (node (lf 2040025) (lf 1103492970386636836) (lf 2040025) (lf 2040025)) (node (lf 3227907) (lf 891813888671662136) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230797) (lf 1116978477548240924) (lf 121506572230797) (lf 121506572230797)) (node (lf 14564253833) (lf 1080983764853276726) (lf 14564253833) (lf 14564253833)) (node (lf 123709958062288) (lf 1044909887320227848) (lf 123709958062288) (lf 123709958062288)) (lf 3457325))) (node (node (node (lf 1335431) (lf 3539301) (lf 1335431) (lf 1335431)) (node (lf 57728185999397) (lf 125351036895272) (lf 57728185999397) (lf 57728185999397)) (node (lf 14966989007) (lf 8855473099850629562452) (lf 14966989007) (lf 14966989007)) (node (lf 61030076604459) (lf 6789095454835348815892) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 139275) (lf 1008900883591462956) (lf 139275) (lf 139275)) (node (lf 3557187619) (lf 1080958476085575724) (lf 3557187619) (lf 3557187619)) (node (lf 52232641372183) (lf 1103496267042521096) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023603) (lf 8191183121224739258404) (lf 2023603) (lf 2023603))) (node (node (lf 117110136348821) (lf 1008923973335646294) (lf 117110136348821) (lf 117110136348821)) (node (lf 14161600707) (lf 8412679166894570913844) (lf 14161600707) (lf 14161600707)) (node (lf 999920078253801626) (lf 1103489672254357546) (lf 999920078253801626) (lf 999920078253801626)) (lf 3178765)) (node (node (lf 1297089471455674384) (lf 963856087936057372) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1044953874766020744) (lf 1117004865827602490) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 15772442787) (lf 6789194527430081380360) (lf 15772442787) (lf 15772442787)) (lf 3424567))) (node (node (node (lf 4630814725) (lf 3342703) (lf 4630814725) (lf 4630814725)) (node (lf 15704883371) (lf 1026937269984591912) (lf 15704883371) (lf 15704883371)) (node (lf 16174948559) (lf 9150611998930776129622) (lf 16174948559) (lf 16174948559)) (node (lf 16175177957) (lf 8560036930209727168534) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731789) (lf 1026919677798285323) (lf 2214731789) (lf 2214731789)) (node (lf 103916265447589) (lf 8412679162496524402732) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571270) (lf 1103473178103300116) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2040055) (lf 7969822193439333613606) (lf 2040055) (lf 2040055))) (node (node (lf 12416360585) (lf 1026943867054456843) (lf 12416360585) (lf 12416360585)) (node (lf 14295867589) (lf 8634103146174271488052) (lf 14295867589) (lf 14295867589)) (node (lf 53332690001951) (lf 1103509464403476536) (lf 53332690001951) (lf 53332690001951)) (lf 3227927)) (node (node (lf 1351717) (lf 8634031075386093895708) (lf 1351717) (lf 1351717)) (node (lf 129207314768067) (lf 1117015860944044090) (lf 129207314768067) (lf 129207314768067)) (node (lf 9003074085041039229124) (lf 7453151215494289850380) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227975))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 1035951066443415592) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430150867) (lf 9150666044325327929434) (lf 14430150867) (lf 14430150867)) (node (lf 13503521126143398363182) (lf 7969759136447480545306) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1204243) (lf 131950455947318) (lf 1204243) (lf 1204243)) (node (lf 66524279136297) (lf 9150620983040286703660) (lf 66524279136297) (lf 66524279136297)) (node (lf 14564384981) (lf 134701314785312) (lf 14564384981) (lf 14564384981)) (node (lf 1121530463204868280) (lf 7453313361573549899818) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10470252690) (lf 1080990361923141643) (lf 10470252690) (lf 10470252690)) (node (lf 98531217821735768159698950) (lf 1117004865827602486) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1843297) (lf 1103509466014089296) (lf 1843297) (lf 1843297)) (lf 3277089)) (node (node (lf 810742502000967812) (lf 8486529180390187106332) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 121510062301387) (lf 9150548943038434689100) (lf 121510062301387) (lf 121510062301387)) (node (lf 1108013067185963206) (lf 828739301008474124) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3342673)))) (node (node (node (node (lf 155659) (lf 3539291) (lf 155659) (lf 155659)) (node (lf 22542605918217) (lf 954862082686615592) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465227) (lf 8412697198885266473044) (lf 5436465227) (lf 5436465227)) (node (lf 132506789404901) (lf 7453277316283856453644) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 95118293082253) (lf 125351036780555) (lf 95118293082253) (lf 95118293082253)) (node (lf 62125695672361) (lf 8855247897879028072492) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311307415701) (lf 1103463281693196296) (lf 119311307415701) (lf 119311307415701)) (node (lf 974947) (lf 7969741127546529169444) (lf 974947) (lf 974947))) (node (node (lf 10537312403) (lf 963886874261880839) (lf 10537312403) (lf 10537312403)) (node (lf 1515697) (lf 8265060178308352278580) (lf 1515697) (lf 1515697)) (node (lf 1558297154224275482) (lf 134701181157412) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326211) (lf 1044936276002537528) (lf 3326211) (lf 3326211))) (node (node (lf 990878240020267148) (lf 9150359765465805717532) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14027366537) (lf 1053965465221333046) (lf 14027366537) (lf 14027366537)) (node (lf 7181475939) (lf 7231862342004387381256) (lf 7181475939) (lf 7181475939)) (lf 3211569))) (node (node (node (lf 1597603) (lf 3539303) (lf 1597603) (lf 1597603)) (node (lf 57727649128457) (lf 136347495350312) (lf 57727649128457) (lf 57727649128457)) (node (lf 999913480378728646) (lf 9150666041026793046100) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1630361895557480490) (lf 828743699054985236) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 385035) (lf 1053936877918584843) (lf 385035) (lf 385035)) (node (lf 12148170915) (lf 8633995055385167888428) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748167) (lf 1103463281961631756) (lf 119311441748167) (lf 119311441748167)) (node (lf 1108019663920054450) (lf 8560289139485441769508) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 47830836371475) (lf 1117010364392734806) (lf 47830836371475) (lf 47830836371475)) (node (lf 8338874188302428700867) (lf 8265123228703135580212) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832853205) (lf 134701583810602) (lf 14832853205) (lf 14832853205)) (lf 3326221)) (node (node (lf 2885984291) (lf 1080949679992520732) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 1080980466318344250) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 55531981545509) (lf 8560226073697495678984) (lf 55531981545509) (lf 55531981545509)) (lf 3440955))) (node (node (node (lf 11074117765) (lf 3424627) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 1117009263874179112) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353741) (lf 9150639020528540401750) (lf 132506252353741) (lf 132506252353741)) (node (lf 15906676909) (lf 828746997589868570) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473609) (lf 1080962875676033076) (lf 3288473609) (lf 3288473609)) (node (lf 9002857884217955877012) (lf 8412697176895033917484) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061472918) (lf 134700240994326) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023639) (lf 7305793449980110340134) (lf 2023639) (lf 2023639))) (node (node (lf 101165137297544) (lf 1053965465221333003) (lf 101165137297544) (lf 101165137297544)) (node (lf 14295801989) (lf 8855473082258443518004) (lf 14295801989) (lf 14295801989)) (node (lf 12913153249393488019486) (lf 1103500669115629636) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3162395)) (node (node (lf 55528357437477) (lf 8265105201110486532124) (lf 55528357437477) (lf 55528357437477)) (node (lf 1053962173263995074) (lf 1117019159478976570) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 9003074085041038983332) (lf 8559955859918876213260) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3162443))) (node (node (node (lf 9740061023700435124228) (lf 126452897726475) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130304007577741) (lf 1035953265466703912) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698602707) (lf 9150612004428334268512) (lf 14698602707) (lf 14698602707)) (node (lf 62129856913489) (lf 747687700647411744) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10134659219) (lf 119852807700491) (lf 10134659219) (lf 10134659219)) (node (lf 16711622837) (lf 98959939256372) (lf 16711622837) (lf 16711622837)) (node (lf 15101272279) (lf 134703328296992) (lf 15101272279) (lf 15101272279)) (node (lf 1941725) (lf 8191264189316566958122) (lf 1941725) (lf 1941725))) (node (node (lf 14631002258) (lf 1117021359509012586) (lf 14631002258) (lf 14631002258)) (node (lf 15503843527) (lf 1053958868151468086) (lf 15503843527) (lf 15503843527)) (node (lf 53332689952801) (lf 134704670818392) (lf 53332689952801) (lf 53332689952801)) (lf 3227943)) (node (node (lf 8412526040113556504708) (lf 8855473069064303984668) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886871749) (lf 8486511192379956658252) (lf 130305886871749) (lf 130305886871749)) (node (lf 1108013067185733798) (lf 6272631652368769122316) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3473749)))) (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (node (lf 57727649128487) (lf 1026919677798285352) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302214727) (lf 8486511196778003169364) (lf 5302214727) (lf 5302214727)) (node (lf 16175145191) (lf 7674674273965792755724) (lf 16175145191) (lf 16175145191))) (node (node (lf 112710479093893) (lf 131948911853579) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879686289) (lf 963864884029079596) (lf 11879686289) (lf 11879686289)) (node (lf 9002984002601856041108) (lf 1103472077786349576) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 811059) (lf 7674611236765148987428) (lf 811059) (lf 811059))) (node (node (lf 117110136283283) (lf 1008922871206674443) (lf 117110136283283) (lf 117110136283283)) (node (lf 4765294659) (lf 9150503893848021368884) (lf 4765294659) (lf 4765294659)) (node (lf 122610379350219) (lf 1103489671985922086) (lf 122610379350219) (lf 122610379350219)) (node (lf 3547567) (lf 1044946171607187530) (lf 3547567) (lf 3547567))) (node (node (lf 2214846491) (lf 8043591149838238384156) (lf 2214846491) (lf 2214846491)) (node (lf 15638143185) (lf 1080989262411497526) (lf 15638143185) (lf 15638143185)) (node (lf 15504023779) (lf 738665113061720072) (lf 15504023779) (lf 15504023779)) (lf 3375413))) (node (node (node (lf 1409359877) (lf 3441003) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 125351036928040) (lf 1400875) (lf 1400875)) (node (lf 62128917192721) (lf 9150566962934502342742) (lf 62128917192721) (lf 62128917192721)) (node (lf 129758144512170) (lf 6789149498030877360148) (lf 129758144512170) (lf 129758144512170))) (node (node (lf 647215) (lf 98959670804491) (lf 647215) (lf 647215)) (node (lf 1387139475112869924) (lf 8043735273822407524396) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 119311441649815) (lf 1103473177566429196) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007221) (lf 8560054953404329705510) (lf 2007221) (lf 2007221))) (node (node (lf 14429642899) (lf 1026940568519524363) (lf 14429642899) (lf 14429642899)) (node (lf 11953868503918561476612) (lf 8855419039062914973748) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15101305037) (lf 1103496269726875696) (lf 15101305037) (lf 15101305037)) (lf 3293455)) (node (node (lf 12013838499) (lf 1116978477548388380) (lf 12013838499) (lf 12013838499)) (node (lf 120410416455883) (lf 1080981565829988410) (lf 120410416455883) (lf 120410416455883)) (node (lf 13134550210374361710628) (lf 666609712812425228) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3350935))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 1351106279510458404) (lf 1117010363385823272) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15101206673) (lf 8855446081551400173658) (lf 15101206673) (lf 15101206673)) (node (lf 62129856929839) (lf 6272631660065350516762) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5436219409) (lf 1116991671687872523) (lf 5436219409) (lf 5436219409)) (node (lf 11437512781245968695334) (lf 8486511174787770613804) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 66526426882133) (lf 1103496267982045206) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121032761) (lf 8560226090190170095654) (lf 8121032761) (lf 8121032761))) (node (node (lf 118759605059720) (lf 1117015861950873696) (lf 118759605059720) (lf 118759605059720)) (node (lf 125907840311429) (lf 9150666023434607001652) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101321435) (lf 1103496271203270726) (lf 15101321435) (lf 15101321435)) (lf 3391773)) (node (node (lf 88255274378863047984037892) (lf 8412697168098940895260) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388921869) (lf 7896161338824648720460) (lf 44535388921869) (lf 44535388921869)) (node (lf 61029942616103) (lf 6272586616372495335436) (lf 61029942616103) (lf 61029942616103)) (lf 3440973))) (node (node (node (lf 1187977) (lf 1080949679992307723) (lf 1187977) (lf 1187977)) (node (lf 8707709976289488486564) (lf 1117019159478976552) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698569875) (lf 8855491120846208843872) (lf 14698569875) (lf 14698569875)) (node (lf 62129856716849) (lf 765703198936973344) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403111059) (lf 128649974464523) (lf 10403111059) (lf 10403111059)) (node (lf 172627285393434) (lf 1026919677798301748) (lf 172627285393434) (lf 172627285393434)) (node (lf 15101272277) (lf 134705073340448) (lf 15101272277) (lf 15101272277)) (node (lf 2023647) (lf 891809490625151024) (lf 2023647) (lf 2023647))) (node (node (lf 15944730714125) (lf 774704900767809564) (lf 15944730714125) (lf 15944730714125)) (node (lf 14027382981) (lf 1008923970718318646) (lf 14027382981) (lf 14027382981)) (node (lf 6510288929) (lf 6051162634893771505672) (lf 6510288929) (lf 6510288929)) (lf 3408169)) (node (node (lf 56628003282983) (lf 9150666010240467468316) (lf 56628003282983) (lf 56628003282983)) (node (lf 114912724033677) (lf 8855464088253328293964) (lf 114912724033677) (lf 114912724033677)) (node (lf 66527500755045) (lf 7674584201973245181964) (lf 66527500755045) (lf 66527500755045)) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 1204357) (lf 1204357)) (node (lf 31339370061861) (lf 3892756520) (lf 31339370061861) (lf 31339370061861)) (node (lf 7449731143) (lf 8486529211176512684116) (lf 7449731143) (lf 7449731143)) (node (lf 16712016101) (lf 8560199054298754662412) (lf 16712016101) (lf 16712016101))) (node (node (lf 918820095555379332) (lf 94561892663307) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 131953275011216) (lf 1080958476085542956) (lf 131953275011216) (lf 131953275011216)) (node (lf 52232775721031) (lf 1103483072902791176) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007267) (lf 7674638258362913259556) (lf 2007267) (lf 2007267))) (node (node (lf 12147925125) (lf 1080980467862077524) (lf 12147925125) (lf 12147925125)) (node (lf 13624713411) (lf 8634031088580233429044) (lf 13624713411) (lf 13624713411)) (node (lf 122610245066907) (lf 1103500667102363686) (lf 122610245066907) (lf 122610245066907)) (lf 3227913)) (node (node (lf 6375596059) (lf 8855247889082935050268) (lf 6375596059) (lf 6375596059)) (node (lf 1044953874766020804) (lf 1080992560946430006) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 15772475619) (lf 7231871349203642138632) (lf 15772475619) (lf 15772475619)) (lf 3506485))) (node (node (node (lf 2483134469) (lf 3162479) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 1080976068271767592) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448525) (lf 8855446079352376918102) (lf 14027448525) (lf 14027448525)) (node (lf 16175177963) (lf 6125057705276382412822) (lf 16175177963) (lf 16175177963))) (node (node (lf 1695879) (lf 981883680853491723) (lf 1695879) (lf 1695879)) (node (lf 1387139475112755220) (lf 8634031084182186917932) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 135804653068487) (lf 1103496267310956556) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147447) (lf 7231952430489609371686) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563860629) (lf 1080983764853276683) (lf 14563860629) (lf 14563860629)) (node (lf 15369543875) (lf 8634085131775761973300) (lf 15369543875) (lf 15369543875)) (node (lf 14832738461) (lf 1103489673193881656) (lf 14832738461) (lf 14832738461)) (lf 3277077)) (node (node (lf 15235080355) (lf 8043735265026314502172) (lf 15235080355) (lf 15235080355)) (node (lf 129207314784459) (lf 1117012562409111610) (lf 129207314784459) (lf 129207314784459)) (node (lf 125909316706469) (lf 6493920523659648335884) (lf 125909316706469) (lf 125909316706469)) (lf 3227973))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (node (lf 1351106279510409228) (lf 1053962166686400552) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1728595) (lf 9150612001129799385178) (lf 1728595) (lf 1728595)) (node (lf 61030076833839) (lf 7231871359099246788634) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 11879456905) (lf 125351036895243) (lf 11879456905) (lf 11879456905)) (node (lf 11437512780695877238806) (lf 8855464070661142249516) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1549304248486510676) (lf 1103472078994309146) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 1121531563521933528) (lf 1044926380397887526) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 50031738740763) (lf 1080989262411497483) (lf 50031738740763) (lf 50031738740763)) (node (lf 12027664488512300269574) (lf 131948912001078) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 14967070935) (lf 1103496271471706186) (lf 14967070935) (lf 14967070935)) (lf 3522845)) (node (node (lf 99517413499013) (lf 8486511165991677591580) (lf 99517413499013) (lf 99517413499013)) (node (lf 1495239061920104460) (lf 9150539935839179931724) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 108203214755541699262988326) (lf 7453178237092054122508) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3178833))) (node (node (node (lf 614411) (lf 98965106622504) (lf 614411) (lf 614411)) (node (lf 8707709976289488437388) (lf 810742494550982700) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 46734814781461) (lf 9150621013826612281444) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507057856721) (lf 909820588183601184) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161240211) (lf 136347495383051) (lf 14161240211) (lf 14161240211)) (node (lf 1548469) (lf 1116991671687888948) (lf 1548469) (lf 1548469)) (node (lf 16711885013) (lf 1103478676735262756) (lf 16711885013) (lf 16711885013)) (node (lf 925793) (lf 7453367412465659838520) (lf 925793) (lf 925793))) (node (node (lf 1279038238836817932) (lf 1008892084880736284) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14564335815) (lf 1080981565829988406) (lf 14564335815) (lf 14564335815)) (node (lf 123710025179345) (lf 8559955857719852957704) (lf 123710025179345) (lf 123710025179345)) (lf 3195179)) (node (node (lf 88859811084653856798556166) (lf 963864884028997672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130305886822541) (lf 8855491109851092566092) (lf 130305886822541) (lf 130305886822541)) (node (lf 66527500754985) (lf 6272640659568023879692) (lf 66527500754985) (lf 66527500754985)) (lf 3227993))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 155653) (lf 155653)) (node (lf 126455045701766) (lf 1053936877918584872) (lf 126455045701766) (lf 126455045701766)) (node (lf 8707854107422429315212) (lf 8634040113371674230868) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13282160193960349040680) (lf 6789167508031340363788) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 81000834017446539126980612) (lf 123154362794024) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 8264952087519248678956) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522401300) (lf 9150666050922397696102) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 132506990543024) (lf 6789149506826970382372) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 10182836931262867980292) (lf 1080976068271767563) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12684992669) (lf 1116991671687921716) (lf 12684992669) (lf 12684992669)) (node (lf 1794139) (lf 1103496268921569316) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 7674755362948341383224) (lf 3260675) (lf 3260675))) (node (node (lf 103914386137229) (lf 8264916049926136627228) (lf 103914386137229) (lf 103914386137229)) (node (lf 15637995657) (lf 1117012562409111606) (lf 15637995657) (lf 15637995657)) (node (lf 123709823844560) (lf 6125057697579801018376) (lf 123709823844560) (lf 123709823844560)) (lf 3506477))) (node (node (node (lf 1597575) (lf 3359079) (lf 1597575) (lf 1597575)) (node (lf 57727112224777) (lf 126450682740776) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893198023) (lf 9150621005030519259220) (lf 13893198023) (lf 13893198023)) (node (lf 1630363545429098570) (lf 7231817312605183361044) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 385041) (lf 1008900880973791243) (lf 385041) (lf 385041)) (node (lf 3557187603) (lf 1116987273641410604) (lf 3557187603) (lf 3557187603)) (node (lf 65426780905495) (lf 1103500665089097736) (lf 65426780905495) (lf 65426780905495)) (node (lf 1859795) (lf 8560118002699601379364) (lf 1859795) (lf 1859795))) (node (node (lf 117110136283269) (lf 1035945568885194763) (lf 117110136283269) (lf 117110136283269)) (node (lf 15235342531) (lf 8634040095779488186420) (lf 15235342531) (lf 15235342531)) (node (lf 990912328639266970) (lf 1103490771766001706) (lf 990912328639266970) (lf 990912328639266970)) (lf 3195149)) (node (node (lf 1297089471455658000) (lf 1008892084880850972) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 1044953874766004360) (lf 963886874261880890) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 8634112179769926238370) (lf 8560081958509419560968) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3522871))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (node (lf 128654404575394) (lf 1035944469373550632) (lf 128654404575394) (lf 128654404575394)) (node (lf 15101206733) (lf 8855473100950141190230) (lf 15101206733) (lf 15101206733)) (node (lf 16175177933) (lf 8560081966206000955414) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288473613) (lf 1035926877187244043) (lf 3288473613) (lf 3288473613)) (node (lf 101716973625493) (lf 8855401020266358947884) (lf 101716973625493) (lf 101716973625493)) (node (lf 8191327264458147414166) (lf 1103478675661520916) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130791) (lf 8191183122324250886182) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563844233) (lf 1035951068658057312) (lf 14563844233) (lf 14563844233)) (node (lf 15369609413) (lf 8855464075059188760628) (lf 15369609413) (lf 15369609413)) (node (lf 12913153249393756520526) (lf 134702523334712) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3277079)) (node (node (lf 55528894275619) (lf 8855392004271011168284) (lf 55528894275619) (lf 55528894275619)) (node (lf 981897982156300482) (lf 1080989262411497530) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 9003074085041039229092) (lf 7674512144379207122956) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260743))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 130303739125925) (lf 1053965465221333032) (lf 130303739125925) (lf 130303739125925)) (node (lf 14698586323) (lf 8486529217773582450784) (lf 14698586323) (lf 14698586323)) (node (lf 13503516619794991923246) (lf 8560117997202043240474) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1543675923) (lf 136348502523958) (lf 1543675923) (lf 1543675923)) (node (lf 66524279119913) (lf 8855491092258906521644) (lf 66524279119913) (lf 66524279119913)) (node (lf 136903762043093) (lf 134701583253536) (lf 136903762043093) (lf 136903762043093)) (node (lf 2007277) (lf 8560118005998136262698) (lf 2007277) (lf 2007277))) (node (node (lf 119857237680274) (lf 1117019160485757030) (lf 119857237680274) (lf 119857237680274)) (node (lf 14430036163) (lf 963886874261880886) (lf 14430036163) (lf 14430036163)) (node (lf 53332690018385) (lf 134704133947472) (lf 53332690018385) (lf 53332690018385)) (lf 3326241)) (node (node (lf 1026919682631049378) (lf 8634103132980131954716) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 130306155323595) (lf 8855419052257054507084) (lf 130306155323595) (lf 130306155323595)) (node (lf 1108013067185963174) (lf 882782497342226444) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3375445)))) (node (node (node (node (lf 286731) (lf 3162463) (lf 286731) (lf 286731)) (node (lf 57727112241189) (lf 963869282075574312) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465223) (lf 8855419056655101018196) (lf 5436465223) (lf 5436465223)) (node (lf 136904835916005) (lf 7969786150348663422988) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 112710479126669) (lf 126452897726504) (lf 112710479126669) (lf 112710479126669)) (node (lf 11215841098488869093392) (lf 9150395803058917769260) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510330671253) (lf 1103464381204840456) (lf 121510330671253) (lf 121510330671253)) (node (lf 974931) (lf 8560036937906308562980) (lf 974931) (lf 974931))) (node (node (lf 12147925139) (lf 963886877550231636) (lf 12147925139) (lf 12147925139)) (node (lf 12685090993) (lf 8412634130898297126964) (lf 12685090993) (lf 12685090993)) (node (lf 1558297154224209946) (lf 1103475378334548006) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3350935) (lf 8560199086184591867974) (lf 3350935) (lf 3350935))) (node (node (lf 990895282651873428) (lf 810733698457960476) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 15638143173) (lf 1080987063388209206) (lf 15638143173) (lf 15638143173)) (node (lf 7181492323) (lf 7305649318299359805448) (lf 7181492323) (lf 7181492323)) (lf 3244337))) (node (node (node (lf 873787397950718084) (lf 3309929) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 57728185999369) (lf 116553870164008) (lf 57728185999369) (lf 57728185999369)) (node (lf 1712209) (lf 8265123247394833252438) (lf 1712209) (lf 1712209)) (node (lf 130307900137643) (lf 882786895388737556) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 647179) (lf 1080958476085461003) (lf 647179) (lf 647179)) (node (lf 12148170899) (lf 8855355984270085161004) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 1103466580496564236) (lf 122610110881991) (lf 122610110881991)) (node (lf 2040053) (lf 6789167522324991524902) (lf 2040053) (lf 2040053))) (node (node (lf 10256632915856606773254) (lf 1117010363385823243) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1613893) (lf 8412697181293080428596) (lf 1613893) (lf 1613893)) (node (lf 14832853197) (lf 1103489672657010736) (lf 14832853197) (lf 14832853197)) (lf 3162383)) (node (node (lf 2886000675) (lf 1116978477548355612) (lf 2886000675) (lf 2886000675)) (node (lf 99740291179273090748661770) (lf 1117009263874179130) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 57731139018789) (lf 8560289124092278980616) (lf 57731139018789) (lf 57731139018789)) (lf 3473723))) (node (node (node (lf 13221601413) (lf 3473779) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 1008923970718318632) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085556881) (lf 9150666042126304673878) (lf 123709085556881) (lf 123709085556881)) (node (lf 15906480301) (lf 882790193923620890) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957257) (lf 1080962874132037643) (lf 5435957257) (lf 5435957257)) (node (lf 9002857885867424645268) (lf 8855419034664868462636) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 1103472078725873686) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 7453376409769309945894) (lf 16577781975) (lf 16577781975))) (node (node (lf 118757323341960) (lf 1080987063388209159) (lf 118757323341960) (lf 118757323341960)) (node (lf 15369543813) (lf 9150620987438333214772) (lf 15369543813) (lf 15369543813)) (node (lf 12913148743045081579550) (lf 1103503967650562116) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3195163)) (node (node (lf 29139809902597) (lf 8412679153700431380508) (lf 29139809902597) (lf 29139809902597)) (node (lf 1053962173398212802) (lf 1080992560946430010) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1892455) (lf 666609718046916620) (lf 1892455) (lf 1892455)) (lf 3195211))) (node (node (node (lf 1188972292462395396) (lf 85765799510027) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 103915460010125) (lf 1080989262411497512) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430134467) (lf 8634112177562782056544) (lf 14430134467) (lf 14430134467)) (node (lf 62129856913457) (lf 765702099425329184) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10403094675) (lf 123154362794042) (lf 10403094675) (lf 10403094675)) (node (lf 2039993) (lf 954862082686631988) (lf 2039993) (lf 2039993)) (node (lf 16711885015) (lf 134703462531104) (lf 16711885015) (lf 16711885015)) (node (lf 1941693) (lf 8560199070791429079082) (lf 1941693) (lf 1941693))) (node (node (lf 1286173) (lf 1117021358502264843) (lf 1286173) (lf 1286173)) (node (lf 15503909063) (lf 1080980466318344246) (lf 15503909063) (lf 15503909063)) (node (lf 6510338081) (lf 1103509466953613406) (lf 6510338081) (lf 6510338081)) (lf 3260711)) (node (node (lf 1026919682631049348) (lf 9150620974244193681436) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 112713566560397) (lf 8634085144969901506636) (lf 112713566560397) (lf 112713566560397)) (node (lf 1108012517094375590) (lf 6789140486433576091660) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3490133)))) (node (node (node (node (lf 548899) (lf 3342687) (lf 548899) (lf 548899)) (node (lf 31338833174537) (lf 1035926877187244072) (lf 31338833174537) (lf 31338833174537)) (node (lf 6375989323) (lf 8634085149367948017748) (lf 6375989323) (lf 6375989323)) (node (lf 16712016103) (lf 8560117989505461846028) (lf 16712016103) (lf 16712016103))) (node (node (lf 112711552835717) (lf 136348502523944) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686381) (lf 981879282806997036) (lf 16174686381) (lf 16174686381)) (node (lf 9003002017000365523092) (lf 1103473177297993736) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 679987) (lf 7969759141945038684196) (lf 679987) (lf 679987))) (node (node (lf 10537312389) (lf 1026937269984591883) (lf 10537312389) (lf 10537312389)) (node (lf 5033730115) (lf 7896161325630509187124) (lf 5033730115) (lf 5033730115)) (node (lf 122610379350171) (lf 1103490771497566246) (lf 122610379350171) (lf 122610379350171)) (node (lf 3383707) (lf 8560262142076933308496) (lf 3383707) (lf 3383707))) (node (node (lf 2214846487) (lf 8264952078723155656732) (lf 2214846487) (lf 2214846487)) (node (lf 14564335753) (lf 1117018059967332406) (lf 14564335753) (lf 14564335753)) (node (lf 15772459235) (lf 6272640657369000624136) (lf 15772459235) (lf 15772459235)) (lf 3391797))) (node (node (node (lf 2483101701) (lf 3457387) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 131948912001064) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396644407632502292496) (lf 8412724221582542372950) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 129758144315562) (lf 8560117993903508357140) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 81605370723245044590002182) (lf 98959939239947) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387139475112869908) (lf 8265096202707324796972) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122609976631495) (lf 1103478675124649996) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023543) (lf 6789194543922755797030) (lf 2023543) (lf 2023543))) (node (node (lf 117657878806662) (lf 1035947767908483083) (lf 117657878806662) (lf 117657878806662)) (node (lf 11953940561512599404548) (lf 9150566944242804670516) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15101304989) (lf 1103500667773452336) (lf 15101304989) (lf 15101304989)) (lf 3326223)) (node (node (lf 15235063971) (lf 8855355975473992138780) (lf 15235063971) (lf 15235063971)) (node (lf 129206509478091) (lf 1117010363385823290) (lf 129206509478091) (lf 129206509478091)) (node (lf 1603336999258325028) (lf 6051198665889813790732) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3547567))) (node (node (node (lf 73735) (lf 3375481) (lf 73735) (lf 73735)) (node (lf 11068262641749675245580) (lf 1008926169741606952) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16174948497) (lf 9150593986731289870426) (lf 16174948497) (lf 16174948497)) (node (lf 62129856897103) (lf 8560027925209495666714) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 9731940489) (lf 3892756491) (lf 9731940489) (lf 9731940489)) (node (lf 11437512781245968695318) (lf 8634085127377715462188) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 66526963769431) (lf 1103500666028621846) (lf 66526963769431) (lf 66526963769431)) (node (lf 8120901689) (lf 8191327237512327004198) (lf 8120901689) (lf 8120901689))) (node (node (lf 118759605043336) (lf 1117015860944044043) (lf 118759605043336) (lf 118759605043336)) (node (lf 125908377182341) (lf 116553870164022) (lf 125908377182341) (lf 125908377182341)) (node (lf 15101321431) (lf 1103500669249847366) (lf 15101321431) (lf 15101321431)) (lf 3440925)) (node (node (lf 99517413499043) (lf 8855419025868775440412) (lf 99517413499043) (lf 99517413499043)) (node (lf 42336231399437) (lf 8265096220299510841420) (lf 42336231399437) (lf 42336231399437)) (node (lf 57731273252903) (lf 6493947545257412608012) (lf 57731273252903) (lf 57731273252903)) (lf 3457357))) (node (node (node (lf 106507) (lf 1116978478555529244) (lf 106507) (lf 106507)) (node (lf 8707655931444491223180) (lf 1080992560946429992) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8043744303020015894674) (lf 9150639026026098540640) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584161873) (lf 828753594659684384) (lf 7584161873) (lf 7584161873))) (node (node (lf 12013723795) (lf 131950455947322) (lf 12013723795) (lf 12013723795)) (node (lf 172627285327898) (lf 1035926877187260468) (lf 172627285327898) (lf 172627285327898)) (node (lf 15101272277) (lf 134705744511008) (lf 15101272277) (lf 15101272277)) (node (lf 2015454) (lf 7969930285327948841008) (lf 2015454) (lf 2015454))) (node (node (lf 18143888187405) (lf 810733698323644444) (lf 18143888187405) (lf 18143888187405)) (node (lf 14564253893) (lf 1026938369496236086) (lf 14564253893) (lf 14564253893)) (node (lf 6510223393) (lf 6124949611188743929864) (lf 6510223393) (lf 6510223393)) (lf 3457321)) (node (node (lf 56628540153895) (lf 94561624227880) (lf 56628540153895) (lf 56628540153895)) (node (lf 121510062301325) (lf 9150611993433217990732) (lf 121510062301325) (lf 121510062301325)) (node (lf 57731273498665) (lf 7969732107153134878732) (lf 57731273498665) (lf 57731273498665)) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 1335429) (lf 1335429)) (node (lf 26940786647049) (lf 116553870131240) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449862223) (lf 8855464092651374805076) (lf 7449862223) (lf 7449862223)) (node (lf 16712081641) (lf 8560262104693537964044) (lf 16712081641) (lf 16712081641))) (node (node (lf 918828891648401540) (lf 918828887084204043) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1466419) (lf 1116987273641377836) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 1103489669972656136) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007251) (lf 7969786163542802956324) (lf 2007251) (lf 2007251))) (node (node (lf 14295408773) (lf 1080980466318344203) (lf 14295408773) (lf 14295408773)) (node (lf 14161584323) (lf 8855392017465150701620) (lf 14161584323) (lf 14161584323)) (node (lf 122610245001371) (lf 1103509463195516966) (lf 122610245001371) (lf 122610245001371)) (lf 3260681)) (node (node (lf 6375596055) (lf 9150395794262824747036) (lf 6375596055) (lf 6375596055)) (node (lf 972891882010476680) (lf 1117021358502264886) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15504007363) (lf 7674593206973476683784) (lf 15504007363) (lf 15504007363)) (lf 3522869))) (node (node (node (lf 4630618117) (lf 3244399) (lf 4630618117) (lf 4630618117)) (node (lf 129204227498147) (lf 1117004865827602472) (lf 129204227498147) (lf 129204227498147)) (node (lf 123709085573325) (lf 9150593984532266614870) (lf 123709085573325) (lf 123709085573325)) (node (lf 15906726117) (lf 6789140491931134230550) (lf 15906726117) (lf 15906726117))) (node (node (lf 13825605766) (lf 1008905281637974068) (lf 13825605766) (lf 13825605766)) (node (lf 101716973740197) (lf 8855392013067104190508) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976533143) (lf 1103509461450686476) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798679) (lf 7305739406784581795878) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416376969) (lf 1117012563415990362) (lf 12416376969) (lf 12416376969)) (node (lf 117111747289283) (lf 8855446060660679245876) (lf 117111747289283) (lf 117111747289283)) (node (lf 8265136760400524181660) (lf 1103490772705525816) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3326229)) (node (node (lf 12013887651) (lf 8265096193911231774748) (lf 12013887651) (lf 12013887651)) (node (lf 120410416439491) (lf 1026943867054456890) (lf 120410416439491) (lf 120410416439491)) (node (lf 130307766132901) (lf 6789068428839538032652) (lf 130307766132901) (lf 130307766132901)) (lf 3342661))) (node (node (node (lf 1122439) (lf 3473785) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 1080983764853276712) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839167571) (lf 9150621008329054142554) (lf 5839167571) (lf 5839167571)) (node (lf 13503521126143666995278) (lf 8560036932408750424090) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 14026940553) (lf 128649974431751) (lf 14026940553) (lf 14026940553)) (node (lf 1515577) (lf 9150611975841031946284) (lf 1515577) (lf 1515577)) (node (lf 1549304248956297302) (lf 1103489671180615706) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1121531563521933496) (lf 7453277332776530870314) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 85231410240267290920763402) (lf 1117018060974129252) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12027736546106338197510) (lf 136347495383094) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 14967070927) (lf 1103509465611436106) (lf 14967070927) (lf 14967070927)) (lf 3178785)) (node (node (lf 125906229502117) (lf 8634085118581622439964) (lf 125906229502117) (lf 125906229502117)) (node (lf 1495237412451287052) (lf 8265105227498765598796) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 128108608643271) (lf 7969687071156861091852) (lf 128108608643271) (lf 128108608643271)) (lf 3211601))) (node (node (node (lf 1155085) (lf 98959536488459) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 810742494819418156) (lf 3288719403) (lf 3288719403)) (node (lf 48933972254741) (lf 8855491123045232099428) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057856689) (lf 828759092217905184) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7748434236364146507923) (lf 1008918475777507404) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548461) (lf 1008905279020417076) (lf 1548461) (lf 1548461)) (node (lf 16711950553) (lf 1103483074781839396) (lf 16711950553) (lf 16711950553)) (node (lf 3162371) (lf 7674728341350577111096) (lf 3162371) (lf 3162371))) (node (node (lf 1279039888305586188) (lf 1026906483658653724) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15638077639) (lf 1117010363385823286) (lf 15638077639) (lf 15638077639)) (node (lf 1013431976714764496) (lf 8559964864919107715080) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3244331)) (node (node (lf 88859811120685952352403462) (lf 981879282806915112) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854109071898132676) (lf 9150639015030982262860) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66528037642341) (lf 6789149493632830849036) (lf 66528037642341) (lf 66528037642341)) (lf 3277145))))) (node (node (node (node (node (lf 286725) (lf 3473755) (lf 286725) (lf 286725)) (node (lf 26940786663461) (lf 1080958476085461032) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707854109071898083468) (lf 8855401042256591503444) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13282196222757368004648) (lf 7453250294686092181516) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 95117487743109) (lf 123151745089547) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449468967) (lf 8412526040109193527340) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530389) (lf 9150666053121420951658) (lf 119311307530389) (lf 119311307530389)) (node (lf 132506722107568) (lf 7231871364596804927524) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 10182981046450943836164) (lf 1117004866834595916) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1548473) (lf 7822338320538517733428) (lf 1548473) (lf 1548473)) (node (lf 52232909840411) (lf 1103500666968145956) (lf 52232909840411) (lf 52232909840411)) (node (lf 3285391) (lf 8560262128882793775160) (lf 3285391) (lf 3285391))) (node (node (lf 121506572181645) (lf 8412490002516081475612) (lf 121506572181645) (lf 121506572181645)) (node (lf 14564335813) (lf 1026943867054456886) (lf 14564335813) (lf 14564335813)) (node (lf 1859683) (lf 6493992579054663139336) (lf 1859683) (lf 1859683)) (lf 3522861))) (node (node (node (lf 1335443) (lf 3408231) (lf 1335443) (lf 1335443)) (node (lf 31339370061833) (lf 128649974431784) (lf 31339370061833) (lf 31339370061833)) (node (lf 14966972619) (lf 8855491114249139077204) (lf 14966972619) (lf 14966972619)) (node (lf 1630363545429098538) (lf 7453178241490100633620) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 647185) (lf 1026915279751708683) (lf 647185) (lf 647185)) (node (lf 3959873587) (lf 8043699245025388494892) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 1103509461182251016) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859763) (lf 828752498772082724) (lf 1859763) (lf 1859763))) (node (node (lf 7822230220957683957892) (lf 1053959967663112203) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 14161633475) (lf 8855401024664405458996) (lf 14161633475) (lf 14161633475)) (node (lf 999919527894007962) (lf 1103500667370799146) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244301)) (node (node (lf 1335331) (lf 1026906483658768412) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 1008922871206674490) (lf 1663051) (lf 1663051)) (node (lf 1876069) (lf 8560117987306438590472) (lf 1876069) (lf 1876069)) (lf 3359035))) (node (node (node (lf 11074084997) (lf 3359091) (lf 11074084997) (lf 11074084997)) (node (lf 15704875170) (lf 1053958868151468072) (lf 15704875170) (lf 15704875170)) (node (lf 16174948557) (lf 9150621006130030886998) (lf 16174948557) (lf 16174948557)) (node (lf 16175177901) (lf 8560117995003019984918) (lf 16175177901) (lf 16175177901))) (node (node (lf 5435957261) (lf 1053941277911760948) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424759972) (lf 9150548925446248644652) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571222) (lf 1103496267847827476) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130775) (lf 8560118003799113007142) (lf 16712130775) (lf 16712130775))) (node (node (lf 14564139157) (lf 1035951066443415563) (lf 14564139157) (lf 14564139157)) (node (lf 13758931077) (lf 9150611980239078457396) (lf 13758931077) (lf 13758931077)) (node (lf 105784551419033653416149022) (lf 1103490773510832196) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3293463)) (node (node (lf 29140078370853) (lf 9150539909450900865052) (lf 29140078370853) (lf 29140078370853)) (node (lf 1053955576194228418) (lf 1117018059967332410) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 9003056068993060733092) (lf 7969660049559096819724) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3293511))) (node (node (node (lf 9740061023700435124228) (lf 3416479) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130303739125901) (lf 1080987063388209192) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295916739) (lf 8634103170363527299168) (lf 14295916739) (lf 14295916739)) (node (lf 1974385) (lf 8560226083593100328986) (lf 1974385) (lf 1974385))) (node (node (lf 1812111379) (lf 112155286781963) (lf 1812111379) (lf 1812111379)) (node (lf 1515701) (lf 9150638997438796218412) (lf 1515701) (lf 1515701)) (node (lf 14564384981) (lf 134701985955872) (lf 14564384981) (lf 14564384981)) (node (lf 2007261) (lf 7674755355251759988778) (lf 2007261) (lf 2007261))) (node (node (lf 14631010459) (lf 1117019159478976523) (lf 14631010459) (lf 14631010459)) (node (lf 15503777987) (lf 1008922871206674486) (lf 15503777987) (lf 15503777987)) (node (lf 53332690018337) (lf 1103503968992739416) (lf 53332690018337) (lf 53332690018337)) (lf 3227941)) (node (node (lf 1026915284114751620) (lf 8855464061865049227292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724082829) (lf 9150566957436944203852) (lf 114912724082829) (lf 114912724082829)) (node (lf 1044962122311188646) (lf 972854491231813644) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3391829)))) (node (node (node (node (lf 548875) (lf 3244383) (lf 548875) (lf 548875)) (node (lf 31339370061863) (lf 981883680853491752) (lf 31339370061863) (lf 31339370061863)) (node (lf 6376005711) (lf 9150566961834990714964) (lf 6376005711) (lf 6376005711)) (node (lf 15638257893) (lf 7231952416195958210572) (lf 15638257893) (lf 15638257893))) (node (node (lf 112711552868493) (lf 126450682626059) (lf 112711552868493) (lf 112711552868493)) (node (lf 91882494582086001678942224) (lf 918828887084285996) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9003002018649834406084) (lf 1103466580228128776) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 974899) (lf 6789167521225479897124) (lf 974899) (lf 974899))) (node (node (lf 14295408787) (lf 963886874261880843) (lf 14295408787) (lf 14295408787)) (node (lf 12617973936) (lf 8633995059783214399540) (lf 12617973936) (lf 12617973936)) (node (lf 1558295504352788506) (lf 1103478676869480486) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3449251) (lf 909835983762571334) (lf 3449251) (lf 3449251))) (node (node (lf 990895282651873420) (lf 7822230220953321111580) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14564237449) (lf 1117015860944044086) (lf 14564237449) (lf 14564237449)) (node (lf 6913024067) (lf 7674584199774221926408) (lf 6913024067) (lf 6913024067)) (lf 3309873))) (node (node (node (lf 1089541) (lf 3359083) (lf 1089541) (lf 1089541)) (node (lf 89464347826477860678582308) (lf 119852807700520) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 62128917192783) (lf 8412697199984778100822) (lf 62128917192783) (lf 62128917192783)) (node (lf 129207851638955) (lf 972858889278324756) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 385055) (lf 1116987274648551468) (lf 385055) (lf 385055)) (node (lf 98968060313746) (lf 9150503889449974857772) (lf 98968060313746) (lf 98968060313746)) (node (lf 122610110881943) (lf 134699569905676) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007269) (lf 7453250308979743342630) (lf 2007269) (lf 2007269))) (node (node (lf 10256777031044682629126) (lf 1008926172358901850) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 55531042086981) (lf 8486484157588052852788) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832853149) (lf 1103490772168654896) (lf 14832853149) (lf 14832853149)) (lf 3244303)) (node (node (lf 11208532131) (lf 1026906483658801180) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385788735498) (lf 1008923970718318650) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1603338648727339076) (lf 5534689831825006821388) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3506491))) (node (node (node (lf 11074183301) (lf 3506547) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 1026938369496236072) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178579089) (lf 8412724223781565628506) (lf 132505178579089) (lf 132505178579089)) (node (lf 8855504637150434525356) (lf 972862187813208090) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3288604689) (lf 1116991671687872519) (lf 3288604689) (lf 3288604689)) (node (lf 31339772698647) (lf 9150566939844758159404) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 1103478675795738646) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 8560199068592405823526) (lf 2039929) (lf 2039929))) (node (node (lf 118759605059732) (lf 1080987064931844192) (lf 118759605059732) (lf 118759605059732)) (node (lf 125908377247941) (lf 8855491096656953032756) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025195735) (lf 1103509465208782916) (lf 123710025195735) (lf 123710025195735)) (lf 3244315)) (node (node (lf 55528894308389) (lf 8855401011470265925660) (lf 55528894308389) (lf 55528894308389)) (node (lf 1679437) (lf 1117021358502264890) (lf 1679437) (lf 1679437)) (node (lf 57731273482311) (lf 5682272791614206427148) (lf 57731273482311) (lf 57731273482311)) (lf 3342667))) (node (node (node (lf 1188972292932182022) (lf 1008892087498440732) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 130303739076749) (lf 1117018059967332392) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 8855473106447699329120) (lf 14430134419) (lf 14430134419)) (node (lf 7584211025) (lf 828752495148040224) (lf 7584211025) (lf 7584211025))) (node (node (lf 12013707411) (lf 125351036928011) (lf 12013707411) (lf 12013707411)) (node (lf 32439015923739) (lf 963869282075590708) (lf 32439015923739) (lf 32439015923739)) (node (lf 1777879) (lf 134704133701664) (lf 1777879) (lf 1777879)) (node (lf 1810621) (lf 8560262121186212380714) (lf 1810621) (lf 1810621))) (node (node (lf 18143888236565) (lf 1117024658043895920) (lf 18143888236565) (lf 18143888236565)) (node (lf 127008023044291) (lf 1117009263874179126) (lf 127008023044291) (lf 127008023044291)) (node (lf 6510288977) (lf 134705744560232) (lf 6510288977) (lf 6510288977)) (lf 3309863)) (node (node (lf 1368103) (lf 8855491083462813499420) (lf 1368103) (lf 1368103)) (node (lf 121509793849485) (lf 8855446073854818779212) (lf 121509793849485) (lf 121509793849485)) (node (lf 1908841) (lf 7305649320498383061004) (lf 1908841) (lf 1908841)) (lf 3539285)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999399) (lf 1080962874132037672) (lf 57728185999399) (lf 57728185999399)) (node (lf 7449731147) (lf 8855446078252865290324) (lf 7449731147) (lf 7449731147)) (node (lf 136905372803301) (lf 7969903243938975268876) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 112711552966797) (lf 136347495235595) (lf 112711552966797) (lf 112711552966797)) (node (lf 132503030833297) (lf 1008900880973873196) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002018649834291348) (lf 1103475376321282056) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1666396739890462770) (lf 8191120070829955956772) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12147990677) (lf 1035944469373550603) (lf 12147990677) (lf 12147990677)) (node (lf 5033746499) (lf 8265096207105371308084) (lf 5033746499) (lf 5033746499)) (node (lf 121510733373595) (lf 1103492970520854566) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178761) (lf 972891876104011856) (lf 3178761) (lf 3178761))) (node (node (lf 6375612447) (lf 8412526031313100505116) (lf 6375612447) (lf 6375612447)) (node (lf 15638077577) (lf 1080990361923141686) (lf 15638077577) (lf 15638077577)) (node (lf 15369789635) (lf 6494001586253917896712) (lf 15369789635) (lf 15369789635)) (lf 3424565))) (node (node (node (lf 4630585349) (lf 3506539) (lf 4630585349) (lf 4630585349)) (node (lf 32438747488291) (lf 136347495383080) (lf 32438747488291) (lf 32438747488291)) (node (lf 12396716465226540220432) (lf 8486511197877514797142) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1062978719843958954) (lf 7674755343157132083220) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1187975) (lf 918833285130780683) (lf 1187975) (lf 1187975)) (node (lf 11363446580124630417428) (lf 8412670155297269645356) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122609976631447) (lf 1103483073171226636) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147495) (lf 7231916401692590342182) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659209) (lf 1053962166686400523) (lf 10134659209) (lf 10134659209)) (node (lf 11953940565911115702276) (lf 8412724202890844700724) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 14832804045) (lf 1103509463866605616) (lf 14832804045) (lf 14832804045)) (lf 3195157)) (node (node (lf 11476983971) (lf 9150503880653881835548) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 1026940568519524410) (lf 120410282221763) (lf 120410282221763)) (node (lf 1603338648727093284) (lf 6124985642184786214924) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3178821))) (node (node (node (lf 188423) (lf 3408249) (lf 188423) (lf 188423)) (node (lf 1351106279510458380) (lf 1026940568519524392) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 132506252353681) (lf 8486529214475047567450) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856897071) (lf 6272640667264605274138) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11879456909) (lf 123154362794038) (lf 11879456909) (lf 11879456909)) (node (lf 93696104703966975552176150) (lf 8855446056262632734764) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 66526963769429) (lf 1103509462121775126) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872496543862660726840) (lf 8560262118987189125158) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1269787) (lf 1035953265466703883) (lf 1269787) (lf 1269787)) (node (lf 8412670172895966150788) (lf 119852807700534) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101321423) (lf 1103509465343000646) (lf 15101321423) (lf 15101321423)) (lf 3473693)) (node (node (lf 125905692565667) (lf 9150566931048665137180) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 8412670172889455689804) (lf 44535388872717) (lf 44535388872717)) (node (lf 61029808136231) (lf 6789095450437302304780) (lf 61029808136231) (lf 61029808136231)) (lf 3490125))) (node (node (node (lf 221195) (lf 1116978477548142603) (lf 221195) (lf 221195)) (node (lf 8707709976289488486540) (lf 1117021358502264872) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1744981) (lf 9150666047623862812768) (lf 1744981) (lf 1744981)) (node (lf 62129454063665) (lf 936839987327189024) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161207443) (lf 131948912001035) (lf 14161207443) (lf 14161207443)) (node (lf 1414162721943142426) (lf 1053941275965177908) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16711885013) (lf 1103473179177041956) (lf 16711885013) (lf 16711885013)) (node (lf 991345) (lf 8560262124484747264048) (lf 991345) (lf 991345))) (node (node (lf 1279039888305635348) (lf 85765531172892) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15637995717) (lf 1035945568885194806) (lf 15637995717) (lf 15637995717)) (node (lf 123710025212121) (lf 7453115184498247565320) (lf 123710025212121) (lf 123710025212121)) (lf 3522857)) (node (node (lf 56628540203047) (lf 94561892663336) (lf 56628540203047) (lf 56628540203047)) (node (lf 130306155323533) (lf 8855473095452583051340) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528037642343) (lf 8560027917512914272268) (lf 66528037642343) (lf 66528037642343)) (lf 3178841)))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 1597573) (lf 1597573)) (node (lf 57727649128485) (lf 117653515976744) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027448523) (lf 9150611997831264501844) (lf 14027448523) (lf 14027448523)) (node (lf 1117024664621465828) (lf 693635708623208468) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 918828892453732493) (lf 954857684640038923) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3691421747) (lf 954857684640153644) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 1103490769484300296) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023651) (lf 8560081973902582349860) (lf 2023651) (lf 2023651))) (node (node (lf 14295670933) (lf 1117009264881107028) (lf 14295670933) (lf 14295670933)) (node (lf 15235326147) (lf 9150539922645040398388) (lf 15235326147) (lf 15235326147)) (node (lf 999920078253867210) (lf 134701315375142) (lf 999920078253867210) (lf 999920078253867210)) (lf 3293449)) (node (node (lf 1297054836638056464) (lf 85765799723036) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1044949476048404616) (lf 1117024657037197366) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15504007331) (lf 8560036922513145774088) (lf 15504007331) (lf 15504007331)) (lf 3359031))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 11544125602) (lf 963886874261880872) (lf 11544125602) (lf 11544125602)) (node (lf 132505178595533) (lf 8486529212276024311894) (lf 132505178595533) (lf 132505178595533)) (node (lf 15906726093) (lf 8560027923010472411158) (lf 15906726093) (lf 15906726093))) (node (node (lf 1187857) (lf 1008905279020367883) (lf 1187857) (lf 1187857)) (node (lf 101716973740181) (lf 9150539918246993887276) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653068439) (lf 134699570544652) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986798647) (lf 7453313359374526644262) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563860617) (lf 1117012562409111563) (lf 14563860617) (lf 14563860617)) (node (lf 125907840311491) (lf 9150593965840568942644) (lf 125907840311491) (lf 125907840311491)) (node (lf 1826911) (lf 1103496270263746616) (lf 1826911) (lf 1826911)) (lf 3162391)) (node (node (lf 15235113123) (lf 8412670146501176623132) (lf 15235113123) (lf 15235113123)) (node (lf 129206509461699) (lf 1053965465221333050) (lf 129206509461699) (lf 129206509461699)) (node (lf 128108474179749) (lf 7231790286609372577804) (lf 128108474179749) (lf 128108474179749)) (lf 3162439))) (node (node (node (lf 1237127) (lf 3506553) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 1117012562409111592) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 8855491117547673960538) (lf 6107603027) (lf 6107603027)) (node (lf 110620845065368920025317422) (lf 6494019610548032061466) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14027202705) (lf 128651921014838) (lf 14027202705) (lf 14027202705)) (node (lf 31339772813353) (lf 8634112148975479734316) (lf 31339772813353) (lf 31339772813353)) (node (lf 1549304248956297300) (lf 1103509462390210586) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 1121531563521802424) (lf 7969786166841337839658) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 85232590831888008332066826) (lf 1117018059967332363) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12027736550504384708614) (lf 1008918473160097846) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 14967038159) (lf 1103500669920936016) (lf 14967038159) (lf 14967038159)) (lf 3211553)) (node (node (lf 125905692565637) (lf 8855446047466539712540) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495239061920055308) (lf 8412679180088710447180) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 135805324288199) (lf 8559982881516640485388) (lf 135805324288199) (lf 135805324288199)) (lf 3244369))) (node (node (node (lf 42334217805837) (lf 3624206347) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719399) (lf 7822230229749414133804) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522516036) (lf 9150639028225121796196) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 132506789224625) (lf 1044936275599491104) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1220629) (lf 1026932871938015243) (lf 1220629) (lf 1220629)) (node (lf 1548445) (lf 1026919677798334516) (lf 1548445) (lf 1548445)) (node (lf 1843417) (lf 1103489671851704356) (lf 1843417) (lf 1843417)) (node (lf 3187075) (lf 7969876246530466807864) (lf 3187075) (lf 3187075))) (node (node (lf 86322065875085) (lf 1035913683047612444) (lf 86322065875085) (lf 86322065875085)) (node (lf 14027382921) (lf 1008926169741606966) (lf 14027382921) (lf 14027382921)) (node (lf 123709958095064) (lf 6272586614173472079880) (lf 123709958095064) (lf 123709958095064)) (lf 3375405)) (node (node (lf 11208507526) (lf 1008900880973791272) (lf 11208507526) (lf 11208507526)) (node (lf 8117504253868195217548) (lf 9150666036628746534988) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129454227497) (lf 7305658327697637818380) (lf 62129454227497) (lf 62129454227497)) (lf 3342681))))))
set_option maxRecDepth 524288 in
private def p38721 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ee234bc8510d2d21364278696908f213434b470b908e1a5a00bc70b002d1c1638280168e071c0c00b47018e02005a37ec6fd002d3ffe06480551ffd3f2e07480571f95413629c8f9082bb064c0ae485f8d8a217a2e2c6af0b890b2e35982ca84030184100420380c2080a36dc6ad0db512463588490826b017c09a45c38d5e170a2e5c6af0b95171e35785c68b931abc2e444978d62125a249c6b10925123e358848e892b1ac424a42c98d660b22166c6b305990b1e35982c68dbb1ab436e46e18d5a1b8236fc6ad0dbd0816030820484db09b43784fff9ffe019a0aec07701ce05bc0ae504b8c7e1bc2824c259208f1e643c1c8450f05411617e827283171924378418983161bbc0c450438c9a09ca820c64d07f940fe37d81a286e3018c1b84011859e00423e7c7b30f9d40f622383fc8e97218c3a5503b80520d5a81cc02b06ad1cc61b684c8816b1cc405a503789fe161281ac0df084202f2819c0df084602f23b4c76901091cee41f873aa06319cc21b502f817a035c0c8502d8f7e1c5a384c05500f61c2480e502b9092209a814cff70345409e02a902680df015403750278e2e01ba3e6c7c10e5b21943e6406b80aa02d439688630e2e01ac00381eca04b0a5c05e4fd380aa40923e1c0b51fa604ba397c0b50e5a1cbc43188530e2e1f0c812c06900120d6a811c061017940867f481a2a02b40541e6501f8062021280ec40b00aa0c5c1ae501b80aa0d7280cc7db086d405e3b48080a02b009405e501381b209ea39ac7350169404602a812ea01f188c1d74f438ad63d0a806c71b0fbd402e39680b483db07b40fd484990ce212434b4fbf836209ea3b7c055041600d403347478e361e320fcc055006e01a2096c56b0871004602a812d10261dbc0fc8011000e3efa096c0550e3e1d1c0964fc1816a3f040d150098e861d3a803c6f708711eee42987baa00b06c413b47c98f661f227cccf991fd91da63b480b4a007012c13190018362078a7a1c0b508723d0c3964fff9fd2067a7fec055018202040348ffb8e361c9a7fcc4610a82142a3cac8670f291ea643387a89fef1d0c3b04ff58fc61ecc3954fe381ae09a47f14ff38f321dd642287748e231c443f6480390ce200a42cc85b10b11cce39980b48fcf219c3f34ff185420ad27f7c2a105e53fb615082b28e6f1cdc43287188e1b03543864feb82b21e9e15087a68ef3218c3bc476b90a61daa7f4c7610e37214c38d4fe780ae02d47e981308f4f0acc7c682f28f1721a43d3477b8ef61e2c14747958f2a0aca392c8650e493eae7d5828e9fcb16c47d9c6971f6620627f1c04b01313f6e432877a9fa301647ed47698e5a218c391470d808a0262384c7c9016a1c3439a46ff8ed21dbc37f87090e2e1f1c7e84fe18e5e02d27e8cfd100d53f7e42987c29fbb1dbc40987c69fb706b40fd4fd9862e128c1b1470780ae1c1a096c067000a04b23c5c8650f153f5e02b812c9fab107c05e47078e0e02d23a1c8530e853f4e3a188530e5d1c1e38387308f1f1c243c74fd180120d7239fc8630e7d3f3e02b803501923f360338fa9816a3ea438b41ff80c207fa3a2c7bf0eb91c1e383874502593eee7dd87689f9706640964fc990c61da23a6c8650e993f1e0d882468f7f218c3df4fc58eba06827e1c0b51f833ea43ae476d8e8a20fc3b64fbf825a019c7dec73f1f77218c38b4fb9833e04147dbc75f1f6b219439b4fb390d2211a7d8c7090edd20c6433883083db1dbc05a87090e6507960f2801d03d93ebe079816a9f5b0a347d5c0b50f123ea6431872c9f4f012404c4fa580c206bc0ff4fa3803e00ac0f14fa181b60a6a3d2c6b1068614dc24747138e261e927c6cf8d0f4d3e7e0dc81bb0d553dc617f853b1ee1217e35684f70c2a1b6a388c71110bd3e7604684069f3705640bb4f9990ae3e5e43387949f2b3d4c0164f938096079a3cfc8690f3d3e4608c818c9f1f1ac423184e70a7204642484f8d90d21e4a7c5c45f09013e2614f81f505a5212e42586969f0f113c34247e990b61fa2400c80110d21d427c2c5571ee91c5638a88010a111b6618586850d0e1bac36c85849f07142c1798f819012205c3d74f7f8fca3df643488009ef7056417b47f58d5a187436d470f894e0ea43fa85090e1e20127bcc50b0d2e201442d884a8fe321a43f845a58b4a1aaa7bbc7550f2f216c3cb4f75853202f27b9c4610a15169601380290b493dc6046818e9edf1a6c7994f6d85fe1bc27b5c5370c920d3c1fe4f698c7e14b41dd83fc9ecf117423f4f65897a12d407e44cb8642132a7b1c42506420f327b0c28f0ed2218c3c44f5f885212f42b04f5d85fa1bc2000c009000a0004206849f06b604bc7adc7c51eb320fc3a24f57897e04d27aac0bb00593d4e0d981b50d553d4621383cc9e9f03c423a480d90c620327a6c533080d1b8e27e86e29e971ab43714f4998d63d1e35686c30dbd3d1621a87bf1e87218c3ed4f41821a075401644cb884a0f12262c4cb0d42131279fc5790de13cf618d83e11e77107c1e24f3983c207640164f378a760c143784f358d3a3cce17f8f318a761bc2797c1b7047d3cb61d486289037219c40d4f2b8a661bc2794c3a90a1d3c9e220845301793c9635286a10bc53c8e7918c1709a630ea791c4d509ae301a790c46708d200b278fc1dd142d08160db82049e3b150478dc4610a11) (ReplayFast.packedGroup 6 0x44f4187511d8a62447289ed0330b0944ee2c485b0a27311742688480a26f209440c4fe58b123f9289ac117059144ce08f913185ce0b22897c5310de144b6298848ea25711ac290512981da058a893c343092d449623287a4a247119424751218c761bc288fc2ed0dbd44762c2857f20660c3a4a3c94707b9446e06c809ca2331e7415951178d4e172288ac52b08ca1242889c7e7103616bc348847ea223119424a510f83ba0b2a886c6190b85442e17382cca2130d24883c463092544161a48496a20711442c2510188c6124287fc2fb0de143f617d82c8a1f720bc3bf50f9869e172287bcf8d1fe143d62ca86309bb714b41dd851e928f20bc3e84917900a1fa424048f18b32165c01648a988ca147a435c86b10161ec4478486b915221ac4a3845110d6251c6ed89170b0143ce34c86f4a1e313d42be493582321242492c7830f59245e03b807b0a7e154c2aa8935124a118428848a9922e22a449a50ef8d421bd2876c10302f5258e3c382589153258c454886b128e439e2a986f4922f21ac4a38ddb00ee01ec870850d0a1e245c29f845b08c2249436584e1098615f41b9848e9bb701dc03d85290a6224d4870891692cf1e2c3a84961828e0632478c07700f20bd447849018faa201a447c2950d0921ae48090e710d601dc03d807500f21bec4b186f50a7e23c417a87ad0f5e223c404850d126a157428a85131eea02f46ed80d90d09255e15082f69203439c03d80750df6258c4b086450c8620dc48089570fae0f7419789170df2259c27b87f4a1d706c412050e580f601d487250e980f601e446250e78d861be44b350e588620f6a454c6c30dee259a447c83510d6258444786ad0d32259c37c89470dea115c2ab8f750d09115e21184570179223e41a8961111e438c454496180f601e4321863b12ae2584462c58b0c55223e03c80750f06096437882fb118a071c44750e38c8e3d72870c45f0a1d437e3ea8756a1bb01643e38fdf1f623f8400681faa1b7006c0f150d99ee202f2836c52d0a4940ae81585d8833f067c8368080a1af013404d50d5858a013c0f450d3862e43461ae8851a05a019a098c057094621447ad8130a19f1acc35781e8a19b00dc065822b00cd432e2cd8630a19314d40c850c7806e0d74862d02d00d1430e294853302ca006c04d50c1808a026a2acc559217f11ac28f50bd81e6058a85dc64d0809048e02981e703ca00ac0918356a17319ac2e8865ea16f13fc2c150b5a0e20a6a859c08120da0682858c0f902c542be09a84af02a942b60f28303215707940f382ab059142a6063803d07ae0212835c63d20d5429e0b1816701f6147a3bdc24b03561dea852c71700cd428e01a8066a14314e4378509f86e20e7a192c5550af90c8e19283230d55427618182c69f773eec0fd505fa0be0bc284dc8110a95426601a806ca0a709ac829509790762014284501b88be14223a7d01b0e9d213e018884ea12b10a41b85093881e205a848c05f0179423e01883d7211b01a4845cffb0105422631f8636a10f16542e150858c7618d2841c399029d42062c485b4a0ff030483ec03100d141ee1428fe0a0f300d403450359fc63f7481a507789c6118c3d250758ae210d2839c31306b541c632286f0a0df03ac09a506d8e4a1d7a835c5950c6d41a62b8806f1fd20682833c2a105e141961eb8082a0c700ac0f4476d8ae206820fec12f0eda07f2382cf590e0941860c286f087eb03640c383f501353fde2b3849d03423fdc0974f6184fe174c3368f6103f5417e3d8869683a716b40e9505d88fa041a804c12f2012057a39dc73b0e09416e29b86f0a0b31c2c3c9505786260d7282ac42106e1414e1fb809c84eb1b2c37a427184ea1bb41385051888e1a223bdc27d0ef608ea827c7db0869406640b9018a06b06140c386f0a063067c80fc76120371c6c03450118e2e01a2807c71b00dd402e06c83f301393ff63208276863f1c74034431d863e0c743554fdd809609bc1fd809c84db09bc1364fd98d96155437a4fcf8f3e1e4a3bec0cb04fa00d412581ab04761df47abc71b00cd3d067d8871f00dd21a67ee835c8ed301d43b441ed80b207b2433c0d320611c2620987088dff016c37f4865832a3f3a431c11b1e81216e0668434825b103c096485380f6403a428c4151fb1213e03a8ffc9097018c81a4845832a4042421c40d2035210603a901e907f017c7ab46e38d5a1b8a033c05500cd01b602a806c80d30154034408580ea021211dc0790475057e03b815e86bf016c1af435d80b60d72040c07501010eb603d83ac86b7016c1ad436380b60d8a1b0c05b06c107f602c81fc83f701640fd413180ae04c2097c057025d0eae03d83aa810701d404143af80f60eba41dc85b10951e8e42d87a2903b216c40e475390ce1d4a381c8530e051fee42987fa8ecf214c3b3473990a61ce240bc86320151bf643186fc8f97218c41d47b590c61f2a3d8c7b50f611e763da879c8f0f1ed43c347778f6a1dda3adc7b50eb5202640b88088fdb205c3f647d7902e1f5a3acc8170eb120d642288349053211441447d5908a1f5240fc845103d1c2e434870a905f21a4417482590d220923d9c7b3108520563d988148fff1ecc3ff47e38f661f8a3dec7b30f79204e4098840905b204c4164811907e20423fec83f0ff91d8e41f87628e03219438047b990ca)) (q (ReplayFast.packedGroup 6 0x4b4e197885f11714b4687488c30c96488c44c52cf80ea01e4320863d1132230c0e58254a447488c966c6f711a5488e124807500f2488c91ac8390f0e095a911c6210dca01dc03d807923ee43a4315886b1186161c30686c5241248d42f292ab03fe3e7c72f802724454b2e27784c4a33f17d48cf4231846244ec964c81b0ee5042623e8108a58f009c00d81e88e5f1cbc001800f22e14b162ca863d0b8945be8b78632a5870c4c1af52c1a0de0552868c0d9013d1bfe86886fea57f1b2c235855b098544ae2ad912a9c9f013c0934de7865e45d26eecddd1bce393a95ec53109214aee06f8582a57330941978bf881f703ec91152b78ae210e2860c0d521814ad612e85bf256706c40f352b188ca1482957c59f00594ab618a83d107554aae0db8240a55303cc09a814102d611ac8ac86cb09854a9e2d68334a47b0c0491e52a58c7e16841dc8630a547032c03349119f3e0802486d2a31222135448652a389ae134c49152318bae48c2950c53b03214a7e2aa9208a53b117c23f529b8a0a158294cc51d02c94a5e0f185c8833f05d4061819ea52b20f43314ddd82ea05bc6ee529380be0542948c19d094604ba161c01900460b0c0f1528f82ea030c041528d8a724402945c3d501054a262e192878d4a1252042c2510109426e84d87c4a50b1fbc3ce82baa507482c36b5281835a07b293fd1c90b6d3f461418fd0a4fb1b0c36d527b832a068a798c6af0c923cc24a7c6f7129d49e636b870b10a949de36485ec8e231c4436b52758f8a3f7c7ac8fe1001604ba939c5930b8949c6352869f099136966d28d9e8bd717ac34f85e6a4df19347ae526d877618c2923c6c9248d49ae18b83aaa30b06648c2524f8d96493a934c6450c760f1a933d15300d1434600a800721a149961e78356a4c700dc03483350f721c62930c5890b5d497e17e8295061d497629690fea4b710d437d8436a4b3192c7ae52578c961bc292ac2ed1e8d431e18990c6a4a741641595119a23244ea928c29f039e162489d86bf1f65493e031805f08c61322926c2ed23ad492e46b894503ea2212924c6c30de936961038da4a2870c148a1524780c601842f54f3186063cc2922c52f0de1490e8d48ff0a4830a540f3523f8422082c74c523d8c96077491dd117058d48e62c985e8a46f018491b822704423a0a91bc06100ba365c10d8d84a46b1b0c18586dc9fa71c743e28fd28dff1bfc0fd5233835248c614381fa81670d7405981faa45f10d47abcf570fbd48b62cd85e2a4570fb4914c31b0789489e2ad8134a44b0a040628fe0a447146c0b552219f3e07fa90fc057033a1cca90ec3290d55486e28e84caa43301441ab848b0745485e07b84b90269156629683b30ab148562268580a4270c140c790c9242303b40b5520f89c2466a906c835100d482e35c86bb0df21bdc5c688c19fb22dea2d4c7930f3a1c2c43085a90dad222602f805d029921ee43d8889038e230243dc1d1039621ea7bcc2a702b23de2904c6c90de941561d090550749481e27b87a4a40b1a4c15b51ad8b1616ba346c68d0d1e46b2901c5350b014806348847b0b6947fe37686eb23fb063c0c68049013947ee1dd8404a3c7164c8f151f98fae2082089c2ad02260b2a8fbc6510b1a18928fac3050c9a025c13b51f386760d34016503b803640ea8f8c04d014147be7568ebf0c463b228f6c2e303ea3b1a8f5c58b0b62446688c8822a3d3140c7a546df8d8a185436e44fb89f61b7a8f3c34907413eee7dd8066a3cb166c31c51e38c1e170a8f0c2fb058d477e0e585b6a3bb07d481551db8506205a8ecc6c30c3a1b728ebc6c30a061b7a8eac6c30a021b7a8e9c32f109b21348e8c7ed08fd473e3f6884c9c57190c3784e239c56388c0b88dbca39b13cc24751cb8b62472640f8798a38f0a7c15a51c58d9a1cc28e1c53109c244028e0c4170cc6204c39951bf839646f62c585b0a37717fc2d851b9875214228dbc2e7024d46d60e391b3846a46c61d48e90a35f162c11a83a90c5546b624091ab856a46a63ce87eea34f08d472b51a588c23ca28d1c8350f59468640f85aea33f072c89d50d38826434a8cec7a90f4143fe35990fea33715542bf4841806201a47fd8840a3331bbc1874de782e6379a278c6c709e21b7a8cbc55b0a4d4656026809ca3271e2c1785191837a06fc355518f835e08028c6d11b060a026a8c5c0df08b1462620b83170bae0d8a8c3c5d706c1461607487c2a3070f1c1e6852d2255460603d8415102d45fe11591771d8d45f606b825f013945ee12e9179836208fa8bbd1771b4a085475c4e359c2a00e471a51778452083c1138d9ea2db017c8b651758b1616d28b9c3d307a236fa8b8d0c506b545be31c863f078945b603184c485b31034428836085a30b4434782d88ef7188c3bd516b80620f4c04151698c460eb28b3d00d086d45967fd8080a0bb010482e51639ec6132c8b0c63f0c65457e0658068a2bb11f426c473788fa1cdc034515b81f245662ad816a8e6f1cdc083515787ee02743238458a2ab03e40b551538e021c628a8c03300d11f0e02b87c2a29f0a4c17e864d011e09da8a6c41b0ba20d728a5c673052145260798134a1bf01fc1ef90df02f5451e135914581ae02728a1c53b012e06428a0c4ff0afd44fe89f9141143217fc5a351418c0617f4509513f96a6285c3008b44a27b) (q (ReplayFast.packedGroup 6 0x1604736856b12860cbc489487990f2229e0e781c7114d1f6603d807507ba1f443ec878b0f0e24cc48148918f0a1b7403d80750c96191c4ad90e9106e1f5c1ee83db065e10b448e89271107254403d80750c8e192c4ad90e9106e1f5c1ed856911211e1636e86eb00f601d403c89691106190c4ac81d104b21dfc3c28f7d0fae0f741ed832d065e10b448c8927117e24dc247846308ca241249bc4f70df225b2499c07700f2255a498c01f009244441e549278dd643c2455c0b9048200ac1e348a18c52144436e86eb00ee01ec03a80790a7e22844b488830c8625640e882590efe1e147be87d70a1a0f7449b832d065e246423288c891431444314853f0dba224445086431156249c0f2807b00f201d470386430dba14fc44883cf1d2224c433e91471dda01146d0822510f124c603c807b1d2201d470386430dba14fc44883cf1dba24c406a8da1043a21e2498c07500f201ec70380030152027c04e816d008a39ec6d0821d1ffd249e28886290dba14fc448824291cf0f3c04e801d048121e644581d110f122ae28886291142190c36e853f11220f3c0518003015601dc03a8079084e0f1c1e4802b003e14740f582451ba6394c04e914701aa397c6bf821d00ce1c7c3c7829091431b7429f8891079e01dc03d88ad0c9e224c403850d114224ea449c07500f21e0c12c81c7112522864508971113b140c44e48a18df2154c4a848918dd601dc03d80750c96191c4ad90e9106e1f5c40483dd0a1a0cb4197893b123a119424784f309ee254437c8970910725a432388aa8c53144444888830c5201dc03d853f1142143449b86fb124d228631486dd0dd601ec03a88070faa43941ed88bf085a239c2c24883912214fc03b807b1106143440387d51261220e31e864111221444314807500f224c43ec87870df622fc2a98883113e2282498c6eb0a221b7403a807b0c52439445f83db085a40da493c553117d239e31488e6920b01ec4938f1d126d2246288862911221bec45f490380ea01e4477889f1135224628886eb112215fa44fc1d104b1224631484f3113e2244481863d11cf13f4473490389fa240a448c4cf0c521b7403d8075065e0f743e9881d0fd2121423f8691240222642d781d10bfa24143208890920b140c458489f8dba1bac03d807500f22464320863d113e24540e882590f0a1f5c1ed842d0b01240e37b895e91cf1bdc4b648bf8dba1bac03d807500f2252c320863d114a250c0e882590efe1e147be87d707ba0cb41978913117e232627c848e917f01dc03d845b08ca143c4984883a1f6250a314c6dd110601dc03d807500f22324874862923ee18ac43585870d22482445f86fb0cde250c1ed85530fa224cc7be850e917f1b2432588bf0c1b183436d85e50bc60dd47d285c691931b7403d8075106e1f5c1ed842d07ba1bdc87288830dd62324473895f12aa0cbc49088ff89e61612473c07b00ea20dc3eb83db085a0f748728833103a239c2c289430b16226444348e789fa250c19784f71225232632588a5116213f444ec61b24f9220e03d807500f2220c3148839106e1e1c3eb88c904ad220e03a8079110619c412b488380f601d43c287d70cde0f6a36ec07700f601d403c86dd0c7a192c32186491206241444e88830c5218ac349867104ae1dfc3c582f711cd220e03a807910721e1c12b828b11051b7636e807500f223fc32686450c7e229c4ad89592376095c145888aa37701dc03d80790efe3df441791f70c561bec43586911286482428790fb8aa624ca36ec07500f21b748dd90fb0c8a18fc4b488ad12c743a40e88963107143ee8dd807500f2241444e863b03a2240c12c90fb21d146ee323864d12091b7636e91bb0c82193448190e90b1620cc40e889911051b7603a807903a209643c0877f0f2e20bc87486dd0d261624159886b0dee0b7436f92cc8dbb01e403a81d104b21dfc41790e90f0220743cb88990b6217bc2f885fd10d64b3436286dd05ba0acc14f887ea59b25b431f8908a377227431f88ab21d2162c419881d113221e245fc6f7116122660e791ba8a23144496888be8a232264466851109fa4b32288c5110dd6488e2a9857e919319e41ed48b780f601e433886288a23144445b807b00ea232440387d507b6488c44c86791199232645d92d1117e4b4c45c84f30dd601dc03d850d0a7e15fa288d2d1117e22ec96988b909e61bac03b807b0c9218fc3d284451186232422d857d21d214fc41b88090a214b4e03b807b21c2201c41a92d300ee01ec8708807106a1f5444c88cd244601d403c83dd07b60cbc33988c31e5a18f446452d3916e192431f88c321d22322968c8990df6233291ac4e3091d226631d88c90c86230c87488370fae01ec03a8645116e0f74323889900f220e43c392350b5a0962967c2dd061d48d632388990c86230c31d88c921d220cc40e858b0b62072c43e522380ea01e491188cd0c8e18ec32188991192230c91a90e8a44721f437b88d324462324320863d0c7e4b3c44c88c3116e1e040e585ff103a44ec2db92d310d5488e96888390f0e4b54911886aa5ab4b4441b88091066207437b88d310fa01dc03d807500f216342fc86fb04ae22fc44c864b0c9a230c45b85af065a0cbc45c84fd225a116c232850f1175488e9688833103a1bdc469887d24462264325864d118622dc2c585ff0b5e) (ReplayFast.packedGroup 6 0x4b72975c64325d54e2629f86f4a70f190c2e5538586da17a29c1c53f0a114e063ea87eaa6ff117c285537d88be3ca29bdc28b04a54de65b782df14954dde17282e114394dd614f86bb05a54dce1708a20a6e31be437d8b52a6df1bdc59e536d8b1a1944313536b8d761ae4577536981ae0a6a9b3c6030bf62d2a9b2c46325a54d8e05c8560a6c3064406a814ca6bf02e414d52ada55a10129aec46116e538ae3578e2aa6b70c6c1e353598a72046427c8496a6af04640c85355838e0aca8bfc64922fd4d4e7a981e2a6a30c6c1e5534fa39244ea985c1d126154d362cf86aaa6970b841728a22a6871e5c40e82b9268616d29a4c0ff238d249e2288926a68f190c2c9860b0b854d16232928ea6870cb407f8494a683472c15d533f89f2124299ecc11156a467c520530d8c864c3294bc797261d223e32183c90796107c4479296a6771184558533983a2071c52153378c8e223a8e8d1ad23a22082992c32f26494cd622f933388ba30ca7cec53b1f3943d619790f4a66307fc2f6532f85be0aca889c32f22254cb634c869b0bc54c5e2999316a6571144343532988a242da8d5d1ab09094c9e41687c69dd73bac3f7532582064bc48ba52efa5de2082991c59f03fd4c463619310a6430a7c35f870aa63f07d4746531d853e0aca98dd1c905754c662258580a62f112c2be5315888e184c34047f585ba47a227ec6c309fa1fd2989c04b01414c4628187f4a61f0a7c17082b2a43b0c9c90e530d8c2e1a02985c1cf13fd4c2626984d718694a5e015801f252d4c1e03f83dca60b1144340530383a24c0603f8258a5ff1e7415c52fd853e0ae297dc56b18cd4a5e194831b252d4be630c85c4a5ef012c04d4fcf85a63f3c8e352f5a3920ae2978c82110461e743f692f105714bce26b89a4a5e31a5424152ef8fda1212976c79f05a54bae2c9860b0b894ba620f8684a5cf073c89d52e5883e0f1a971c1031dd54b8663584d118854b7e1978f66a5bb1b342f152db864210941e352d988be117461752d789a6272a96ac4d31871200640090e0a5a71b2c35552d181720f32966c6cd0bd94ad617082e514514ab61e6841f080d4a3e27c87a4a50b3e0417b523fa47e1bec37b8c18a47f305c37c8c2aa45f16348295225906a2312909c01f03d14806013816aa3f7112405e51ed88da00b28e6c6cd098546ee36485930bd93e367c69066a31b120c8c3c7ed104145fe1a291e2a2af03cc0b2514b838617228a3c8571f2e1f9c15a91358d2a1202899c4450af9397e35f8e5ea1f7162c44c50f588be43847bf847ea187034c80c50b98f2e2012400c80121d942ce34c86f0a11f4b040a95069852609ea832c95720bf3e347f65053907620cc3155051889e02f27fbd0ef0a41185630a85e49fa71af42c4905e9ec30b848e34eeb8f3a471a773c1df0b913a5e2238619068a0e7a736c9f3020630aa72fc83b1065394e1a285c89c33053c1c7814a9c2f4a142424e0b87260dec2f54df186fa17b430f4cf39be215942b88cf29bf3135c2688b289be333c42b58d669bdf17c488c4deb819a48ba6d0c535242535fe032917e9aef030c8594969832e3fda4b1c0cd20d10426020810892b303347e94011842a00424a5c075244924de2fd91ec9263034c8a549198192068216cc0cd05b104c60ce81309227106c85c490584263d82481c41110cd1c260668708810b00ec04248e7842a48fa45fc6ed21e922b629691fa915703648ab48a78836461a452c0c720c92286275919a912714d486148918c8a414243cc0c7211d04b6068812c90a7105c42947918a6247323c2c05325691b7620592ac8c530c0c89a45e780724a3a27dc2ed09f5144617d913289e317c489d43f581b24632132c0d920a502b631e90f481570bb427840a980920fd2051c51100ea01e431480a30c76190431e88ad12b6074412c877f0f16229a051c6290a2201ec03a88a10f0a02a42f38e1910f2224c03a807900f6381c36e80a3000602b405582490c960994130895b1be2382c87481cf051e20dc3c687910fae1c6c3f183dd07b616b470d8067087235dc2b283991c2d21e605485e700ea01ec32386430a2221e40f28df090f3190c32388788bcf144431488a11122179c4494883926623ba2f3c5e7015201d403c85110c522284448864303ca21e46f545e78a2218a4450889101524aac32186dd079e01d4120802b036206fc1e3842510f237bc6fc8de90bae21ac30985e68fb3175c37f40a98a2218a445087850fb2220c44980a901b21bac2c08785110601ec03a80790c86090c7758ee71cf615ac4528963128502a63c288830152224e45688930f5a229e49988f681531b7432183cf013a012c022809f02da028c00180a900f601e44738eeb1d2236844538e7b00ce1c743b1856d0341220e36e86eb0dca028c00180ad015601ec03a80790492192c323826d04d6099c4ad8eeb1d223b7487481cf106e0a3c3eb878d0f220f741ed871b0fc616b403384391dda36842b283991dd11f66288862911421e1436e83cf0dd601dc03c8903017203641e483c70b0200ac00f831b064e148444188ab014205fc24a88bf0a22190c0f587d891071b74323888292071b741e786eb00ee01e44489195013a007400f804b12620f1c20f82410fb222fe45688f711260a843d682f68fb31b7437580790c861f6443c8e971d26)))) (q (q (ReplayFast.packedGroup 6 0x253c43786191282162435b943f00c6018402f805d0042006401188a303ce467c0e588191046207c412877710ba1b5c9258d851c76176c2ec822f093e106c065828112464b2c8c291591ca121bea5286cf00c221bc3d088d7249650f41739375117921be4a794a7129e206ca52943f128a02ec05b806300c2017401280191146467c4a086af0c863a5c47e809d2496380c03f886f05fe1bc4297892f078a3b3c1d480ad1291529e32382950d055296a4d894ea947215c3f38f66a9430b748eb549f85c6235a4a7c94f249a254aa4ec3492245526e3099246a92b0d248f1490d8932243448f84d112a52566206895892630a04498547f8c7618ca85dc09721755136181944ca77f14b49df503d8a6e40f287cc64921f102160628084915b18fc45641618a5e058293ac64b28fd448e2959122a41f14c490751c180f64702306c05724e91006362860c87ff100437583fe90d3175c4349230a8db0654a36549380ce001c0fd517192b23d644228013000a45c28c2c07723092e060238f9496f30a4c05e4a278a525252470c81b0b6d237e23081590a15073647082ed173a237c0e648e1839a47545ce88df88a2526a46ec1031fe11fc618086f0839b073481b47419eea4fd43768684839b1d0416e82e7039a2bda3a0cfd90dde237c27f830f0b06423c2ab84a781b602f2152c135055a0b220e6c535135214c45b5810329263f645bc85291702118424087ef0f3a0ad415182a505761f943f88f7d0d1a238446e90b70a7e142c28484a709520c5c7e587410e02073451354939fb2133c2c2853129262e74a04c6c328114af627a92bca9371bdc5cd54998766147aa4bc4f50afd52562a98580a9272dac2698b78a923091c13c5069811641a2a47c6331e5e17b2a46c6a10d4603f2a45c0d5013952262cb83410b85521e0c491490295521617f90c8a907117c241548188ca11a40b5547f8b32075c2e24e9d8b323a72195c46d065551f608c84f50afe062407d849084a708d4129547b8f3a218436b54358a9e15fa97cc34108ce1252900d201047d3b7e0b5818e9d3b190c97c4e0da86a3b7c706824f1d3950d6a1a824b04a23822a1acdf5049a3a520b0c161286951e611a82f0914b00f44525477846a419286dc02721b551d618d802ca8e70f2c2cb831b0b9151c652081f5182551be097800b102d51b6072812ea6bb4d745bf546b852a091c139545da8ba2a32a34c6230475519e19383c4a3db017c07b91ed0269519627a8496a8c708d412c4f558a5e11cc0b08f55272e14927aac52f288614841e381611ea94cce9ff9333181d368e417862691cf368c6c488e71d0951860e3822ea8bf071c7f6545d960a08d45a8545b8b8a1a9c1634111822200b2a2cd29d1591515e15582ad0059402e026900aa8a711aca214da3a8a6368aa2ac11305960aac0165453843a081c6cc54519b4e3bc41088ec6a89f042c0c4544d822e0b326d1ceb511ce368aa25c2af0d551cbe02d872ea2ef45dc1168229042e365aa24c0ef01e21aaa36dc5030db5511e32086f0a88b2d342fc8b52a86750cc75a82191b4542ee29d90baa88714bc28f544185420a7c5ac543f910a17ec4a2543d92a6221446b8937128950ee07a84c8a87329a40fa8c70a86f022c0c74da1817a022c6d0543588e61482a19c21304563662a18c5350de150be0458276a85b1bdc791542b860a022c1498276a8530064012805d00c60d5c1ce54278032009402e806306ae0e82a12d0b90571508e1b283a2a4ff49fc15954218d42123aa0fc119029d507657181d11699506e0e881cf1411506642b86d6a82f117c22e8c30a7db13a49f654158dee309aa09c4ff2205504629a88a0a81f14d4a01540d839e27e2192c4e90649502e57481d116a55026280911ea80f3ecc278540588c24162a01c445206d50062ab86f4a677117c99d53ff88be118460453fd889a10f405e53fb8a721242906d20d1e513e4e0d88f92a7f3135460153dba7b60aca9fbc6f916a14bd60e892f522e94fd67ba830ea55f1b34355859d8b3a4aba81ec645068640f22d4c6bb0b514fce3f28480a7e31a542854ab189aa135c55853ef8a7e09d29f6c36d07354fae19792ef1bcd4c563229314a7d31bec63153e7a4121a0c8198680a7cb157c37a45a9853e0b84385884d0b52215415985ad0dad4f8e2f9860114c5494e14f82e124a54f4e40d87e7237a4f4c24053e1a352120a9d0d3a10f254f7e22e858b10994f768c38de6a7b747248ba490192020f6238ac71510314f661b685ea8127024c95053d7853e1b0441d53d582ae06329e9c0ff03860b2a9e8c1c3058d13b627686e0a79f162c31353cd84b246f49e5c78710454f260e891eaa78f163435f8651278b07d42ec53c3827206329e0c34326b14efe2ae83b30a454ef62138560a3f710ec8fd53bba41a18929dcc02b08e94ede241918723594e7e9cf937ea76b0ea41ec53b383a24c729d8c32f253a461c2db53af865e47429d6c45d109918362c9860ca75711b496953a988da0d94195462985ce18a29d3c42707914e9620f83c8a7473ed43e053a19efa142a9cfc8050fd24a729cec50324f94cbe14f81c7265d4e6e8f985c2a7330d342e35397884e0f1a9cac59327151cee39d8104a21b190c886539388861a029c2c6cd27094e461b683a2a71f1bf43db8334a71b164c2e3538b86da) (q (ReplayFast.packedGroup 6 0x3334a3687490ffe0e5c26c85711a091c16a9b87051a8604f466b946d0e921ffcaaf47058d661abc02381e9034e0e5c1c283910e0a04f469d8d3f1a7a15c420684d920e6242e3df87f68e0b133c34c86b10d3a1324485890f180215c46a48d5319a6010418980e50e0a38ba00bc6af0d6633a467a8ce1027a0e5c0238ccb19de07a402b80e5034e06c46728079070a33b41c88ceb008252941898016aae7133c37385850ac654dcab99537072e13646a187f7027a1cfca368cd6aae70e5c67a5571839e2adaab7c6af0d621acc6088a41039e2c5aab6d02d293d55ae37b8c06aad31624ab3cfb30b5d5596143827f1a71558e0d4956184fe07ea6b0d02d00d933ce2678cf31ac233baaafc4d90df2136aaaec7bf0f6d35862b385711ac1556e1f68356aa770e841d1953b2ab30fcc86b555786e60df46a755418d5e1ab4aa089e8aaab1624990555382062c4aaa8d49f06220c6c1ad840d1ab5553e6538377193955366a183771a75552e06681f8aa931ab43598b290d5a1ac4604810313a1551e4f081031831551607f86e70d321ba435686b10dca1a1437a80d90ab606448ab8cad138d54fea9f95438dce3c9c2c255418d5e1ac44df84d713b154fe34c869d00be018c2645539832227caa9bc5ef0d5e1ab437295392a6e54fc5298a4f09ae17f4526930514a154fe2f786af0d5a1b94a9f8c43125617d42ff8c4727ce3132a9fc5ef0d5e1b9426b86030c0230d49828c40aa6f1ab43589537181154f6508810312f51a2622a8688aa73133c2f786e52a7a1a04a9c502f8dce1ba481755398bde1abc34d86990d5a54e2a9ec5ef0d5e1a6c34c86ad2a7a54e6a9c9500aa7b1abc358844308aa111ca1380bcaa77036406a83a2aa730db42f155378d5e1ac46018601147d4cfe020933e93971ac435989cb1642040c6005535854254ce11a82f6a78b0db4966530d8c8254ba789c6bf2789185e30b8643261a3c4c3414ff39fe65182a98c8250f2554be2cd8632aa5b03b494c552b811609ea850c6b1060a4282a94c1cf05be0a7c8f55527a44217b2a92cfa503fe06e48f04327864e14641e64715a7121c52a91c0490141548601581feaa3f0aac163551d8c960774939551b8c961712a8cc537069e123aa8bc4272195545636485e4aa2707d415382d29b4b544c6d28d90aa27544c108820b1d3d544e746821d1d713bce20684111de5544602a80cb04fa02d2a87c6eb0dda063aa86c1af21a9542ea74821d0e8d522e2fe89e2a46b1ac429586f09e2740cc9244f0f808a522a786c04b22353bc609c91008e2b117c2c5832f0b5e0ea438a4e4d88c246e2725c59b28fd375e7268dd702e6392a768c6490b953b3e1f3804922353b3623192349d331ba4373818c9c9b05d46eb47d988361f62717c49f28d938b606080669bcb38b47178de51de2081c7634e2f9c5e087c1068eb49c5f3a641098e849c5b38b41148223042e3a0a716cde50412086c75c4de59d3e3a341078ea499b314dc24b4caf995e3b3c78685d71e2532be6578ecd0ba23b42657c5d50ba63c3a656ccaf19b205d46564caf82e605bc6574dd99bb205cc0b78de49bb337640ba8e4c9c4b371c71481711c5d378e71281711c5921a66df8db71b82106c0d4831310d1375e6f1816f1bad5406a81950114de29e42f88a72aa1329bc50c81d11411541e0e381cb168d541637b8a6caa07540ca828a6d0bee29aaa82c5f30bfa29c2a81c5fb0c02180c63c5501aa0232042fc8c7aaa0317d42ff8c84a9d300d4a7454ff845601baa7ec031010153ee018803b1b2153e6074812ea9ef03a40af54f585fe063aa79c4270a3a48a2a78c427245153be0ca892ea9db14140b254eba32208fa3a3c747051953a610e8066a9cf127c26c54e5862e104c1ae54e3a03e068aa70d1c30a6213d40a6849129bf03dc09a535b883e4d6a47fc53111fd537615382f2a9b72a2c7f88aa283d7014c016834103d5374e03c80771ba5536603c827d04963eb2a6bc38b0b0953563de872a8edb03443b654d3836e07faa68c42506420dc2a67d0dd06ba5336007801503d90ca619485250a42171ca65c31b272d492e31e924aa08b191c82254c98a52154c29054c78206471aa62c40b086d07ae02981ea89db1b1c27654c3a8ae00b408682c8a98314c422890f0a97f047ca5ec4f909250ca635285210a4a0ca49cb54bb8d961bd4a5cc55b296f109c1e254b58a6e101aa59c59b0bc94ba69748630a9630f0c28f54af88de1322a29c55b28a552b67c0850a802f1f2400b54ab80aa3f323a7c03301ce05bc064874f02bd52a620c9072a94b103424f9072a93f104c18b835aa93b039c0c9815ea11b0f5484641bf848608fc0df8630a87f159c0cb8918a87b03cc94c473780661cda99fc313256311f4199524b8b2a18ca8a9c52b256144de7f89031a35244e271dc1cf27b537be0e78dee92a70d244a7c64b23c524d629c893492930744278494582b23fe24a0c53902324cfa497c0c92061248e29c8f6c91fb0d2488648ed8d96018c02f846b0ab6133246bc06300c23af42518ec4917b13e4a4e488585421c2a437d1370bb51b6e8a980668bb322144a785d912a6187436d85d90d86254a2ecd49f0bb2253c14a864710de18644a094a52496235c4a286b7287e0bf447682a705a61e8440d87a922760bc4451c1c3046609ca2ecd4a5128a) (ReplayFast.packedGroup 6 0xa415752658c92170a8fcc46107524f5c4198624a2b314e4831c2ff1c55401e29b834f250e43e2773c6c9269938be014847102c641b26b6c3b30aa2147a6a6c64b06aa3b9a13cc27901ae026a6a3c59903ae43e213ac55b04e934ee375868099e71be437b8b8c99df1ba41874ccb8d5e1acc6654ced9a5a0ddc697497585c625d2675c56b032e068a672c25b279616d2671c6fb167d337637286849397272c58f4cd3876a18c2656cf5107f92bb637c8af093970cbc589490f819a431a382c24903c916ce35686b10d6616cc9bc8b1e8b671ac49bb86b10d662bb41718a0a885f0b941718af085a303340658d32810f307c0e78a4a802f133c07f8017029a017c04384cf2a85021e38285b3010e243c35986ad038611f426780ff002e053402f95370d321ba4372869d05a2555c4e5842f1bf1272e02f86990dd21b94359869d164210be261842316f209ec06c80bc85a3133c07f8017029a1acc38285b3010e243c358847d00be54dc37386af0dd210bcaa782d119ba06448a1809114222c8410e836906ca2de41ab8d2c885f1acc38285b3010e243c21784d70dee4cdc59e442f899e1acc35685b3002e0e8c07f81550e0a021c487847d167e2864672820b043a272c2b88ce719c60a541018b530b9a10ba4e5c30b1a6510be2b880cd085e33b483c902d06c1243e35786ad0d66243c26b8b471432072c546490f8d5e1acc389ca11166e072c54240878b661c1423e84cf002e54dc35786ad0d66021c0f28c9319c2342467f803301921c4c1bb838900d2340468287210ae210343f19007167d1c4e37383890b09021e26780ff002e0534043805f2a85021e26780ff002e05340aa86b30b661c1402f86990d3a1c4c487816d19a6272c261855b1656455c656869d0d32130c35986af0d62157c05e8afd01b2023c0438159073a0d5c8318cda99a7133c07f814d02aa11f426b8cd3255232b2669c6b30d5a28640b684cf0d5e54ec6728ceb19fe3f8c02581e91a5a06bc6694ceb8d661ab450c816d0d5e01342b98ce11fc607a467381af0422338a672cc91193a15c41c48ca2921f1ab4359890f132a135c4ce490f81fe4aa474c471381fe133c00b870508fa0534a9b86e70dd2553c01982d102da243c0c842d18d6616cc26780ff002e0534382953708fa1ab4aab8cdd15e22cfc35d86af166e0d640aa812905ba272ca9e836d167207d42c485db0e260b4266ec6ad0d6633cc25e8df8921f1abc3588e992286024466e91488b6703fc00b890f0b65337625e8cdd06320d5a66ec6af0d6633fc6a68ceb193a09a40f481971a5a06bc7ff8cd38422344a487c4cf029a3a6434c882b0de923869858ad1038e2982415d14901e645622d9c90f002e1c14a9b8cd30b663f64081882b0d6655040e7953c90571ab42b184d72a82073c4c145b3899e03fc0a6829f0d5a0554081847d02520b74415856309ae550447087a119ba1a2c2d988230f3a3fb44d94cdd8d5a260c34d82d703de07d49e289ec90570a7c08184cf01fe0534094815505ba20ac3568fd913c120ae35d882a99a71c1408184cf0dce552426b89cb22061bdc4e74cd187be47e42db490f8e0a040c26780ff002e05340aa95370dce1ba448791492786268a665c26903c9243e26780ff029a04cc0aa810308fa0b744874cb98d260aca600c2110fb1243e26786e70d5e1a64356869d1142243c74c815722b2130caab8cf314422e1c5ac81cf0f4d243e97989ac8e0b133c07f8017029a1ab40aa95370e0a243c600805f0d321ac434e8cb91812130c2b78573247e33d4677855f0cfe551405e4cb9899e03fc00b814d02aa1c1448786f91801300e60186af0d6255c44fc4c038d5e1ac499c4c0182520b7434d86ad0d621acc60c8c01162e55bc5b3829f0d761e5416b81ef259a51c2487c705099e03fc00b814d0252055416e95370d5a1ac4359890f1806306458b956f16ce1aec14f882b85aa1e563ca87a08e271c4c4154c0399e60df467a85671ad9243e38284cf01fe005c0a686ad0d6212f460486f918011c1626787050d621ab460486e7220655aa382c4cf2a7d15660648068802f133c07f801705ba053c2ac80730e0a1ab435886b3147e30241728b148e0b1a6434e909106d2157c261455988fa54dc2ac838b072e353a2acd5370e0a01c435786b10ab2243c6a78d6306f215c40688d57081a06943b087651fbe1f8caa892650869243e35786ad070a0e446a38d49081a15c406881a50ec21d947ef87e306c210e42e686670c3d15660b684cf0dce01cc03880ff002e0b740a7805d0dd21b940ba816f0ab20e4465c8cdd013243048ab83fd07661ffa2acc4cf0dce1614039807101fe005c16e814f00ba54dc3748d63197a337c2b880992182455c4e585590fff2de41874017aa6e133c37386990d3a005c23e87050ffe350c6a7813d0716335c2c28d6328da06542b887430ec21db40b689cb06f213223ffd537002e11f438284cf0dce1a64359869d070a0e441cb8d3b1a92161409e857119a21324a36819516421d0c08187610ed91c1667a839119d5005ea9b84cf0d321a7400b87050ffe33a467a813d070a13223ffd573002e55bca9b85710ffe04f46a183971a7d1ffeab785710e0a54dc26786990d3a13241c2837f1ac51c1635786b10d6628fc60181cf1629005eab99537002e1c146848cfd027a))) (q (ReplayFast.packedGroup 6 0x88e2e88d6106c104ae0db8db900f206bc6da8daf2bd6128c6e481a70b9a32ac6e6841b04460c9c6e1812b1b8a037c6d98dbb043a2192193c0b9036e06e42cf802b1dce14648b78326844736d46d7849f1b8e128c6e481a7004602f421184271b8a370c0958d71029236f41cc82231c32372a095c31700b600d480e87090f8204ac38055eb836e57846dc55e9884e37223e8c40d006a56f439087e30e3e20b438b87cb0f7e03346e6866b0ba2453421b8605203a0c4c1ee87d1105e19743318285118933ae0668ceaa64f102c18a83ac8e0736cc3298dc301a210341ac83990722371c6df886906261c0c95b90750cce19cc1e78dbb264e3e82af3c74524f54c9e6d9857101a2103410185cd06ba1f143b194d303fe4c3401593970346065c6e4470380860c4c206805b0fbe3f7ca52907306ba36bc24c85cd040a36e403c81ab0e06038c09a4e198cd638646df8313264d088e11183991b95579618b835c83fb19dca62400d8ba63732005c00b001a07f2861c6732185578e06f95d6abc30a146e6550b84fa092ca8555cb8932128cae555df80e603827a1c40f1e8557762088dc4abb70c2c6de546f8fbe1f6c3a1946e894f017425355d9832e15ac2a555d7ab8e3712aead5c71b8a373420d837f1b81196e3398dcc8ca70344205839122e6194c0ca81931b5e36c409f8dc720ea1f7c7ef949f09324522329c39122e636fc068831700b6102c03d865b06ba1f047ef872d0fbe3f841d694c50ca6373232dc39122e6196cae9c3991b8d196e068831700b6102c03d90750fba1f6c3968817075a196c6e655d18bae3732ae7cdbb043a034c1408673040a0a3c1258db88a87150c21c55cd806a56f2ae5c1351b5d572640b95c788223732ae2c1af1b6a570c8114a019b7236d46dd827104962802ae1c1bb036e36e40e180db1b7609c4125838506f2372c2e392f31403087c50055c185023732adfc41b1b9956f6066806690cf034c33b84388cc330046db80d30f961f6c41e8fdf083610e42a185cd231d150e20d8843203a0d843308dc30a86219c6e453278ba24bcc8a693270c0956ee18b83151b820de46df528180f24a0294ac3971b9619b4143841b0bae4a54ad8c2130422372c6b88c01072e3712600c5d70836034c3398c011ae256ec1078dbd0292371c6d992b70fbe3f7c1ae8361062e198424d8dc32b623722addc673050e175c20d9295a52a56e62eb841b1fbe1dac1ae801524613006069828718014d6e1f0935aab6f033c0cb865e9f5714747b149059b6606546d784bd2291197e33685d3042609fc7d58079001a36e448281fb04921dc412187b30c42197a7d5c27f00b207b47d581a7035a092411f8db8ab6b065c6d94fbb800600347dd55b380de35c2ad8c195032636bcad7cdb12b5b03cc28e816a90cf1034ad7883d0f963f7c3ed835d10ce0c4c1e795ad1b7d56be1408673081a198aad6d4f10a3a36c4ad5c1931b654066a698db88cc3003c140867301a6103402d873520321f8c3d984390cc20f3c18b8dc3062218849cb85691b911e263c489310426087cad4cdb72b4f3e946da47898ba20a04339840d0f121f2c33155a58eba034409f8dc70ae2068a954cdb30326065c6d88dc9229212f495455a3819236ca0d2c1a51b96085cad141a5870a370403c82870bae106c6d983911b7e0c4c02c8397073237146e3835d0ae203443e28fdf0ec61f7c7f081a520ea065c0c9816d1c6e3724a1e8db0ab4704f46de55a18cd619b46e2884b1b7543de87b8feeab3f09a4805559d860a022c0c8559b892224d48944e23817a1bd46ebc4230d0912c66eb8e22895712c425586aaab3312d425d8f9eab2f341467f83d71961565626086aaab2714ec1fe4e37ab2638dc1ea8dc4ab270f5c1e88dc29eaf03347ab94c4999b341c6668d012b063302ac8c42707f9563e189914cab1b1abc35981af03d1562e95c8c7aa56f103495b5589882255c29dbc32f08ba4edaac3c6f914c156166b78d570bae3472ac1c49f002d5606029835690830304420557f8092049aaadc04d0d5e1ac4aad557d87a25314311957b8fba1cb41d6557980a2049aaadc31b2ab555de2ea8cf6a98b0f44a6250398d5e1ac400e9038aae3033421c900d00d155be00b80878d5a1ac435980872ade134426a8b1eaadf021c35686b32ae255ba043c6af0d5a021cab784d318d6073c53440878d5e1ab435884d109aa021aabac4d3149d55ceab985d30baa3562ab9cd1f0ba23452ab8c4d3167d3fd67fa8436aad70f9c96d555f8f8618346d3c01306b536266c48ea51d8e082c6d34d89aabe08641068d88aabf3a141128d98aaa3080ca698e4aaa935524746822d1b09552611082231b3d51468bb943328a14dde28a8166922f117c48b85089b4b3694aa893772a923694aa893771b0d55466d2821f044a08346cb554984263612aa2c1591f05550e1f4851329e14d1e2c986c9268e178aaa0c3730b85494e35d9252aa7f14d4a094e2588ba134c2404ddd9bba3892a9ec4f3220554ee1a48eccaa6f111c3228680a7770ea49dd8508a68f4d1c32183730d013cde3268f36a8db1a8c35385e29b47094c11a8da30efd4f2e2c6937988c24c829bbc21904560894741534da8be411e8238252a67304a416a530b8d9217a2979cdb50b5a36fa966c171034148b6364922ca24f13dc89352878056) (q (ReplayFast.packedGroup 6 0x35c41c283831b66372c6e384c70b061f0ca37812d0ace1b1c43585f712a90c7e014854d06e2126407b8daf1e86038c097831f0f85153607b8daf1e86038c2048429084a10846e48dc31b8a067403d95f30f8610846e295f301ee36bc02b8409085237240ce8f43084a370c03d88170e2e12746e38375070636fc0fc8d708337066c2148dc901ee36bc204819d08423714af980e31e8610946e1807b0e0d066e2ee8f590e3a196c6b8854d1b7657bc0fc94ff03351d261b995fa8a9b0ebc2a6465b8bba1d243f1837f06f20e0c6d98dc51b8e196c6dd95c70a99177607b8daf0bba1f3e0ca8db28bbb03dc6d780e31fad153607b8daf1e86038c01080bd094e02fc6b88db3032a3f5c383831f9eb2000c18f43afac2237320d2cc01252a37120cdd5f51b9503de6d9819b1b8203dc6e18dcd1f3e0694208917322c637142cd837d2a2906960798db1032615346e683af0042069405e80bf1f3e36dc02c80771e86009c3998813250219946dc8621048d15360cd8dc101ee370c6e68f9f1b6e03cc6d8807701ea3d0c2e685d329a2372c7b2837706fa0e146e48dbf1b8a0a146b8419b9b9a0ebc01081a5017a02fc7cf8db701e636c47a185d70836066a07bcdcd075e00840d280bd017e3e7c6db80f31b623d0c20b80f71b82175c0cdcdb30326533a07bcdcd0042069405e80bf1f3e36dc02c80f31b6203dc07a8f43005232ac0cd83710b9a1b2435585dd1b965684ad591c08337373420b8021034a02f405f8f9f1b6e01640798db100ee03d47a184991eca37240cd8507016a20442a643af8042069405e80bf1f3e36dc02c80f31b6201dc7a192171b960ebc6e0837706fa0e146df8dc51ae200dc6d981930ab2572438b43af834a3e7c6db8dcd2b6236ec2538852834b3e7c6db8a5912260ebc3e78dc11b9a36e4ad88dbb034a214e6758d708f9f0ebc7cf8db714b2244c6dc840900b203cc6d880771e8610a42128dc91b8637340cd85070e6a1f3c42995bb25f735c410a821114b736f43b8c30b1b750ebe7cf8db714b2244c6dc80f31b6203dc3b88dc1085210946e485271b8637340cd85070c460ebc52d47719f3e36dc52c89131b7237340d6840901e636c47a192310bae1dc494087c9033655ec6e48317084e370a52ccf9f1b6e03cc07b95f31b8a37342108423083e370429392fb14b25666ad18d7094b336c4af98dc5083e370c2118dc90a0e10846e68a59072e17aa52ccdb72be637142108dc10bae296297dd5b11b7633ac6b8813d072e36f410b8dca99d70854aed491381e636c4ad584091f3e36dc02c80f31b6201dc7a187331fc2204c7ef8dcd25f61094213841f1b8237246e285d72af60c4c6df95990c42244c6e5839119d635c2accc027048d55ee204835ca5f703cc6d88f9f1b6e009c12383af9b86373420480771e86016439a87cf1fc21c6c7ef8621075e141c6e484291b82175caf243af88120ebc18b83151b8236fc1bc83771ae2372c10c806ea42f084c10c8dbb094e35c28b9c0f501e6107420d84171b9237046e18f6529a1458e0148021081210441e391fb1b893d0e7a18f9f804e07fa7a1cdb71bd70a1c6e645458dea1a7c31844ab9ae2159420795f30956372c1bb8dbf03f256d438b8721101a1f8c2a3885b0a0a0f3c26544ababe612ac83c806f1b6a08648c78db68957103caf987170e4220343f18435079e132c2828544850b015420795f32bed088e1118cab2b3237240dc81bb0956371c2b28dcd036e36e41428079082257cc1bb83851b7e35c402a85c722c611ac7cf84c11b5e0674afb45c7882210b46e18e372c16188c18a957a844700ac1b894d1017210242148dc31b9a372403d8deb1b6e06dc0dd8db90c72188c1118381070a0ddc6e38d711b7e45cc2b283152af6216a111c1b71b720a140d78db503763724af98dcb0b8e35c41128035242e06741118dae8b8f372c6e4842d06f20e0c6d985830b8e4bcc97d4deb80f610a46e484092be601641438deb1b9619ac6d987b3832e3d0a193c5d3050e08640fd87710f660c9a6f5c381070a0ddc6e38d711b7e45cc2b28315006e216c6f587dd04161cb46da83ad0362188c6dc56118822106c6e2884b1b81583eaf9821500dd583610892a2a13715ac0cb8dc1081a58342e8909aac1b15ac0cb8dc1062610341ae8fdf0fbe04b4335909b9b960e6484d8dc6ab13109c2538dcd1b8236fc6b895890b9a175cb015589881a57cc863465babe656246e0865b256d56266df85712c1a0e146b88dcd006e19ccac4560d8ae2372cae38866ac1757cc2168dc31c6e102c21a56098ab236cab03c7711f921f2438b835d001201b27e1c41b00b60a1403c8cebabe636cc0cb8fc319d5581620684272c0a370c80e87c71026534c6dc82850c461992a34c28528d158162e695d12c07080c6db460d8c1a0d6aaffc4112bfd580614095fcabff065402b95f30ae219aca378438abfb129c6dd55fb83f236fa810d02100dd57e63b181a2abef3f8438d81f8abeb0ddc6df55f381a236caaf8d191048d57be0678db290cb0a0443255ed883a3732af5c5e1040156567ac871d00dd485e20794aaa137126c84d94a8a14b106c2088dc106f6371270cc25d0535219633682908e13205c00390a4864f0a1c20486628447009c65581bb037206bc8488db5026a102401a82250932088c6e092172b29) (ReplayFast.packedGroup 6 0x34193c20d1ae20c9c0308db704322234193806300c217bc2f54327841a35c41938219044a56a2193cdcd0ca60c9c6db465f9e823f42329c6531b9a08346b8902306d6370432f8dc5083e370c18b914d0f921c847d290991b69197eaf9865f2b4d194e32996028cbf08346b8803521a6370c20f87d11b89194e6e68327864e02f22e3c20d2b650c9e143820d1ae210242e386ff1b82212c6e2866b064e06b46dc917b035236d22e3c20d2b31160601a95a6841b37343298dcb00ba002c10685cd0ba617446db8dc1040a36e41bf8dc52be6104433585811b6a011c0d7802d06220c641908dbf2afa370a2c0c6531b9608342e88dc10ba636dc2e685812b8608022c0c6531b9608342e685d11b820dfc6e285d31b6e08146dc8db306f20e0c6df8dc70ae2171c21290228a9b092c147420d8ca6372c2a685811b8a0e2c32f8db70e0e36d410688688e0f16046e2854d1b82106c3298dcb071636fc189835d0f8e3ec432f8db701ba017494a8dbb0e0e36e47e882172bb51c1e05e825d08860a6a32fc2030a9a194c2f58fa50ca615342f585811b8a0e2c9c694d30cbd1c0e1408fe08cbf194c6e585811b8a0e2c9798db50a9a370420d8dbf06260d743e08fdb01ba36e450081ab2046107c2218dc305360924a3445818cbe371c2a68dc10ca6372c3c48dbb0cd657cc6d9838f1b7e196c84d8fdf1b921f7cac485808cbf197c435854d1b82194c6e5866b2be6106c02d8db3256e1f7c3f18fdf06ba0d8418b849b093e370c6e48daf0e12109cb0087348cbf15346e086531b961e246dd80db0cd657cc20d8db30bd6408c32f8dbf071e371c95b87df1fbe0d741b08317093657a46e1465f8a9a370432985eb1b961e246dd80db204619acaf98db30cb6426c7ef8dc90fbe109c2c0d4c51b8515362a6836b0a9a194c6e584211b8a19ac6d984291b9215ac2c08c6f0706160a2c0c54d0ca6372c2108dc50cd6197c3818db3085237242b584250b021a0432386430c8a18ec5698c6517d631b40e5858b1c6e3392381cdb3085237242108dc50ad6194c1b58a7114c6160669d85808cbf15342108dc50ca6372c33582890d0e197c1b58a708cbf0a242108dc50ca6372c1098db706d617722a6c54d1b6e57140ff454d8a9a372420e86531b9636ccadb95fc8a9b36cc2a68193120a36c22a6c6531b96129c6dd95ef0a9a197a329c7070ca636ecae087031b5e0e5c6e28db32be6574c332c40d032a127c332800f2abd194e6e683911b7e0e5c6e28db3070a370484d86531b9256246e147039b66575409f8dc7070a0e5c6e08dc50ca6370c38483911b7e0c4c3818dc909360d6c3df95a48e070e5c6e283851b8236cc3298dc30e121c0c6dd83912b111c266d98197032656bc6e447038e061c1e1c28dc08e0704fc6d995f31b8e15c409e8dbd0e06068c6db8761041e56e46e647039f4a36d410d87031b9919960ca849f0c19196e20690568bbb36ec33b95ef084a37346e18201035e06dc6da8db9043e1dea111c2232bd50ebe8c78db5017e0814a858db886c700d4b04431f842257bc80741a5862618320cdc5950b9104c602e929281ef534c6dc84170c461f2c10185cd0cc901ae0cb9180801701ac6e095bf1b9a002c6e48131033601ac6e080f71b5e3d0c0718021034a36ec8198dc51b6606548b88d71094e109c6e1807b0f8506960358dc11f3e36dc2eb800b1b9204c40cd80f71b5e3d0cad887cf06c5066e0058dc9026203dc6d787cf034a066c6e641a581ee36bc7cf8db7063e0b3c6de806b1b82127c6e395d1075e1dc410881a4875f3e7c6db80f71b5e015c7a18027250207b46dc81a9047e36d48bd82491f5a36ea18fcdcd01ee36bc7a180e30e0e066e0358dc11f3e36dc2eb800b1b92066c6d8802900f201ec4358db91b86109c28e83cd0c5e49da098c021017e57cc05e84231b89002e013800b03fe36da005c31f00d637046e685d701ee36bc0ce84a31e86038c098800b1fcd0c7e1d78dbb01ee0c7c6d743af9b9a57bc07b8daf033a01ac6e084a31e86175cad88363a1ba53341b141a5829235c20cdcdcd00d637047cf8db70bae03dc6d7819b2bde04c418f8dba833701ac6e0841b1f3e36dc07b8daf033201dc02b8f430e663ec40cd8dbb2b62069491887091ae1066e07b8daf1f3e36dc0cd831f859e576a0cdc06b03363702098c06b1b8203dc6d780e3004202fcaf980bd1b8a108c20f8dc90262370a0cdc41b01ee36bc03b819901c63d0c383406b81ee36bc3e780f71b5e066c7cf8db7059e36f43b885dd1ae20ebc18f85cd1e8657bc1088fbb00d5177618f802106d601cc05e43af875e35c46e6854d86fe57721d7c54d004e07fc6db8211075e36ea2a6c54d014e01ba2a6d5d701c602c407b8daf0e2e1cfc097837b06fa371c6e5849d1b9215346dd822b0e3e1e3c05388651b9915360109032863f03dc6d780e3005215341b884990bba37141bf8d71063e02c4053812f1f7a1d2218fc54d0bba37141bf8d7101ee36bc010865b1b92067418f80bf0179196e2ee8dc50042196c8198dba8cb717746e2837f1ae203dc6d795ef0f9e0c7a2eec0f71b5e1f3c2ee8d712be6571c18f45dd805215341b885dd1b9212b46e3849901ee36bc7a183851b66372caff8dcc8bbb57cc21680290a9a0dc4237849901ee36bc02b8f4301c614fc0ce840f063e))))) (q (q (q (ReplayFast.packedGroup 6 0x40c70b4a83880e14b41e683fe94b718649624a5985ce4782053c4d90fee1fec3df876106b602c405381a0921710642b3849b06b6242c26c4a0f89963cec1ce4a019cd637841278e72926350fc7f48558922f1db47db905c9227039c39b4905831e01240c6485190a2527a480c23526d9189e31391a305e1229e17e86472469223647881dd065121a6076816490cb012404d485380fe08d4425c1f51bf512e60e7860126810b2e0ee86eb0dde12e488b82ca8e6313bc39847f19b12085caa447d99b12552410a82091b211f4631f926c8f9f00ac95282448f870eec8424789804e006c0f3478590363e5c90285b08e131be438486d68ef7360c2b58dac8ee32cb45078a83233e2cba3b7c32f1c751c46360860109a6389417187108e930c04a2b82ca8e8f0cbc2d7473585f6442a399c5930c1e4e62384c6bb0e122dfa397c23305e11c2635c86bb1fb22dc2381c30503191bfe96491bc8cc3073c8f5465386da48e22eec301221d171e5748ad908622aba2c0c4451e99153608189168a971abc92b454387522404726451585420744a9a8235113e05cc15c44c188c65462242c1032486121225cc34106aa1234a2a44ab8a5a109635987f0875f0d0c66c43638692124c352910c8653192c2e443278c8218c2148d2c506510a3e07490088507134c96f424b87764222092c1db024a0b2a106c09901b23da412041f981b202620fbc6510b1a368a0f9c0d7009602747998fe282570fb49a840f7819e1c0a035c0d12125004618a9168801b0134a3a400b801a36dc00595e1203100366f5800b801601ac1068dcd214a0532005c0111b6e002c0358daf001a02fc1068d7103fe080c7d28db5043a08946dd8dcb01be17846e28db31b8204ac8b8400b80d636bc3e780111b6e002c00680bf041a35c402a85811f99002e006800b00f201ec03b8db91b8636c40db8163047e05ac28b959c802303dc0358daf001a02fc0088dbb03e61c7438f87630f1e36cc1488195207d07ce07b8326802301ac6d7800d017e08346b88db3032a0044aed40f7841a4bea035c0f700d636dc10186cd050501ae006824b1b6603dc1478dc1097a37240cb80df1b8a103c2598dc70ae208346b892bb03f202fc02a806b06da298c5c4886b03e2205a035c00d049636cc06f8dc501ee0a3c6e084b31b8e15c425e92bb1b9207e424c80bf041a35c402a85cd0956370c03581f303ee2882147c1f90f7e03dc24c88a71b990a0e0fc87bf001a092c07b84991956080c2e6922109723704af1836083f308346b881f91b6e1c5c1b195a683f31c5c006824b01be371407b8499017e08346b883270432082c10a8dcb1b6a36f40fc8dbf0f0a36e41bb82831b821034954872e849708346b88dbb049636dc108828f0e2e0c9e00680bf0b8d0a3e40680f7051e370425e8dc90966371c24c8db3032e159caf6854a851f36ec193824b81ee32ac1258dc109721304910424b9b76003405f820d1ae2092c38b94e92b4d092e07b8dbb093200341068d710f7e0ebc2e695bf06c103de0058134801b08346b8800d01ee36dc1088dcd051e3714125820d1ae2003407b8db7042257bc037431f806e56f2147cdcd051e3704212800d01ee36dc13f820d1ae20df418f8dcb107a19b42e98662884b0a3c6e08063081202f2193cdb704fe08346b882112bde1f646e6428f9b9a08346b8800d01ee36dc13f82112bde1f62142c51502c9092e38f878f126107b6125874700cd03de030800d041a35c40f68dc51faa370c07b821d2b4d03de00695ef1b9a0a041068d7101ee409a0f6c061001a0a240f68dcb017a0a3c2ee82851b810a3e6e5828f06d63702147c00d050b1e246e641ed801a08346b881ed1b82103414285cd1b9a0a043398327051e08746da86610cc50a3eaf7820d1ae256f40178009006e00d44218dbf1b6a1f1c2df81af0f1e079c124828e864f19cc206820d1ae257bc38b87210f7e1f8c2a14285801a0a241068d71231e36d401a821d2b7a1c7c3c795cf1b99088e13e854c83db1784111400d9b7600346e5832703da36dc2f0820283db08346b881ed042a296a0f6c6531b8a57cc6dd832700c60a1437f8dbd0e6602f43848409085210946da8dc91b8637340d4807b24660a1c7d8873503d91cce37f8dbd0ca63714af98dbb064e018c142820d1ae201546dc807905063f447d880bd081210a43998dc90e6b4aa490f8dae8dff1bfc6da87091b7236ec1428fd11f921c5c3298dc5041a583c6b847098ca637146dd832700c600346e5820d1ae202f470c8785084a199c6df8dc30e0f00dc7ab46ff8ca637146dd82850dfe1c5c7e492331b991bfe1068d712be61dba329cdbb001a372c1be8327850a00346e58dc1064e37341c48dbf062608346b883891b7e00dc20d835d0f921c84b044327864e408c6db8dc50ca63702193cdc1064e36dc37f8dc50ca737341068d71050e33ac32946ff841a35c46d980c9081202ec02a800b2066107c6f58dcd1b92370c0cb807b1fc23f7cae591888ca708346b895f30fb10c9e00682850812372c6e686531b8a36cc1068d710192431c1934653841a35c4b028dc91f864062193c3891b7d0a161938db71b9a175c6e083271b6e00346e58dcd050e0df46e2828500c602f2142c429084a37246e1807b06ee36fc1068d712b6a0a12193c5cd0405003619385cd2c06) (q (ReplayFast.packedGroup 6 0x1e1c3ce8514a9d31bac31854d588c25512a67c6f914a95336149830ea95b1bdca54c6f914cd51f627c8473823e0b9c09885110d520b9c17d947d08e542ae02990aaa93b0e9c78e54978df62f426ded1491b7911ce78994c3067211caa3ec2ab0a2151be15382a115e14a26324834f0a6e4a22a35c34524c9519e29c849686c713e41b14ac18d6251242448f9495632ac456084d315695156633823517791c4e47087129df319ac33b8ef8a8071e1c129460d87ae00f4189865b2aba0cd2007d55f001e18329fbc519084e519a9f8c6f918d1198e20882810ce6198a87ac3a921e94f9e51e8bff0bfe2fd29eac6f7269d12567908494a78f11f448553bda232124a9ddc16d253111ce79094be88e311cc238802ca737134c26b8a4ca73310443398438a6ff0bf418753778b1a19449dd53759c9e55e42e452ff839e4bfc69d47a58f4a0d0c22286c508ce42541ce536d87f2435a9a7cf2318ee31342688c2aa68f19042d19341847a18ca74dd595025d3a4e0338e2d0066002a0fec0d303f937ce7498df3049a3a6a993c5a10b4644627cccf990dad416e358905aa6374c6c4c185f312fd4c6e2fa860113d94c6602b80591c854c5e350869f0a421bac319530d8aa64822861c3c11e5d3c5e20890c29deb3c5c3368ef4a5f7106c86352f3893e527a977c189032214bc0b54f5b9eb63eda974c07904fa3f82966cab50df62af250eca211456135c50e52c9955a2c445ff8bf317ee074460047cda20a1f34a4f52bb865e4bbc3a352b781f644a49bb8490a5531a8c35385e4a54b11840ac8dc0a52b073c2ff88aca527546435290f8875f13e41d7528182b23e6c2b6937ea35346a47c541778f561ebc3f4875910123e2c0bb856726fd49fea3d8ff0a4d7184c7e852578c1e49ca921c345033545b62aa916ca46708cc986521f8052007c0934f7782b223747bb8176a42f49d49cd521586fa5502906c15908be48128e0d1c10ec14816a5694dc96ab132ca3384c895d72bac4cf810316a947063a18fb69d6306ac0d48eb0a343118c896518982b243da3b4c0c30ed1169685885a502c519861508660a3032eac4d8c9b102062c0a8b9c13324e145c62e483770b8945a6235855b22561b2c85e84c6a2c746a415c513d88d644ac85892d2a2671a0c1cb868498771be437b8c3aa25f03d409a512782c6149288ec6fb17fd1c3e230870ea233043c08e802c9f77064c7dd4e378b3638da362c5330d891cc636687308e9f064c3a75117806e24c2332c0d10cc938be06892b68c17182c9a343b7876e38ba887c0792a21442e06594fea21318ec9744f55804e3d52834c2ff20d135fe1088d7ea20b104c93550dd87a24c9a789c4f91e25434e22990b6a14f103483944ab8c9a12aa852c25f26d13e4e1318f92824b0c040924d6d8a5235b284dc537224d42662cd9514a08b0a548224e2d806238b2849c49b2951421e0b7949ca0af138c884503f8a664852813c63d210d408e36593e4a03318ec8654dd380ea374a807c0d92ab140262989464970301745c04fff8c8e51aa7f4c2fd29213f9e27a911c9eab006c7aa4fd78a6a51f27e8d24727cd35fe1448d7e9f9b14cca014fc385c24dd27dec51d27793e560278f949f77030c9664fb7833253e20f9c26903e53ec62998584850b0934a7e418181da06041424fad86121bc27cfc51d1ea13e462998649088a0d141fe46d98b1217cc26986d89ecb13e488248a98ab614ac95f92db11512d3e2c487f10be2461c3a34b3b8c8e4282192c32516763d9437d8b4e9f0b1afca8946898532190c30c86889ecb4c447b24f7f9f8e50aa7b2c32527ee2cea36cc6d91ecd3d5e3c1825a9e9b055c2924f4388ca2502789c11d0696124a5a8c29d10912d26a6f906f09212d0e29a82ff22792c9627a89349637117c7c5850b161f03fc9ea4b0186da1b3423184c2924f14d42bf46c589fe44ca27ec6c5223d115e2c48f12864b0c945a794090dee2d42192c45708a213f45a8920916022d2437586430c8a249c192857d16862c3c58d8b25099e17cc2c48b31865e1b6496f4b0189fe13f45a8845108ae15f498b8531161e2c6c340845724122d242f78619168616243a388210fda0a0c7ec8b2495ef14c4a4b49998d6244ba463c5332631115e22884570d0a231c7c246d9a3421faa22bc5531662155459284610c8a2c3c2ab864316861bb4375853f118e3dd49fa82dd08ae2bdc58086870b0a1b6415386c10bde133c5a886d710ae3e0c3f3815702b20a0c4cc8f91163505de08181769e6716c48e48dca9e5f02f42ae85230dd61512291d0a70a453b4605e8e738aba1bd271dc1c703962d1271bd0cb0c7219047974dfb868a44326f5c537091d378686d8e4e9bb74a1c1914dcd8bf24f1a6e5c2a10571372629a85849b8f4c6c2784dc5839e4c6c44c4dc3839e17d49a782ba9b830ea4906862489f71b0c27d4dbf9efe3d9a6decf0f0295066e31e819a8e5f1cbc3194dbb854e21226dcc55b1b6f11ac6ed4db586b213226d9c40d086d36c601e833329aa020a65cc1d110363e5c65c85b08fe3134496f47d98fe21f626d7c32f1159368e20691709b1306540d04d71832a3ffa69dc5890d7a1a5a456c2a124fd08362ca824b0c92066c45681b10096098c1064ceb8d925002655c3451da130062f9911896e31ea440193f105e5004620b8010965f) (ReplayFast.packedGroup 6 0x439a444c52d209521d62d094b690e318ec34144c78ab6131a33ec0370192499a33dc33d1bd5044600c81210221176601a8d708adf0c4c199454383ba192ca2d424182ae258205dc649017504c631f80bb8a6643fa05bc64520b5018e17f830e80c33df44a2405f88ba36ea02ec40d218d00961038c94804719043194021854e07c416940198cf6008416e91d9003202ec44a401980420b7400c91d92936018402e91770bde186405d895d12ca239447c858905be1afc0fa82a711a248dc09881c3123e44ec40c870b08ba117c1204019804a19f433d829500420b7405b80610032008ca4d91d9112a22bc4b282df03ea234402f955f0132176403186190cfe079c2b78575047e2802031c019016e19ec14a802105ba00948ec867d112a0b7c468805f013221d4a4d896503ea22bc031806100ba150c74b890700fe380c1168d748cfb19ec92680bb11c919ee01082dd00ba19ec37d85d92a8a13fc847467b80420b7401291d712dd009601082dd0df2176427f802480bf017c02e95408a870b74030805d0032008c8bb92410fb10f662c493ac858701fc12d402580be01740a94021804a493401086f7058624a41ec86f90bb213cc37b805f00ba0534ac48af711c603fc08c88cb0a7e154c4388f6112721e4c2308f7d0a16056447a43d9a49a008437b8025058624a437c85d900be017448d84ff029a423c47180ff05ce389477588ca8587493401080bb8df2557c2ec4025a49a008437c85d909d645b2010c02109f223e41ec85d90a86259448f86fb12de19ec4ae861905860cb4886806300ba3a5c483902712d6009405d83c70cfa2394495845d0d7a190c2e581c30d4e161c153870b0f261f947f6913911a203fc43dc2fb22611f5e2b086f48cfb018c03088ed127a0ea4657467b804255ec1ec85d90df625bc161891f065e241c44a86450a86259405d806100be126422e88e503ea15f4468925d05ce158446b457d8bea49421ecc4ff00410b0e010854312ca13fc267806300ba176437d896f05861fac40f83d9120e3a5c44a895d08e717d493043d9899e176416187eb103e1bec4b7891f08e6257432183d888e716243a385f511290f6626785d905861fbc3ce87eb0faa1bec4b786190d0210b41ec42c3923e19ec94e8241925623b449e402180c6017401085d90df625bc12082c308e6186474b83a10746241c196842d0cfa1e6c3eb87eb0faa0f661ef83d911ca176437d857d12dd1f5e031805d0bb21bec4b7861907420cb448f805f0cf624ac36584c908b6120c07f814c8f4b14f4378467d923e018c02f87d70fda0f641d3867b125649c4476893d075218c44b5467b921a3d9a2bec3a7294e02b444a88af12d64cbc03f83a911a221d449e852f21fd11ce12080210bb21bec4b7806300ba257423983a3088e509a239c54312ca00842ec86fb12de0904161891f00c601742f7889508e60e74196926110461ddc47281f50d0a4cdc14488af039608ba2b7c89512ba018400c8023266e239445781e703ea072c74444738df625bc44a85ef0b12018c030805d085a111c1c4867f120e1d1c19788e5104207d43eb87ed1d96366c75b83df07b21fc4209831706b6032c01890c48587191432195590cf6509a120c0210bb21bec4b7854312ca02ec031806100ba0094120842d088e241c23982c30dd6191c31d92690cf622bc4b58caf07420ea4196893d222a119429280ff02ae437c49a887488e7018c02e861923cd0b0e010924f0a86259449586bd12ba162423986b1112a17d416144739256176429c852b10ea24f42a0846111f23de447242c392ba017c02e8f5d21fe22bc468887b11f2053407f8f32848300842ec86b10df625bc2a1896500c601741d1839d0bde1864196834312ba225493088230f3a09041618f5d21fe22bc468945f11f10b0e02f805d091a0532120c89512ba1bec4b780b70032008c323863b0cfa22bc04e81e70482072c706856f1be50086010916d125500862a189650afa14fc2a9893d08c20b0c01082ff0a6a440c2c2896f088a241c9bb896b111203fc08b889511ca234414f92ff12ba1abc31e86f08587154c49e84610a7e12644b2805d0d6214c4a7084730f4a423c07f955f11a22254472890712de0a7c9bb92ff12d625741a4863d03363d7416186f08afb249c57b8021893201740108019111246dc847454380c60174a4d896f0df6542c2ec896b2a2245b449585430746183c4ae92470afa43c4a14524780ba018c1d185ef073a0cb48d688191efa45b4495853f0aa624f47268fb1120d150ea4d950b12d625bc37d85d9248e183c4ae8389088a241c21686c900c601842a1832f123e1e4435285ec8a871bec2ec85430de95446a4d896f0df65442888c52b222150a62999428a49f138c92755a79f921c5cb0655a5881a0d6aad1c5050789428632590a08a8714fc2a98543127956860c683f50311557ea7c955eab3319441925595865a448aac4c05f00ba13e408f814caabf3f34aaf557d860a025c326827aaaf7140c277892aaabf13fc228955980c601741d18619285104c627c811f0261551602f805d09de054aaa0c1170295235e46b8e40aa7b065c0d04d87841e361aa8ac6470849544e22886848db30cbc36c50f18a6243c2a88c4ff0bb1542e031806129ff166c93b54fd89a63d9aa7cc5312a79145640c88230f16))) (q (ReplayFast.packedGroup 6 0x2ddab04c6a705560ab4886d0c3221946e622f91b8a84713bca115605a5b64d6c1d0560388c2494a57ac5fb05ca2bd284ed0b122520b22090c303213a0b3409090f082230c0c08890f105913c962f786c91fa21b94a5886871eea0daca0c8f2524415806a58868706163dd4a929418abff1be44d255fd86d61582afdc4f92245194e3668652ab5f4344ad75053854e414a5bbc6b90d762ddaafbc54f15ed518e3c19462abeb1be463655f38df2276aadcd5b904e557be08191aaabdb551488a55eb8c9a416a6dec53905fe3e3c08c81911b7a0632af4c0d904ed3c163588f049c0f08d403f8e06995f13d465755e58d5e192479555e38c924972af0c46f1e7157760ab807d29e9576e5c68ad718e62f0498e82351f19575e2aa95d5a07e02f2767c8dd02063b3c3cd55d38b3a17927a8cf510de94996182854aa12b425437a433f867e4992522ca450bf6308aae8c04b009e0642ae2c47f0fca1bdc7be8b2716223934599538786924e1a9b3d3672b89573e1a79264a17f156c85f4f6d8a6a3db2ae5cb11064a0ea45994a45948a17dc52455c99492134c52855c7861e15fc8198584ab8b28542fb8a16ab8752a42fb95c18df2298a9cdc029003e3e8c32595bc947f4e6c51f4307860e1bc28c5d18b061d4e462749390ab7f3c8495ed11925792f7626b84d317b956f62f790c311e2170a9acc34926b156ee2fd8bea92f71be44bd55b7869213e4adb4ba5974a13545d352d786f248e67d29238937b4b5c4de4e979d2e012ca6883feab734bdc13b55b78bde52242e186a50b3246daadac5ef294d56ce2f79489069e4a242e195b18b324462227c4e7098110fe227843f017956be8f88f0f074935b627c91151ada448aad5c5290de156a62678dc8ab4300ac00f81e6ab13006c04e557b987e319489c8c1aa7c74f8cabd85fb2b0d4d5e17f9356aaf71be4632555fa2a6109caa253e38df24f8aaacc1bf0c695516232852b2a83449c0768524aa2f1be438955118c761a02a85c6ed1fa1530e35884650d5552c6221949b88aa02f2a47c32d1ecd4fe69fc8c10947f28fc26a8a40a8eb14dc1a88491091e0cf488c43518a6e119c790911906a2125aa2bc27324ce09daa14c6eb0b09509e3758682a8330dac2f554078bfa17cca01c6f918dd4ff637c89dea3e747cc7f853f589fe4fce79385849adb0ce488c455189fe147e7938dc88783154428f8d6d24060ef41e092e4a79f1bdc63453bd83863fb29dcc6f727e1458e22e810322c612029d0c4611f054cc611981c320bf417c833532788be4f847f851a189c2468297fc64524b93b7e2998ede96872d0c49352af854e4a1611a9216a4e318ec35885371f0e3eb471152698a823de2933c04b03d1246e31d891a9f0f0a647c352618b161eac3d6881d0f0620d42da889f07aa18aa7a6c3a71e9949464028f28a49f07441708c00a48f215436b5053846a414a920c15908c23ca42c5890d100948de2a98af6a44b0a7c60049238d62248a90bc3a908c20564942850e9237246c43a51fb9fe211848f9c159274120be40c882f279d3c1623191089df711840ac853f1f05384e2af80bc9c23038405e4e0f9c2638441e983d11c1d384677d83d71c213bf67a981e89c27384c78283d51df9479e0ca91d9806e24ba8eac16b29e9432688d85849b43155c6d050ab857a42aa7ebd203017a03648644b258a723f5c592811909ea519c2c2857f009a0fcc07d95a0a39f11746f94ac1a04602f200cc0191581125600c8494a36f00649de516d80324c9a7cac0191f29446600c9118a263006490b4b4380322d0a768c0191da10b2e00c82ca8e9300643a4488d803222322cec0190b39442600c92ae9fab00647ea400d80320032711c0191c4523c600c88f0a05f006481746178032185a0f5c01903d52de600c8b788e8300643a051038032530a87ac01928e943c600c9456a1bf00649fe4da18032368286cc01923f5431600c93f4a18700648f94fe780323f9a812c0192049414600c90d8a06700648194f7580323dd2431c01910c53ce600c8f38817b006405e4f2780323c9a016c01900593c8600c8f20a0270cbc96f918708e53cbe418882685d70bac8ea4eeb8b424eaa76fc64d08493b3e3f68e249d6f006432283bb1d6e1f0c8128f871e5d1f0e32283bb037e1f0a765c7e5054e1c2a04fd0d1013e035c3424e9980320bfc297863b22421a6434d8e730dea18c405e851d05323a64a1b94f51d9e1a1275bc0190172430a706c6b3060644826f9c5890d7a501a6cdd113283135c68e4919e995f112c7d84a018a76023476f496f836251fa4b5c6a70556259611f947e92bb006414a86450d0a113c21f80bc927b16348e74939852a55f48fa81b1048e006479b82950d36191488490510d0924ae2cd948e925308cc319491fa37a500c411491b837e2344a754875a10a21d4a3f429780324824364863b0b364064a8b84cb11a20f1405e9277291e549c00f82972b1a1ba48098684921b0a9c35d883a920f18ec2cd90192a2e132c1e2802b26610bbe2c583a908be0cbc87a92df109a1fac17792248a8b006431d868110e240cc2a248f98d961c523ffc0190ffd23d607f93f291db01f40c448e5804e4ee2471c4cb1c6d235e0ac807f02f5234635093f70de9232e05091f10096066a457c52d0776148a238c01908e252c401648958d3e) (q (ReplayFast.packedGroup 6 0x51c09c84c788d61b2c26355338d22120aa95c4d31b35546689d8c6ca7a7401c1a78d4703be12528b4c52d22d12d4636b88570b162d449e9505988be4162a64c6af286147b68f684c4a9531634a45c45f2c1d520613a853ca877192ca1bc6af24894ff6a2992db257d4096812952b01794fb61718d9a97ab389461a4bd397aa13545e945818c9213fc8bf83451f2211142c094d10e1a0e7258ad63d162a135458b42c783ba0c0491e82c706760d348784ef58d923bd435543519a8e0d44a8c53d18c86114430c8680a737162c40d8849237a0a749e845dda9a20e721aac58b2acd0b2e1a7911082270b2c0ee81130bba4be41aa90f086c70d8c47e9399823a043c47844258c9610927b2c53502323d929cad0c306514e4630c8caaa35b11e48d65387839e4c729b4c5391c5522362c68dba824b1be459b41138602044c44683290d4e0492846c0c121193e1e3228f86a6170bfc0c6527385fa50da8cbc0d327310a160608284a28b103caec507581a241d26d1c0c91b4544f63079394a26318649c346538c1e194a7aac0291ea90cfe2cb833e8db7015436d44b985ca12e278bc2811e2d423601e908c9fff0bf47ff406b832e01aa87ed4812b3541d62069074937b26f426b84d513713be6aa283c72252557a77ac6a921625322704c05106ad1cce22e82a724f11c0e77c8ef48da714d4a4280ed29e91b4608c85390e05150e37b85428a9b0a9ca9945438a9a3c946df8e090a9a1ccc9ac8f2521fa45fc2c985430bde1b3c37c86d30da248fc5338b3d053e44f493a864b2262546c9cd91e31eaa070c19682b30f361fb49ca9628a27b2b5c0e395daa1fb1534b1a45438e663c942f78303022e0b9c31487350a860aac15681e12b7a1bac1879369032138262a6962e8e67153479286f90e6638224efc38b29c115367ec89df0aa21532702c2ff09fe14d47e69485031a45240a6854b1e1d277e70284ff1e4a1b3c1738b4313be5402702cf250bde13fc17382fb061e423c2a18fa09b7f1be45c64b9b84d24512580c4e3160113a6274895293bf1ccc2a68f2509fe17bc17389df211e3c9c9c849df85ce0bec18785ef00e2277c87e8a59021a3e942ce930b00e60d9c431829a8e671bdc39949df8bde277a399d63122fe15342f7951d0e6602842a68f250df21b4c90f8c7317de2b5c173807f178208d41218e048e67078439949dfa8da0d9c87849538aaa160a2a6c54d1e4a4d9c4a989df11fe1bdc2a686cf1e4a44fc192895313be17bc58e939522fe2c9c269845d0d92439c81b90b70dd614fc8f1832d2b892e5ea1d86aa92ff58e42fb860312fd29169fe85f7291515364a9854d09e614c44ef85848a9b1bdc2a6895313be3c945229639256a2e5c08194c70f361fb47128f2509fe1b447c585850a521c3e7ec8c308a9b1bdc368854c8b531e74997454d8a9a3c9495a8953241613fc2d4917f13be17bc3878b9b13de26d4986858513aa42dc375845f075214fc2aa91e30a12273c1968dbe8e1f13fc8bf8c2717b21b249868585181a42dc375853f0aaa478c9398c0725ae1c3c1ac83a297370a7caf7832d27da465a2a6cf250b5245fc4a989df16c21b445cd89ab16da4c3485b8b830a7e0ea42a645a98dee1b447929637053e4ad44a989df0bde44f4300898114ea2924af7858b065a16a49f68a50a27b0a7c60e89e70206531c8d5879b065a1fb49f68e25188116a6269845d0b512d965b2961b16cd2d9626b84d516c9254e37b8f252c6658bc89e89530c9256ca4a9cf2512a652a2704ce0918dd254eb17913d06923c942f78953271a070c37c86d3243e2e346398bef15ae4c7403f87990f06590612c8235178144f679296330da244f2ae1cb8d09ae2db289ecf252b8658bc3578f250d9e164c37c86d3247e487c5c68103298e0a7c3cd91ab0fda0cb47128f8b23c630ec62986eb2279570663485f318dd277e79389dea7fb27ac2f989e69c1317ec53349dfa1b21b4437b8f25243e3c94ae090d113be1be45f78ad718e601fc1218bc1046a13e470452e58dee58ca90fc6f727f9277e86c86f71e4e277a8cbd4c702061e6c3f68e251f1630c48a0c5530a5245024efd5c121a23c9436786f90da61b4491f8ad7171a2cf45f789df00fe531c081879b00161d643f6921f21da3e2c2408e2525ca055c629845b232e30eab1fc1031c4958f626b84d3164158ee26989ceac7326042fd89ea972f2e5c51455c19e4e5702b1bcb930c0228a2b15c45301795706b18864b0bde58acb1a85f70c065702b1acf252953500c2fd94a8ac671be459e56318dee58be79293f10c0252a2b16c4230de9570eae186030bf6500ab15c6c90b2648542f15629a82e11fab13cc1d09a6310235cc6b90d762dd2b12c6b90d762dea5cbc5fb172d588e0aa80eb02a5588614f8b5aac3f138c88352a98d521a8c91092a8a84317ac70585e506e65082b0ec34b009e125a5c8c46f09991ade35d86b71721301626b84d51809586e2698b72ac330a1c3d949e38b1a278a2a1c3010a85585ea2a9216ac2b110c343561385fe408c86255df88aa0a64aef56118b1a583e1d490529e4b17bc792960b8c862bd69c986890179285657a82e105c6285257acaf514494fe6321844719560d146fd88911fc6165c5415309a6124fe29f1cc131d9e30da792cf250bde504c37593049e4b3c949f14b778d6e) (ReplayFast.packedGroup 6 0x505c49e47118a225a248f082fb0a4621ec07f965d2b42187ca808e090e22351c267905500e60a6c1874d479a8e1bec8b74711a95a1be461d923f19e61c449e7565d8a460becb4491e11ae6070c7d296952d1a43ac4298e82aca7312c63a84d11851214e88e92bb03ee2ba45e88c85173e214c4f950078a7a43fc31e96532cba401ab4ac5110a4621ecb4480ff2d1a5a465bb96912d2755eca565691a7aa150c36b88570fce5a3e61d8e25247d5a368f081d92d1708fc925557b85c633caa60c17129dd44360ec910ca67b0d240cd4f4fa7f216546fd4523ad121accabd82fb23c21e247a785292826148a7a7d57b2d124784ad0878905f621ec359933d08a253047a784ff1f2a1bcc2c154c1a982155c862533d85f65a2418784ff267955eeb44887b23c2013c0ec82fb021a0c3c27f910d267b3e848474bd5aaf61be45ea933cabeb150c36b88571036072c8cf91bd2be9562e0e5958b22e92a9e5538d9b1565562e8cf958aad1321ec1628a58ad0f1bec638565daca659742c68651223a1bec4f08c3d17864a9462a5685949629e451e8a6914e629bc5a78a52ad0713445c7568189a22dba957d2af141106ee10094d3037651fab3fca3f14d2294c2688a4aa21b23c4886567d8b1249a29fcc6430c324e4c9fc52af94be29dc4c18a53145628dc9578a3cacef04d40a655d593ae26dc4e889b313da26b44f893ff07521af4b3b542793c2271c9dfc4d113a14c5e7ba94268a47154cad585230c9e058c9df95d48a47148c2a9862d21ce058c98b45238a52154c29141f78df607dc56c567b93e61bec4f0511da23a2fc2b35c7e5178e3df4b355679990617d453b51a583ea08d4759496f838625bc8d256778b1a414ab2ac5ef204e150a347c68f2caa1af435f8b7caa33309c1d48bd8a34b2ddc79286d710ae1be440d8803234a46f4a8c51a597d230d46338c4f177a46944ec41f794d231c45e1828b03ed46960ac91a4aceb1654b3a496f9236259434f896eaceb45e4a3f4f3b888a3ceab39cc19065e2fc2b38c16b031959be2228fb0a7bf30ac56f82a70d824f7a8e7cc71239e30f2b36c9ed188e31744a28c70acd727a462d8c43128a31aab34c9c713a244e44f05667986644e462a56659812303c4a28c18acc72eb45da9139178559867be8f1aacbf4cd42415541aa824e5c8948520acab59545e5565d979627b46238c5d17322fe49578ae2acb7311c6128bf90fe231c2b2ccc43183e44e46354adf95be2ffab25d64b18fd595e5fa8c7f178e27a45ca8c5b15ba4abc621565593da311c62e8bf9250a2b8a6f1cc47184a13446384dd99bb2378c005522f846a0ea491751758b6a45d42c48c82a3a7162422e91d2aca7321c5ff8b9f189a2ba44f98c63255e2f42238c52f0d421a7ca188553288611c431681c08e8f117c3a35651a96e1bd21dfc3bf0c613dee1538f7aac9f52dc31845138a261bd24b2c91b0d3e2592b26cbf7188a0a0c61141f983f20ff22eec5dd07f92ebe0ac850e974b2e9426984d7175d43be87787909237246c37a48af8aa622baa5ac5891b7546363228447068652d23a3c32f231a1d1ab25cbc7046a2b72b0dcc292c362eb23e7c5a10f9e4222b24cf0f032155a622e956884f309e413956478c7e18c2a74d4e9224d43d60cd863d21ea18c2b1ed0f10f9e58f284ec0bd2c5a0ec41ff43bd85f602f484e83bc8f4b193c3d243bd8aba0ef2b21c6fb187a2f0c5c78c6b18aa31c41539642ac8b0dc41ce564388c237cab07d60f183d58f6353908921e158e65f784d717b142261dc90889a8f31dc60c8bf118d6351c638516f97fe32046428bdf18552b7e1978c2a95770dac2cd916e899b1bec62a42718d4e1a8c37a84270c71076e21386f483ab157c266412184e209ec32095f0822304840ea81db0221093e0fa824e95572b7c55d8bdf15553a2614c8ac09b1f363c11082151d1158d6b1a84cc9b1f363c1048d9cac6f1bdc50356358276130ab18c6cd0b3a17b2b17c6f916bd578637c8ad49f73039c7dc53abac5229da969c6b325a64eacaf04da98832103c6d44f09891e1bac2e44f03971e394637d8b9e9b5b534c9254d739fc60c3a306ce511ae61832502c537080917562988f5c8ba317442e985d51e05174675e85d11d91280e7848dad042a3b62399c733140a16345014733941227ec4fb89f513f22ddc399549385ce0bec16443bd877a149a7e0c6f913fd3a1e0618fc0849f3a146fe824f1d592d8637b86f918e50a9615281508f1b1bdc5b0476b819609fc146878d0e361daca494e8394f2365637d8a689b2709748754d8d95d2362e37d8ad8844f089c11082151d0535ce1048d95049e35d2306cd8d1b2635cc6c28d8f1b16175c3064e51844208547358de91d123a1c728817110f10b26164912f0295416e06481a29e33014402982cc9e2b192482d47038e063c6477b86731e2958a651e83a914bd586e11a8abeac1f27a45e38b95241a316aaf7c6b30bda549c7d286a923c124f6153893cabb70bec173830f19d6129c97c55d985ce475a97cc2e7211d4aee64390078df631d26a3c5f117bf162495d4495a00e0d3c29b864925f24ab402584951a8e026405c80d9079a3daa5ebcbdf09a62f5aae2c9e702b23162adec587229556ce0e18258a733401c9cc90f896af3fb45ab559b8b1a2212aafc6f916b1488e2949222aa8b)))) (q (q (ReplayFast.packedGroup 6 0x201440c919f2cda2f2a1e1cc6b1886316c2a0960e876f29cc51586bf12dd092e29683b725fe4974893802d0c3e0faca6883e504950bbe5bb806102e602ec05b82fb054a51f415582450d661aa43518911055a0a740b482e7225e0f0c1f183e9099e2ac40e5851101fe1cd4177815087d30f0c5bb83e90df2150c55a8ac9152e2b5499d82e316a10fa65bb95f50df20b8c5c4935d0b123ecc8cf43e387c62b2c55b8ac315422a644c382bf15a10f8e37c8b8713b2313c5de945505c6056473043c387860f8c4fc89fd13f625cc4fa89ff057e27da1f1c6f914aa29945188a4d14c6118411a8fd28787290c52b897d1466293c5118a61057f150490642a58d4e1acc4b59647209658f430f94d107c60fa4125c071073d02ee0b982fb016e1acc03086a90d462444155824b01760a94122947d05ce0b2c30f9685057e0ef66f28fa10fb10afe0e1931310a509c622e8354817705cc12580b700c21aa435182ad053a02ecb2b92af28fa44bc15f958b2baa072c40c882110461fb43c3965b1a8e162499a82710e161a3cb2942719cae03fc13842bf857e2b3a138c2fb05ce1acc16695a11702052a05dc24b02e60bec05b86b300c21aa43518911055625ac11f861f04e251f4b4282e70175092e0b982fb016e1acc03086a90d460ab412582a528fa0b9c1658479058256845c082c8859739cc86242a582e60bec05b8061055a0aac35386a30d5225ac73994e90c3e53441e1802d05ce01c48c58f19073d092e5bb817305f602dc35980610d521a8c48882ad055605a4165824528fa0b9c12584cf26122ac451f81cb0a2203fc16682a505df56845c0424b80c20bec351829d055a02dc0b982cb28fa0b9c35987a50a860aac122816916ee1aa448883bd04961cd407f8511092a072c555852305c6557c54a8a91151e0bbc54945238dae2a9c42b933b273512562a186f914822954532871514710ef637c8be9186a27645688c4f177a585c63342cb82e60bec05b86b300c21aa43518911055625ac11f861f04e20b9ca5680bba31602f405d82c10fb2036c6f242bf957e2abc5718ae70bea1c520b9c06105f61a8c0b99401057b0b9c86241ad93c627920b9c2fb05ce0c3c27f8fa125f102ee15686a30d521acc16690ab2b422e0484f40b780c20ab415586a3218602dc0f08f3902e602ecaf187d70172026484e417382e60b2c15f80b72626018415e82c10d4645e41568f390386582435986a9122206b442992ae82e7018415680b7057a0b0489782bf059645e48588f390d5205cc0d6c3bd00e6524a0b9d609055a0af4160931328fa52b42a18f3906221acc35486a312220ac429e893d21fe16f498c957b1ba639947728ec71c2a38d407381ad02e61cea165c061016e0af489782c109fe053a15fc0b7049f45e492540b780c20ab415590c32c120bec2d386b30d521a8c48886a7016e172412286eb0c920b2ca3e84790e6a0afca919129200e3a0c29091272a821574a6883bd231601cc1278d8f0c1a171a127c49515d232141278b9e892b1bec6c58b8f049e31c223cc73501fe5a42165c061055a0aac86186a70b921bac9fa41f78596125205bc2ad05561a9c0cd834d21e90186359887b01fe5a2429182fb23c23e940e1804f1ae601840fb80b725fe21a48bc84790f1256840f38475036a3d4ca3f86b50a222f545ef858b1d962064410881f1efa1d643f696692cc65994b3393352502211c1538b8e9d97111c32285b122ea17bc19693931505395e40c88211efa1fb4b3496632cca3e2cb334bdf98962e7463a8c2913e2320c5e78c6108ba59f25ead66b2cb125be5348a73145628dc5298a4b130629dc52f858d08ba49a2288c5430a224c245b28ab1174a0a9c37c8711109746f411a9193103114462a1851117aa1be41718b7f17162a5c5ac8b87134a056411a891f041e395a288c6f914aa29945208a61144228c422f8f8b0b163b2a23cd67527f107de03082fb2d1221ec8f08d73009e070c7d2852301fe14440fb95a12566079c70481b528fe11e44b7967f10962f7c2fa8de297bf594c8de882110461d643f687872cd2351c5ef8573227205f45f1cac700fe2f8a5efcc3d276e2fc24b7c96f10962f7cb3c85f5184a4fac5fc4bdf97be46f441088230fda1e1cb348d4727d6120422e8be29a8f2afcb0d930117b5212eb258bf513d231ec5ca8add00fe212a5efcc2919062f7c5fe496f947a29bc52593eb14ed11e65bb854312de59fc9848b6515622e9417182a70df21c442c591bd046a20647568ee10e1611e4a38496f96ee1be44b78bd505c658bc5c58b6727d62e1a5eac6f90a861b5c42b881b0fce2f54afa91bd15a925be51c8a6514824fac5304711a5aa3052125c54303861acc4b786f904960b8c5bf962f16ce4ec45c3424b9472295452093b114c107de027810d2219018643d968923c2013c0e18fa50a461444388916f2566079c0da93cf00c24d3cb21824b1a8d01869e7804f03ce06d4a80861f2566070c030824b1d064aec0fb8ae917a232148d28b9e80c306d40e180ff22c201829e7c04f03ce06d495980ff279e092cb4853cf836a03fc8b0893ca2df1c44288887b2d1247840e1852301fe578c8bc924b127a01849a78d4783ee594a030d23f25764cd40fb848118c631dc5e88c4d13e601843f2493d96ee1be437b8b61247e33ccb478bc118de) (q (ReplayFast.packedGroup 6 0x195432b815b08660b6c0d285da884b187c212860d18e231740ac920d0aca399a306c61f1b2a07d472e81590c1910967348ed702b2297c0fa8c5c858f109461241e18dee2f2c51b8b5d178607d476b8ed30ae239e20ecc30105f6017c17390d909de09d4324834503b20b1c91d81e12206165c9d4832107624054039839c8f9f30346118a4904e22db2212c9c716de292c1388c0e858f0c041a2805f0b2a0b1c0cd87cf03c243c4969430180be109418044ab8b3638dc9e244259fb20db4277902305f60b9c8c580bd00e654941ce96231e3258c2138c1f504e10c06180805f0c3e51f47ec82fb0d960b9c9f284ef231602f403983a5284638240aa43c382b239a2180c05f1fb2076489e820128fa0c0413a82470a7a059c21283c3095622546428c8718c62ba45cf8bd113e607d40ac91a6912b225447ac6fb171d225625586fb18ea31c45f88c550e930ea40d644ab94e628ac51b8a771496297c9d58a090d7e163422f90528787017c89e947d1fb20c0413a853d084a1bdc1dbcdbf0d761be45b0923f15ae31bc5e08c5329522fba0ecc2ab03b22962180c63d290243fa138c1591cb9046e17b90e1046604361d3906a80bf043405b8301076e51f41e1810d00be1acc08d84ab09e63a0c3a492bb04e24d3c6408b9f27be3132138d2bb0b8e17fc91f86fb171e30f4b3982a70d8209c23a4cbb517862eb45e38749179e21ec5d144f38d9213ca1e1c05f021a0c041db947d0a224ccc08d83c307d64aec2c5889518c62e7c4f98c4d18ee1b049344895a6660fac95d858b099a1bec4f08b8f187a056415386c10d2e1ec4a6e4749946e2f442ff8bc68a27119444a8ef4860351f41db942d00be043408d8513060212ac1db947d0a861bdcb1285ab8df252b4679923f18d24fb45f745138d66017c364810d060213ce32090cb08f3144c7ae430180be043408d83b728fa0c0423c942d0dee4fc4b128cf30a8652b45b0923f05c6505c5a84479876e043402f83eb8d92166c320863329a617b41b587d6859311e44dc84611375046e307951c821b017c08686132c01043602f83eb05ce0bec36495250dea157405e80730592423c08d810d0b3a574c1c095ee87d70edc17382fb00be1b2437a856126be0c3a1dbc3b700bd0f663608f78876f13fcaed42bf8b360afa177c61326550b3637b8bc0857f0dac2138e3724ed0a9627993f280c30d9c55d405f80c202dc02f424b8b161634535405fa8fa0184180805f057e092c1528b6f16fa2e645c78b9f0b562e545a782cd09562d8a152c06128fa017c15f824b0a220bbc95d950107ca0a9418082a7076e193492e933307860b349a7858b1bc619448ee43b7aa020f942e3874907b106b68fb8f2f1b99017e15f947d285a0afc679947d054a0bbc2a182bf049601841db88f5247e187c5bb82e300be1b5c326925d10ae0fac0b392d91b760b9c2c681ad1cca056462b48f585de0afc5b0424b84960182152c06111ea29e437d82a514d123d615f94ac90f7117426893ae90a731c437d8c84908f1bec63547898402463ca8f42ef80c202dc177468f8df22d9a24ac6f914410fa637c8bea87c71be452042ef8d660184180864107c656aca3e82ef2a020fa41f284950d1e1cec3c487a58b562dba3c4c6b306021904ad584ab0e930a9c9a7923f0df644746388c3d065e55a239dd2e1183d1a3e24a83e907ca1acc03083010c820f8cad5947d05de3c0c35983010c8256ac25583d9854e48fc2e3868f190a313456f83d88d1f1bec88e8c7123a630f22e3cc6b0a471bec64044958d660184180864107c656ac28883e9a8fa01841f186b306021904ad5942d00c20f8c35983010c8256ac679806107c61acc18086412b5612541f48b7700c251f41f186b306021904ad582ef2a02148c255805f8dae215c3f386f72772444cb268be10b12017a291c6b306021904ad5923e87d31acc03083010c820f8cad583b685df190418081dd05de066c1a6833b04f21d2411e810d21850f8ea3e806106020afc1f482c72a020f8c28883c30a460b34b3f85c7277e27822e3c5230b564d3c1f293330b8e209c30686fb18e230f42c481f51ef2126c2ed45abad062df2166c5110a464ccc34782dd2cf63c0c1f282a70b5631dc63891cf0b12070c38588f505991a3eb3d85c70f42209c78183e52a02183434785ab8b561bec62645ab87ca18340ac85411ef24e7c2c485ab2c863212347c2a714d231c461e81f50b12176c16b84a31ef118369f48c548b8f0f94401966d0b1236ec5be8b85128a2e3a291c3e52666309460c89c716de3024b3e8c0e8a23525c5e143e387d251f415f942d00c251f415f83e9058e54041f193b92d260faa24ac2e329590fae5bb86d710ae48fc1f595f30b1211e46dd95fe88f3117c22e89c887d72ddc36b885710061bdca0b83eb1b762e345c1894516f50fae2c4940287d30afca3e80612a2a257429e43e3857e0ede37b86f917810bbe0ee9242858f07742ca819b004608f4861834d067604343a442bf80c20a9627f830105ce0c3c5bc8f270aae160a14ec6f71789092e17382c682e7127416b40bba77202dea58933680c30184354829d05560ab405b82fb02e602ec152947d04960bbc1db83c307ca0f8c55f8acf153a2a944c58ac7057e2b621f2c3e516fa1af45cc43e58d7e1b0462343e3a6662f7c2c5883b0e16) (ReplayFast.packedGroup 6 0x248c52cc6f71639295e31e81730d5e3db44fe8a5b14ae135c9b74a5793fa05cc52d863d0d5e3db417f819b065a1aec4fd86d710ae1f9c94e924516661bec595417382e627f434b8a2c945f07d46f449b18c32380a460c1030d1b1a348a386d682e705cc34bc6430c322bd20b9caa713fa27ec37b817316da2be44d581030df22e3490581c90dae215c7cb87e7152507265b684d3118105ce55386f7039227f44fd86af0d9e1a5c5248b1d17b248fc4d882fd0c9656ac606951902e6495c6114173853e309c35d81f50b1a3f64603846102e64c84923417388c2212484b87a102e526c64e28c27157a4cbc03f81c70f321e0c12c82351755262627594348d2f27f437b869703920c9451786bb13f61abc4c482fd0c9656ac92b8b331696117c2c68a950dae296442b498993fa1bdc34b81c9064a28bc4c486bb13f62a5436b88570fce295c5a5858d1fb22c9c22e8e251b7626c252bcb97261a0cb452b4a9589a63f64593469783921bdc5178989298e040c3cd87ed1c4a1a5c4eacfd918911a5e0e486f7145e26244fd86970d76531c3ce88610dae040c3cd87ed1c4a27545488fd914a22b14a0b8c45038e2a3e2c6925293ab2e5c1968bdf261a2f8234bc6bb0d5e0bf432595ab298e1e7414f89d50652161c5f0869693ab1abc17e864b2b560cb41a68bdf04f2116c5a89416931327f44fd89ef133626044ea89891576134c7ec89ce93ab27f44cd89fb0d5e0bf432595ab13aa117c54789eb0b1a4c8442a8fd92c764a0a547c64b24ad28be37b81c9154e27f490f96330d9e531c08186f90f321e6c5338bef18e61e0c3f6968f145e2b5c03f81c72c8128be357864b29023d720e4c9fd039228b637b8a27952a4ad41718af892a70e441c681552c4655e20e4c19b065a18f455389fd0d5e072437b8af913562db408186f9171a254c17e95ab16b64c9c5c149538dee07240cd8aa713fa2be45b692c513561be45c6810314520e341c4832d1536071c70b84d312a62dea0e4c19b258a0ddc1c6832d154e27f44fd86cf0df21bdc0e4923f243e2cf45478bdf1e46117c95f8c5283931bdc35d819b258a0ddc1c6860f069a0cb431e8595154e27f44fd86af0392289c17e82792b5608cc11e90c3145a28bc5ef8a3f139e134ca5186d697bf040c9f094c6945f116c5179416945b0a7c35d8c23149227145d58c0d03ea28fc0ac8c07145a11843d587af10b21e8c40486d705ae12742854a2783921bdc962819b071a183c1c4832d1b5a2a9c4fd88cb17be289c4c089891576134c4a989ce944f040ca63879b0fda120c5138be19fb2505a5efcc2314922f6455e89c517ab07d40e3807f1bd1072637b86f903364b141bb838d0c1e0d341968dad0c7a165455389fd0d5e2d2c50b899b163a07d40e482fd04f256ac5818233047a2ccc8618159147e28b459387ab0fd253f20e4cb111336066c962837707220e244658a8b00fe37a47008dff1aea07242069570979333ac36490cb21ce48a25e2ca49298e26025c4c52928692a9e4fe8aa1226229548988aa119e62a9c1a48b9722622a844fe86f90dee2cf46378b9b17122b5a5cdc1f5053e1e560e387951f852e2619486a50b2e16645c44aa7a2622a9a5cbc60f27192e2627c91b696a31b2caf84b4f8df210be217937314212b2e7ab879895931be454b4abb8d7651ec9974ab995720b941708494957327f455582e315d92ace37c8a8495571be45084aa7a95a2a8657b88ff084658aa54cc2fd0a952a5695a8a169527471c15a913516d92a462679222951f33cc170928310ae487c7cb82e10d9e531c91f4a5796222ccc52b9381253929ae7cb85311ec203fca324a599b762c0a52bca8b2b964c1a52ac6f90dee33cc1708b3c947f11bc517c6cb172d28b64ab82f7054e2be2511c24704f127f6367805e93f717bc962854293f32f6c03f8abe93ef18ec309930493eb009c11f863293cb056490249e39c964064a6984cb0bd526ee2cd9161137527262cd93c49377166c4b786aa9373192472949738c2609c24b7d20927ee47924b5c447073924f6376951291eb43442c24895a3da130a437c983147a01fc504482f8dee2fba3e7cbf518b60ea463f4789a9621a1239ac5ef2132540a36cd4d10c6918a641791bc8a371b2437a855d0a364142306c6130d0d0c0e5e18bad09a22ed2155c6412489079e5cf85f91731017e02f83030c52045c39a82ad0556024c8a18f3103cd10ce5258c1f0bfe30aa212cf2724050f0e22080bc868f28b458d8a2e855b0c0c314811705ce1cd4156830f25de0c060258b9a857f482415f856085f7191c81242c7978a2ecc5d08bab0db22f2215ecab715662ae499d94b484e31b24904938b2bfa178a0adc6f915ad017e02f815b20460bec15e41e18c761a120ecc6bf03ea17d4437919e82b7017c0ad836d060213bc1739023017a11240399525073a588c1a39630834b19345bc914f011e3efc123415b80be0c0483b82fb1fb209d417384ef0f1243640ec95010c3e059c0ad81a503c22e7c4f98a7918c609c464241e183c226ac5c195c3078507860f089eb126e26020f0c7cf03c20b8c49b8f0709ae31ba0f0ca5d14ce056426b8e68834b2f445e48a35126e2d6a0adc61f02ce12640f086f7058e23d430f82a7084a275c4c189e113da27a422f81f50d7e16246dd902b1cba3b4cab387a1104e))) (q (ReplayFast.packedGroup 6 0xa9c6004771945e1b3c02f897d145e1dc2527c6f715151dc636780fd0c3e017c37b82030ee1286e14f82a1143528ce22893290e83155c3a04a2f88a2504c85b86eb0aae3dd434249af94f629f45448a8114fe269e15385891279265e37b8a07145229c44c3c1d1244925f637b8a168ee32a2c57c8b4b1c764c7a177c0fd2771027e07e82ef2b0e4ee407e86cf00be027c37c8ad10e262fa44ec8c4528aa1dc204fc0fd0d9e017c31d809f0df22b443898be913b201fc4e68b87037628bc63243098d6e049437c8c67170e31946278c35188a0a7c2c6940485df03f4177830d06121b3c02f9505053a1bdc56d8c7d17e6279c5c98e3b265e08d43b8c07f20910bbe3b88ceb1eea0bba3b8c0fd132e1dc451994f912fa290c7ec8ecf149d1dc6a7c87711fb2269c4c389af038e517c55d879917ae1e0c03f84512826096c37582890d0926be5618ecf156d1dc67ec8770932f1b3c07e830900be2a1c5868997064a2bcc57f8235054e26bc9078b23242e48dc59649af81fa1b3c184805f15fe2bcc15383251682163435b8b19127a3f64591493d89a6117493c430981fa0c24a8280fd06120c345508fd90dee2e4c56d962715750c36367805f0dee2d12184c63b1fb2027c18689af13320c2449e49af939a03f43b889af12fa293c7678a42939b18ec93549af81fa269c0dd89ae934f269c5b48ecf16e926be07e8987135e2aa45eb8aba930f261c4df89cd09a62aea4d7c9af1d9e2adc5ea8c1a935f2b0c5ea8c3e8ee326bc5d48bb109a62302186c6cf01fa18ec04f805f150e2c344cb807f0ee21ac44cc830d0a260a5a186c05f15e6284c0dd8b41127a07d41868dfc8ee31b3c02f8fd926d603f45918aff15e618ec58c84d308ba1b5c42b881b100636ec2c3863124d62c241d3932927061dc2634cca51a6a08746834c578d6219042ea4c49839e2a2a622c713166e4c745c34c238df20cbc38985b696b713d45ad4b7f865e16da24bc38b0286125a5adc11916862d6ca704b5f84061f625adcf0f028652125acd28724392c262949412960f3c3c0c44af58232519a511c04914452b9623184e7236d2a9e22e888495271bdc37c921f247e230459e4a5b8b920e442e24a31824e0552510c329071a546a4ffd5ed222a448c18d8ef8911b14e49ab46a7ab12060a24ac53505fe47f21dbd44926e909160a29648830714d436991d482e70bfc08c92ee82b70bfc92240fd81fa27f40ad817315da0b9424a417393fa056c07e82e105c62aaa0adc9fd01fa056c51640fd82e6060c17f936901fa3d94679418381fa0edc67981831d3a3ffc0c180fd0d5e05cc17f8643248a51cc74e83b713fa091437c8af117162d7c5108b7f152e46d45ac43b782e61abc29a925901fa05cc0c1815b13fa27ec37b81cd15f2482c5ad8a9b03923e6493f9283038e03fc1db8856830703f40c18a5b19e503f6549888d0d4e03f4a568e9d1ffd223635380fd02e6223417f93692959223635380fd295a223414f8aa70d4e2a4c07e86bb25d61be4a678a4114ca28e44ff8a3114c6117c9174acd950a153457e4aa781fa1a9c0b9852f20c652b2549c6a701fa296ca5646a78d4e056c0b980fd1fb23d9437b95c88d4f05cc35786a7060a192ca1846a78dee05cc0c189fb0d761b5c42b8f9702b603f44fe8a1714ea4d241dbc2ff0f5214d40c68157140e54d451a42f7854e0bda0c1c63d15ea05ca0adc17305fe2a4a07ec17326b21bdc5728aa7159a03f40ad864b02e6223414f86af0d9e3db4b1c8f2324ae48fc35d84d718e6314c63783a908be16349f7909681fb1bdc0b98ae502b6192c357888d159a27ec35d86d710aa1e7c7b688570fce2a9c14f8f5d160e0cb419486a50d4e16647f48183030e0edc99c80fc960f1b3c37c923f253a314a572c15b02e62a9c5f08ae50c9616540cd9341258a0e4437b84cf1e46430c099810b02992b964fd8acd154e056c3258595033618cc44686f70d761b5c42b87e70f5208cc196906717724a745d54acd82b605cc562c30528750ede325859911e202447f4415b8dee2b945628b07154e22344fd86cf02b60edc55d81c70df22d84b1c8f2318a62f0481183a9172e08d412192291d212b165728173160e2a9c44689fb0a6a2bd45628abb099e2c22562c53505fe27ec56686f7099e2af4269919b15892b3635d86d710ae1f9c40186f715992b965838aa7111a05cc4fd8ae518462aec26786f727fa3c8a611cae5154e2e6e37b815a95cb05cc2a98424959b2b945568abd161e2b32583c173154e29640cd832d0c7a22344fd8c23160e311437b86f924ae2e6c6374c45a59a135c37b8ad698470bfc31e9436960f1aec36b8abb10ae1f9c58386fb157a4a745664b07a8b22ad252cc63d15e9295e3448ac0911b27f4553888d25ca3d940b9488d93fa295c1928aa702e60bfc35d89fb160e192c5f0943b14b21b5c42b925726de1bec58e8b3316062d2c22f888c94b327f49b784d714b12f863258af4960f27f455392e5154e27f452b832502e61aec29a8af5160e133c5488b099b92466c7028453021605ac8ff4b0782e614d417f89fd13f61b5c42b87e71006109429f855317c22c1c58d8b0897c32dec52c8b0fa6fa2c3c7c54b7b8dee2cca5a8c6f716212bd63578f6c954f05cc17f86431c5618649c993169527190ca644a578c7a05cc4fe8a5714b6) (q (ReplayFast.packedGroup 6 0x1bd2177c2ff20d2022c375950f032348440c84261824a06fc07e829d013e1b3c13a82ef1eaa04d4229829304c211c6904855d01790986185824902da187c10193191cfe350c7528ec71e16391c5bc815b050e0654204826104d63b9470a80790076030c80b445381fa0a7404f852f024a0bfc22986c92412157405e906924e6022c37280fb0241114e07e829d013e1b3c0df91410c3e080c2298465295a37946d281491269114e13a81bf01fa0a748a0830885df14bc32090691eba1a6476842bf8d960c22092c1bf01fa0a7404f8125057e193c491829d0d9e017c97288f527710afe07e829d0aa2027a092c6cf01fa0a7404f81bf024a0bbc379855108a615849af962d08520afca5682ff061e187c1018da51e1e050c0a4888d25de40ec1cd44538d9e03f414e809f037e049417786f30aa2157c2388453295911c62cd84ab278a5484a5b445385fe187c101845306163694787813d028605240c8818916aa1bac900863485df03f414e809f0aa2482417744538406187c2298fa11bc90bbe10186cf037e03f430f94ad01fa0a7404f82ff037e4ee40b682ef039e3aac7528e710616369474f8f0f027a050c0a480cf1c7e4bbc75480e312d10bbe0df89e4824b06fc07e829d013e1b3c02f827505de193c0ad869921ce52b429781250f124b92229c61f16bd0bbe07e829d013e06fc17782751e860c2636786f724163c8c2d542ef8a5e0bfc2a990e72412058435086a30d32080c1e08471022a3f5a0dfc0b705de03f414e809f0d9e017c0df83090d1a1cd40e788750df2510422991eb17162efc55d88ad099e0cb457a48f58e6a21d60e786f92882114c9aa91eb0f322fb460a881f18451dc635d8aec861306fc07e82ef0ee2090c367805f11ea0c2490493a710e923d607e86cf00be0bbc0df87710486408c1e488758df21c4c5688be9189e319ca2a91b08ee303f414e809f05de06fc367805f0a5e09d409287710e6a1e260e786f92882114c8f58b8b177e2aec45684cf2b2a23d23b8c6cf00be1a361928aab0d9e017c55986f9237e2bf440c946f0cff08d48c9412585fe1ae4092867f02ae4c2c82680ff26121a3493f8ba88e6b286c7e086f92792299233fc6f90e261e9c5de41bf85de199c07e829d013e1b3c02f81cd1d3218ec14b82030f120a64185867f1eea2b040df86f50e6a1a648378fad030e545c7538e6f1bda38f47428ea11d46034403a80572c3106fe31d8875084e06fa39ac63b1d320bfc37a86990d3e2594a3f89f5003a45f497742ef81fa0a74a9f809e853b1b3c2f78543039a540439a86c90b36534c4b786330dca48820e6c54510e218ec14c8fd50d01027e53d81cd295a073453d809f05de0a740e786f70df233cc186d3872a522f04a208c730f263004320878b18de166c397429d94f627940e6ca7b013e03f40e69505053a1bdc5148a35130228ec1868c57241e48dc53a8a5114ba162c230815927ae4942186c98114922f14197879917be207c34885ae853b1b3c02f897c839b29ec14e830d0dee24dc3b88531039a215c94184cf27e5279e4f78bcd1fd6317a0e6c1cf10363e5c8de81cc8ee3073c367805f0ee2215c94181c92a52309c5fd8daf179924de04f8a7b053a0c3437b81cf0d9e017c62b877110ae4a0c3c2cc571fb2293c1508fed18021e4c3cd878b0fda419c919964c8ee3073c7cb87851fda4e1c57541cda70e0732289c6cf00be1dc2186c29d14f6027c367805f1fb24dac37b8b2715f22c444cd8b032a562c7462b9237064a4904599429d81fa29ec1868fd90dee0a744f38c4105423b3c60e86b1126e4824289853f2b8a4e8462c49378a622e4c367861f18f2080c7c289370f420c2c53584f529ae369253dc0b7013d298e22893368d1708d457e42c782b22c0a04fc09f058e1a2c4f294ad0d9e073c37b86f9243e33cc5f78bc115ae2aec45687a7099e0cb41978159247e448c62949e58d9e017c972468b858e027c53d868b14363f040e893c90df2300453289cd14c51a2e0e786f9288247ac60082b30f321e7440f878310c216c42db85870d161a4419686d7099e29f453f920913ca156c89189cd0e212796904853f052e31445df8b8b13ca277253fc99717d6276ca3f807f0466227a53ec453139a2b4a53dc6cf00be0b1c55582c70d9e017c04f8ab303961be457e8b0b132a2bc403f8a7b167227341928235279929ee8cf881913d71e7c7c249979716489463648f58e2254a45b24453952e54a456a42c7813e28bc163899708a627ac35885310a26059cb1b8cb903a2215c37b9283146a260451d8a5d099e01fc0ac88f51ba127aeb1b81d10dee292451a8daf1475114e550809f0dee073c67589eb1972215c94184cf261a114c79393f50dd602f40398a4f054222b49e4832d073a132c8658bfb065e5052527cbb309a62eaa229cceb0aaa02f4229858293d72ab45518daf1579265e51786cf00be25f41638a2f0d9e017c04f8a4f0396265c358851316f6059c37b8b031622266c03f81591ba2434447f49978d9e017c37b920b16221dc658e8a951b350b1e517809f0ee2265c3b886cf145e03f430f805f013e073c75286f71ce23f6453d8cb910ae4a0c26782c70a622bdc47f88f516924adc24b8df71c7e39546c894fb29810b1e26780fd0d9e56bc1638df705424b24600807f13d529ee54d8ae11546) (ReplayFast.packedGroup 6 0x15ac38947699f9a05ca21ed203207e10f405e4173834a169c04f844b258e1da4358853904da05ca3b4c6cf013e20840e1876925ca1bdc37c8513247e36bc5e04821834a169c225878589fe1e123ffc02b24251e1649392231b411dc667a8d4f194e479c66b46a7892a1a9c0b547698b4e02dc225c1e5013d06964fe8769039206945a782dd08951da651681a48e8318fc669444b88961d04463468b8ffe23fa2f9c2fd111112e607782ae834b27f40d285430bde07242f9868b1f9a501c2cd87d109711a2e14a88908be707240d285ef0b4e3f34a9b89348973166c13841a58d9e017c0e484b90d6214dc93781a50d1617cc471468b8be61dc40d285f30972162c0e48aed0d164b9437c8afd10422cac3c287ab121a11843b448218d161be429b84651042215c36b84cf224920863d48831159a1a3e7a688c48d171be43458a84897306942f9882109721a3c37c952914820a7c35d858b298e23043cc8793103e46b4385468faa5225ea25cc8210be60694aff868f0b161b3c08188c109722872471c8e3159254a47e048e3a7921be4a204821834a17cc2c581c915da1aec97286f9162e2bf4a37893d0ed32c8415ecf87158106960e482bd0c9a0694198c6b10a6e3d720d2c2bd10420cc417e81c90ed21be460a89dd177e3b3c61c8ac1204606923b4c6f714c6309c4f78bcd1d9e2752198c1c912ba09241e786cf0be61bdc37c8cf3243e48fc905894d1782230408188dd1e461e4c3cd8db91efa1e7c3ac8c5314ce117c7bb8159264e47cc01081970a1e43b419884150ed1222644488ad8d361f42410c821057921d6a97836d29a649da410c8210be64b9242ec4d3164d20be81195d6904325740e442bd857a17cc4108b6103922e6c31f81d10dee1be467988f5178217f498e89370f26166c397c78b0e5d20862f982bd25c91e362c38984857b072415e882f10ba1e34af0864510411e363c681c890bb072465782bc905f072415e83250f1b49c4350928e8f0b26545788afd1ef62caa15ec2bd0be61e140e486cf16c21bdc37c921f247e18fc46089371e4654bca6989c88f0b17cc15e92e48be73f340e442bd839219142f987850f1a0af4af0882183a21be49358996857b07242d388210d7620bc42e8f871582273455888c10dae2a7c15e885690bb0a7c35d86451972074437c885718021b5c7c38ac124d64f8c5d2482f9d6e0722410c1c91f0e2b045b288c10d1d1e362f981c9064a2bb435d8f871582273437c8b1715fa2c844d38b388f0b27d4aff829f03921be498a88e28be707241f4c8c70aae0c367c380bc85071ed482741c98b4e1b3c02f828303920c342f985130a8627341f4430d8506072418685138df220ba186c283061a072439a81c30a260a7c1708c0107d2273437c91eb17d9144e14181c92c5d0a0e141830d0392144c3c2873503861bdc4da86c921ce2f947f58ba08a270a0c18681c90a261e16170878c8a271cd40e1878d053e300437b8bf6861b072418686f916150c360e48b5105071cd453181e483930a740e48b4f0e6a07945318a2c83930a0c39a81c30a261be437b81c903ca22b4679830d2959072639a81c30dee07240f28c57131e48dc2fe91eb13cd17f6150962083931cd40e186f703ca298c90581c9053e4c748f587990f3a207c43085b70dae0cbc3c28c2683932db40e488c08a271cd428988ad25c9144e39a81e515421bdc531920b0a250a0e1418f25243e150c2f78f2510ea2912141c5fd05060b841728976850717f4141873503862084aff829f10ba47ac37c89dc90bb1cd40e185fd05062084aff829f18021ac442e48ad816e079242ec7350df2487c4ed863b24121b2480c81e508f2241a410c735038620844dd829f23d61bdca7c89ee9043070c4d289a9237a208c3ce8fed133d0a0e39a81c310ba0b844d095ff065e3f642db89a30506208242ec735038622b442e829f263a47ac3cc89c3103e2dfa456c735038622b439a81c32bfe0a7c60086f9243e27344ed48ad90ba0a7c600931d0dee1e6440f85b7065e27044fb89c490bb268419788ad133d17f642e85fd1e4a266a42ec98d12ea2172141c7ed050521764c686bb0e6a070c4c38325237a207c37c86f710ba26544cd86d711f2263e358853121c6079247cc98f152254ac4c988f91321261e4c686bb130e26ec4fac6f9132926ee39a89a598ae07924c3c98f0df254ac4ca8fd9132126161d382330c6d25f6511949089070cbc24149698396096239ac7351572027a4b2c07308aa038249bc6d50dee33cc56b898718dd24d637c85fd0a8617bcae08b3d15ae2e3484c81d10d760b8414f930f03de4bb43c948f58dee2f049058a551f31238e4d289db249e2612446d0c121ae0e7243ad22d21324c3447147b3a6961eca39ac6cf00be027c39a8a2c8fff13d4afb91230716423a3d9ca1305c62bca39ac09f0da30b74519468d8d9226ea0ecc58903b1115e2fa84568cfb2d8495d467b85be4e1a2d5c59b22c116863589364877f16841df44ab8b424222229c4670cf50bae175805e8613015433e42ef85fa1ffa15fc60f2471098606887b283e70e4496b41bf83a249820bbc10302ed064666581f2824b06440c7409f81fa0a7404f8125037e14e436884f921f906fe0df80fd053a027c092826105de02f42a882bf0abe0c2215fc0fd053a027c0df8551057e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe46bd49f585ca2bba4f7c2df05c62ca24f3ca5305c228324eac51d296d005621180bc800f106c2eb9607246200540038d6106b9272603c907a886f19ac21b49c5973e00fc5c949c3826e2c1a263c4c7151927060f28d09135f26bca8449bbaba2078a4dad41b135126be4d4950728362a324d4ca6f2a0e2b7247cc2ff11f1269e11a89a59f1a3fc24d1c5f9051607d47f9932e93430a2c4cf4899839e4dec3c08797103a4d543498898933f071c9a6499783be075c0164993937a509a4c8d17b0d052636064806e834703440d1498780b601ec2098fe091cf0f5c39587e30e4e1eec7ef83130cb636cc19a85cd0cce169c30f431d81d60c747ca41f383e6478a104c20911cd2616029804d292125d629c911527f611a4b38496792ea259c0f2861d00bd25ee89d92b90b6d25de62e8b8503ea297a4bac61912cf45ec43890ea867b075c3248537067a44649e945af8b163ca46e08805100e20743ea85af0cd64ed24b2c05f15f5253608181591b9642e4870493d83a2420225dcdcd2a62471a25ac5f50b12176a1fac4bb096a3d4a137c04b07ea3c341378f3e8dc30f5c7a2865a8d8f1b1c370493988160f4442d493780f2476a20cc73f0f7e128c20c8da7252124d601b80692a96032473b492791ca3d4a191c3232129243675e84191d891e4647a88e30f21062e3578305031523e6357818a8297420c0a540958c9600740ef8353012a066c7f448f58c9616640eb85c891c71a946a68f20868314c427a95bf1e420d0424747898dee1e22444c53502320d3ca3244c189c2130219fc6190d5e111c8bf8345272237ec19f90db0d4a1a7c4788b811d2d2086324859524d91da638687688f1329b41728b448ee31dc42cc95ce8ee30cfc88c928886df53fc8b0920923ca0dbca5c418b8a76062a3b4d52302a91cce4f8810318511c46612810313d917660ab8fee8a37040c52544c7957e040c4c5422799c62d4a110d34513fd038604780e08437086c6248a068437072c0e88a16841308241138d871b09082610d82090442365a255c7990f261e0c3c5825b2bba3fba24ac159166910fe0ac8fee82fb190421f8dcb038609ec139807d046605f44b39066887f1e4c3cd878b0eb2419c0be823300fa3ff2215c6ed061d100e59f8df9163d0fee8c8827883f314dc0fc8a0487ef2f745e943c19f9a1cd21dac3b52ab10ee605c84492c890ec60f28734867b14dc255833d0772098c202439f887e078214ec535206d024e0d2803f01260ab2122cc050e21024e2d381a5012600fa07dc5ed07021792049c2ff022e0b9ca268093228642b201fc03f0b4e0a747e6803f0c0217bca9b94ac807f00fc16e80fb24be28b207dc39f007e0b740d282ff01f614d40318b4309d609141e08299092a45240a590c502160ec21e0ca2d007d0ec629a855702d61bd435083c0873f3f3407d42078aba52620b9c63f0a760bfc825830f1ede05cc103810b2c8e0ed481741738c7e3dbc3a0905081f72d3c01fc1a5007e4f040b9403f834a05cc01f893901f50d1e29d864d1ede025c8a194f501da081e3e8816a81f714ec93780970d9e169c8a194f501da05ac07d8d4305de045430f40fb8616222201fc1a502e614ec17f840301f642cc01f8e23011a259201fc1a502e614ec17f80fb0de2100c18785a703ca1da41a3803f204602f404692a1021655140b5403f834a05cc3b485a703ca100c36782ff061e14ec07d86f1068e42cc7b7816d285a452494188571036081c950808d017a1d04b16803e840f0c3c0a38206807f169c01f814d1ad220841c89590807f169c0a4839f065a0e342db8cf519ae3324653803f29dd0e7e1fe877107623e7c904861e868f0bfc187853b02da063482889612786081c811942c840f0c3c0a185d9040d03ee0d282ff08060c3c3b481730a7618fc32280fb254253d409c810b0286051c0b584c7285a1e2408a90d91c2104562ae920881f705cc0d2808d017a408c0d28173011a02f41f886450c7e1da4a1680fb0aba1e2428d944281f71da40b98645285a069404682ff08060c3c29d863f07f60fdc05e88e3229205fc37283f101f605340ab84090486169c0f2816b004e07fc1a38e811dde39247548ef7022a4c64067819529b10d1ea1686cf0b4e187c1c292770856161c29f81a52506215c40d834681f7238c36785a703ca133c0a4928310ae03ec1cf836b040636945558cb90e6503ee267928310ae206c3678157034a169c30f83810d9210ac29f855d01f6549c2c383478b620d1c0e581cf15650d1e40187e7068e2dc4a6748e38d9e06942d3818d12c203fc0a1942d2506215c47187030c3e0dac1ce44038b4e07943b481a502e614ec17f830b11ea1bc479a90b31a8633a467e871311f202e40468f7101b6037c65b8d3f1f3a100c1c68c9b02da40bc07688792a9a05ac28e9635211d23e617f853b21661bc418580bd0dea58b42138d3f2b2615c41c68d4091eb06940b9853b05fe1b9485a8f71011a4a84076816b04ea069417f81730a761b9485a808d254203fc322876911e91e2694188570f1232e4972478996ee1b3c3998789135d23d6a16928310ae1bdc471cf972c6632e4a6d48c78ffe3e52444d1f52afa06c486a45d9861e051c634420799aa329468385d919e104566d281491d523b5c1038ef681270454049482183ca33c46838d671abe) (ReplayFast.packedGroup 6 0x44dc52b8c46889f0d544f68b9914e60b7ca6387930f1610fa1eec3dd1906017c5a6866706aa27b410683470c961abc17e88532bca56ac2ea8bf918ba30941d4815921c23e047f743dd80be2d34333820d068e192c35782fd06aa27b442995e52b56315c5fc8c5d184a1c440ac8fef0f561ebc3f487591012520c0bd83d521c10d56106834706aa32141cfc619294d0d5610683470c960bf435794312d0d0d1e2278b4d07ba0e7c10683550c8231ec5cc8923068e208c539879d0cf5113e1ee839f041a0d5432086b31eda214a1eec0b704190e7e4f6844f041a298c4f683dd00be2d34388839f18ba309410683550c822e6463d815914e6540416f81cf1e6625343c69064889f0f74612839f18ba0564638805f169a0f7e0bb8fee87bb08341aa8c57016e214a1cfc20d06aa190417e839f246a30921cfca4518f608341aa83dd0be62fe423b8b99054e3a641cf43dd88ee08341aa864105fa2e641ee852f216639cc17782dd07be471c3cc881f068f31ec106834714e654040e7897a87bf083407f959d01790f7623b8c7b190a0d545cc8853115e29cc95c82df25290e7e5118a3286ab31ec6418355184a0f7402f8b4d073e0e9c1ef844f07ca3f6442943df88be0f7c62e444f990a162c442881921f629ca1efc45b08ba311c36590bf28a6156c37385a50a4d0f765228c7b19060d541cf83a71446083414a858b17320a9c1ee832d257242ec44887110bde3cca1eec20d052a0bf496793da873f0d5463d8c83041a0bf41ef8c85052a191c1cf87d3106623141198277266e01f42238bf925720f721cfca450f2e0e7c5cc43df86aa309463d866710a6320c1ef8c5d0a52154c227845d1312311a2a9c5290f56017c2a98b4d0bb23fda1efcc8308be0f7c5fc844f100a143c28481590a7e10f44f6444f8b162e64153883b1fb20f921efc45f041a0bf419785af02ae05644f68535031e063403e80ff07ba4e04241435598f6320c2c58b99054e083417e83df190a017c5a695eb17f2113c62e83a910a6483c62383e523f21184334909706aa14fc19690ee889f0f7c91b885287bf31ec522820d114e3174323892313da05647f78b990f561e5c1cfc67b14e50ab635885d4841b0e7c53283df17f2083403e918c841b017c5a6839f07be2fe45e582ad15c62e643478c7b089e4e6462381c314e60b7c997820d0f32518c641468f80be2d341cf8a6507be2fe45e58645111e31c457182ad13da2e643478c5d02b2249464182bd24e2311c34f86331ff208cc4038783113d249611a854d124a227a347c5370d1e3adc64143df948a0f7c63d8a6506c60e7a1efc2b115c60ab44f6807f14ca50741ef842d14ce1e643c1930304b60a240f08c83046a2f2a1efc2b1283a2b8c15689ed00fe0f7c1968a670f321e0c3ea930307b60e9c1198a65073e421464183a92bf63172533ca6715c50f7e57182ad13da01fc53283df19a21f4c2f7881d039a45d2532c88f10a5293e145932f038e2b2a1cfc39f148b017c5a6439f984a0ab44f6888f15c62e6414f8a45188e378c1cf4a45948a31ec4478a5710a529161568b99053e0ac4447941d14662fe415e8852911f017c4478c7b283a2e645a6829f055a3f345fc8a33148a48dc62e4a45855a2b8c4f6805f169a2e6414f888f18f650747e68bf9146601fc5e5815911fe2bdc27a90d1256e07946e84a33879e309438892b905724bc43cd8a1d8b6a1fb4a99488f949e320c2ca8a452282317450e8c4708c20ab44f68b9900be2d345718bcb02b2223c5fc88cb00fe299457b853f0a1628cc4024a6598ba27b45e5815908c22d34612871121da002c3aa875110d24dd43f48f7d01d63e2c285849d1b9d223e1568a4f190628746238b9900be2d34447820c949f450462e8b9900be2d3415689ed15c62f2c0ac854d14661eaa522d14118ba28746238b9900be2d3414f8ae3055a27b431e864919062fe49428bca943b450462e882f17f22f2c57182ad13da01fc02f8b4d173205644508531184a43b45198754911f0b7c539439f943a458a156c88f169a0e7ca0782ac911f0e7ca078ae3148a293c63d8ae317f20e7c5cc87d314d6311c5328c25257211744478dc9168610b416e83df276601f43cd94850fda03fc241488f949e29ac6238a65184a31ec5fc8b9915c6133c96f87ef0f3a223a535d411073d299e4478b9894cb2d6c1cf4a4f95c629141cf8a5919062b8c3d58a0d179529165cc8a338f2e223e9978a72873f0e7c63d888f10a50e7e5718a3319062f2c11a805f169a0e7c5fc81bf20cd223e5cc8ae31466320c5e5823500be2d341cf8bf905fe1abc321924518ba090c44783a90c3229cc1018eed05be267c1098eae946728cc571805f169a0e7c5cc8853039a17bc50e8a73265e1e6440f897b0c3231ea519c2ff0d6214e4519912110a528ce571839f17f2017c5a6853919062f2c5cc829f046a0bc442981bf20c631ea1cfca3310a605cc185839e946714ec17f8ae319062f2c11a805f11f231eca0e8a330486079467c4a33a0e2214a347cae3046a2d3414f84650b1650749a187ab10661a3c2a644ab8542071c9aa828b0955288e0e78a72841b0d144f6819b041a070c62e8fed02b211843c990651efa0436119810d0a1d28760e38a729427186432184470d0128361509478940f1c6c83f4a05935a040c5b749ff8062)) (q (ReplayFast.packedGroup 6 0x214c75d806b1d860a0c6cc862d1bfa39d40408ec10ae2035c75a83771d8e201c885485380d63b0c1418d990c5a37f473a80811d8215c406b8eb5126a201e39087e30fa518be2058ebe8c5b39d41418d99006201ac761800301023b042b885590e321c7439087250ec61f8c7dd8e590c5e3aec31683cf07a6201a316c0811d8202fc2f38083086a38cc205862c8c5f0a0c6cc806b1d8600c42ac87210fc61c6439280811d8215c400183d7114a24e42f3862e8be71764719428380d63b0c00180811d8202fc06a8dfd1cea15c42f98ebb07ae214c0b6817502e238cc72c85d910d23afc282840b05061b72429c0d51bfa020476085f31d760f5c0358ec31cea15c405f88a50e521cac3b187e3086a02c43b645f38be60de475e45f381aa37f473a806b1d86000c0408ec1017e17cc75d8853079e0f4c75f831b29e227542828e5902e2064c433908702be38cc419c0e91065219e2b8874b1f89214e0408ec1081a39d406a8dfd00d63b0c00190750fbe1f747ef872d0e4a179c719878d00120d6c425c49f106704dc720478d81aa37f473a85e71c6602fc041878d02da1a3e0b8850510d239622f9ce7501aa37f40408ec107ae41d43ef8fdf0f76529499f8e41026e38ca035c68f1bfa01ac4198ebb01023b041eb8e7501b63ad476485f3120520ce1c7806a8be71f7439285f280d7000c0358ebd0d1e39d43e5cdfd1b320204760840d017e281c3b087df0e0e3aec3e584351f760f3c1e9880f9cb2201ea798ebe8f9702042ba8ec08f1b02fc2f38083220a18ba383c40d07ae496a347c06b0006035406b8d991d6a182475d870722161a3a383c0811d82000c03586091d76035c75a87170f960e347638ec90ba2198a370c499095e368c720468f871a3b1a304c0d71d6a03546cc80811d823af405f803700d21c5c390871b0fc61824314c6731d9118260408ec10f7e429c24c8e7501ae3ad4206805b017e531421c8ebf0ac63ef472c8077032603de07b8ec880d7000c0408ec106ea12b475d83811d8e01ac6fe80d501ae3664a288eb5219a19dc38f8707105a3afca6885cd0c1242642a1406b87023b1c1ba8ebb01023b0405f83d700d63ad406d8d990d1e3b2421bc411086d01ae1ba8ebb01023b041eb83810706366403580af88223b22001c0811d823b14001856b1ce901ae0408ec1017e3b1c403867722cd000e76280af1d7a000c0358dfc84c30e44763406b81023b0420780bf1d92098475a80db1b3201ac75f83d30d1e10d2035cec904c23ad406d8d991cea016c0408ec100d618a4096868f940e1f7a314c2611d6a39d40cb80db1b320204760840f017e02e432b86e11d76281c3ef880f086a15241e78505245101ae6cc8e7500ea0204760806b0e2e41fa130c07500b6020476082810ce6098473a400380063b12283cd9904125734742400381ae3ad40408ec10fa639d406a8d9901023b0405f8507000502be34780af1bfa141e06b8506815f3b1434780af1b32036c283ceb5050b0a0476440af850a3afc05780811d82103c05f907f0e2e1c8440687e3086a0f3c26585050a910a160408ec1081e1e343ef87dd0e361eec39687250a0e3ad406b80db050a37f2283c0811d820a0413e86291bfa141c75d8377100e205e1bc8d988a0f1b7445285050a0e05b40b38e58900f35fc716462981aa3664314910b1d8d18a60408ec10bde0ddc75d803707a20c7c18a90dd066a0874314478d81023b0405f843507a60f446fe8ebb01ae1e3475a468f9d8a1a3c6fe80d501ae3ad44038d991cea020476080bf000701543ef87db0e3601ac0018068900f020476087d3a32e3b22347c68f1ce91e36433871186ee3b1a347c07501023b04762840f0e221a3c035471181023b0405f87170fb610d41eb8ebb06f241f46cc468f80aa01cc6cc462f9c6618b62ec8ebe827f04fc72045f38bce0514719408181023b222ecc16d02e21076a968e5881bb4a6472c408181ba366406c8dfd006202fc03480811d7a106c20e8ec501be3ad414080dd1b32015406c8dfd00ea39d405f87170d1e205c0c98e58810302041bd8ec2883b39d40cb80d91bfa03746cc841d01be3ad40408ec30bb23aec02a894b0e3643341c98ec6850b41fc6cc408181be3ad414080dd1b32015406c8dfd006201d473a80bf0ab21c5c0408ec5083a065c40b4081817e037c06e80d91bfa39d42ec8ebb1b3200c42ac85f30e321c9438d80551d6a1a3c72c81710326423414280811226252c75f8ead049238cc20d90eb009e3af4317862d242a4aca347c7190e4a1c5c2ec8ebb01be3ad414080dd1b32015406c8dfd006201d473a80bf0d1e205c0ca8e4101e61c441ea95ad1d7d1c46041816d02c51a3e20d84171d7a3afc224921a8be71c7c3c78eb5050217ca334c2510519176606f8eb5050203746cc805501b237f401880751cea02fc68883731d7a106c1c385590e2e1c7c3df88170f1e065c0c981951d8a396472085d90be73a1412882090519176606e815501e6176424c84bf096e0d6c1888f948bb3037496045d599921bc22d2d0471fd9154e8e48fec807f00fc3d9444f8542074442543dd8516072c2ff891e86ab22b49374091812209ea1a3ce6d16a508365e583dd190a0d1c1068363184908365cc83dd190a0d54106834714e6017c5a682df0c961abc17e89ed0206113c62e95ab18e2) (q (ReplayFast.packedGroup 6 0x1c1c6fe85071cb205fc0c08fbd1f4e410443245079b461284252805500ee03a47e587010552164442487a105a5136e7ad90a6897f03442b584190eba3622245c003079e0f5c1fac8651bf90d863a2949e841304dc6cc41bd89f23b0c0de8ec104120fd475d912309123af41ce884b06c112261c28d992a961c843f1833312723afc26583cf1d92104442d436189f20fd475d82091d8606f4760847709123af41c28d992a960d8438e448987ea3aec27c8ec3037a3b0423b90a706c21f121fac20909f23b0c0de8ec108ee000c1a1848906720e441bb8d991d7a0fd46fe894110c90fd683f871d0e421d8c3f183f509363b1473a85711f7641d472c83d313aa3afa1fac95906c31ff426c83338ae239d2104c4f91d8606f4760847700063b1c08c820920ee1b1c4328dfd06660d9488c83f50ffa1c7483f8d9906f2448c7668e750dd615c4adb836087eb126468884d909b6159439a83f51d890cce7608003023241dc4328dfd018e1b1c2318ec71d8611dc75e839b074610341a481371cea390439885712a02539c33387fb0665082608c8ec709f23b0c0de8ec108ee000c1048ebd07360e8c20683430692435c09b8dfd1cea39040638571093e539c61a8a4d0ff617fc199c7df0871082627c8f4b02323b1c0de800304121dc445e834906c6409c43284cb0a86383c88e420982323b1c27c8ec3037a3b041048ebb074a448c73a857106660d8429b8371087742647b1437187fe41043864361a182132c7078bf103922fa2199d4d12a023afc81e83d1147256ec5f8420989f20de484741bd84123aec1418ebf062a06f423b800309f23b0c08c88651bfa00f41ea83330f6e1ef43df872120fe36641bf81371d7a4bcc720431d86fe3662104c2090507107c126c003017908261c481bd00060dcc75e848b1d8611dc75f8209049a3b14211854508b1093618b890b1ce908261b9838909163b1c7a585eb0ba2150c10641bd89f206f475e83430842114c29b8deb0d4a118c1b8837d284106f627c8ec308ee39d41a18ebb1bd6448c189846312163b1421d8560836755b483f40f99d7a17441b040f5818e3fd4041408187ae36c2007c3d30869000e3168dfd01aa366406b8eb5001e3b1473a819701023b042b580bf01ea3ab400182630412408207ac1970ad6103cafc910e8007000c0de823e81df3fec85440b18ec6416a01dc80d0a91003e001800f1cea0a0c01d8ebb0162366401b892f00763aec04080b11b3224d439087e3001e3b040d98dfd01ae3ad407793630ac61f4a077c1b31bfa39d407c8e5902de38cc024800301de00ec75d80b10c1202046cc89350e2e1ed407a8ec10a0a1b7475f832121e257ecabf40f980763aec04080b11b3224d438b87b501ea000c76080f902ca4a6412641b380763aec04080b11b3224d438b87b501ea39d40018ec102e206cc72c8ebf01f20594160c5050db902c607a8e75000603546fe80b1058103d601d8ebb01023b040b680f5063912be1c18ebc863b05b401d8ebb0006003c73a828323b23662160c03b1d76020476080f581b6035475a8dfd07ae229439587e312063b2201dc0f51b3200ec1c78ec2807703d46cc80d51bfa000c73a803b02da02c60b890b11cb100ee07a8d9901aa37f4001800f1cea0a0c0408ec10eda1d943f180b100760c6418d8ebd1d7e0f4c83a40b181023b0473a8003001e0a0c2b880f51b3203546fe80db1d6a02c46bb428587a60c6c75f4283832a44bc720403b81aa37f400186a30d52344401d80391d0a38cc0778b8081eb019414180f502a506ce0ba85f281eb39d41418e41032a019402a800301023b0405f83751d7a10343e580d7009a3ad407a871b25d23ab40de81b300f601dc75f8e5901f200320d9c0651cea0dd475e87cb01ae3ad402a82831c8206540408ec1081a013407a871b01ed03d6032800301023b0405f80690a0e03d401981b30b7e0b02141c00f225e000a126c505050502c600186a30d523444124824d0509003e0408ec10932003c75d80b11b32552c38b87bf0e7e429c75e84bd063a3902141c6dd1d7d02c60078ebb01023b0406d80d501623ad46fe8e751d7a01d41eb84bd1c82015c0ca8f171d9102c60078ebb01aa37f401e80811d820f5c24c90a70f821cb4392878c801f12640408ec1001e02c4206840b1d7a3afc1bb8375097a3b0c7208379050639d2142d4eb1d590a0e6cc80811d8215c407a87170e3a1cfc3b188451f6e246407193bb1cb103d66cc907f131a37f406b9450801f12640408ec101ea3b0c25684af1c82003c6cc82831ce9003e75e80bf01b63ad473a8195050a003a07ac0730932000c0408ec11b3239d42b884bf1c8203d425e90af1d7a01444ac87630ffa137426c86cf08ee18a40c98e59244e4552314c76d02da017c09344bf81023b0473a8571017e0654814831d8932000c7db915b1cb10b060f482c11c650a0e25686e11d7901ae2b894e28007020476080af0c5a37f40358ec30506366473a80811d8215c406b8eb5000618a4ab840038cca12644298ebb1cea0a0c6cc800301023b046888005006600d47198e85100e3af46d18e41097e12dc18e48078cca12644298ebb0c5a37f473a80d70506366400180bf097a0ddc7209451032a3a6a332c06b1d860a0c3168dfd1cea020476080d71d6a201c75e8ec9050219949608e40900f) (ReplayFast.packedGroup 6 0x1c5c3908ebf0e961f8ca7b8505245210240c0cec90cd610e2041c083000205146e4408380220e2c75d4011830200040418ec3002239040a2816d0ac6366473a8d89140e1d82008c0830021082672c80010ac641fc38e8763037b3eec73a4083810639040b68003037a0f5c1ea8ec11faa3afa0dec03d02460822041c4cf037a127c75e8001007a05b42b1828f01060aa4394428f82520f5c0978ec0837b00f40b682c10f8a1ca40de88a501063af476083cf07aa3afc2658505063a39640cc828e863b05b490d8ec51cea445c18e42c182da00042b182a98ec6362473a41bd86260d6c20d8ec88303030c73a4123a0fe03048454009962a100a000c0010506048c004801182763b0a004c0091d76048c09b8d99006e060438c87b9002237f41548ec7000606f409181370012133c1d08ebb1b3200dc75f83150666219416083cf254e3a12199c2a90002048c09b8009099e0e8421080111bfa012445580a91a224182160c0eb1f4e55fc4318365026900461548ec7024604dc0048d991d763afc18a907f01820f5438b884124c61ed412485a70b5a3a1402792b31d5a004476442a9824604dc6cc80091d763afc18a800106fa3af420982a91bfa41fc1ea81b30e2e126424d87b51d8a0eac211929a855300040048ebb0006048c09b8d99055205b473a9117001d0aa60248ebf00020df475e8413099e002475d8003037a048c09b8d9901d6049c7d388651cea48f44b580c9218e17347a3861e82473afc0048ebb00023904091839306fa0e5c7618ebd1b32127c01b949f0f921c840c0c5591ce9048e75f818102463b0a0c0c00106f63af420981451b323b1c0048ebb1cea3af40afc0c90ba2431a091ce410002133c091849f1d7a04be1bf81528247390475f80091d760004091837f1d7a527c3e087c50e4a3d647db8e59025e05b40bf8e751bfa00f4061928a825f00041bf8ebd293e1f147ac8fb71cb2002475d812f079e0f548608dfc825f1f3428288688247133c0a941179b3201b483f94510fb23f8c6fe400980020e1c1c581530002000c004841f2121002675f800106e63af41c58d99070e00248078dfd01d306cc24c908e8013000c0008e7506e63af475f838b1b320e1c761816d0012003e00a8ec48013126c1b0943e80033b040748ec306660002002c3d31bf900060c08ebb01d23b0c7608e7501a200041bc81371d7a390424f840d032a00143ae927a800b1efc39f835b002604ba000cec11cea03440008ec503023aec6cc8005001237f483f806b0e421f8c2ec8ebf0816003a004c0d100063e9c43283cf07da3afc20584350fbe1f7438d872d0ab241e40048e85075a098c8f740059b323b0473a80d100023b140c08ebb01d23b0c0b6806b1bfa05fc72c81930eda1d8c38e90791d0a00140a9406b81a200c483f87190e3a1c943b1808322d63eec1e7880e800b03ac0b68d9900023b140c08ebb01d23b0c76081bd000634440bf81851fba39640c9876d0ec21d7c3b287630e361d343f18559000a057c282883f1ebe3af41d1895920ea16fc24c83cf1f26048c49381170602515a000c1811d7603a47618ec10aca103c035816d0002390409b8d99019a39d40cb943f12c60a443b0876509361c6c3f18ebd20fe41e421a83771bfa3a141e7830128a10a462b28197287e258c3b087650ec61fec3f1895909ba04b475e86030e210006035816d1d8203a476181811d76067424e82911b32000439f812f1cea0014498429180d605b476081811d760de475e84bf1ce901ae0358e748003127400082910e223af2148c0cd081e159438b87db0fee01bc21c860309b90006066819d00021064808406b9d8203a40c08ebb00d63b0c720849d0aca14fc0a9837907223af42628ec7083229343fb84dd0fb6180c096406b832e3b04068840f01d23b0c2b281811d76000c09b8d99016210d41e790d71bfa00c403540b1832e02c43f0418181d23b0c76081811d8a15942078e750522390409b8d992a96445c390816d0fc6122c42d4291881e159424e914501a2204440a87e10eca10d41488d88830339d419680e90302390409b839d097a41ba0c0c1811d8203a4761857101a249ea0c0cec10302122c0748ec30ae203443b287e3015e10d20c0c1951d8203a4761816d0eda1d843af8fdf0e861d3439294a5114a3af46fe842902fe39647db94f709324a6a074cec1028a04ec73a8d991c8203a475e837503023aea148c16d0915068e2148fbd1d7e0b042b041819d7a552c38e8763032a000c0d1856b1d8a03de21480bc81d339d409d8e41032a05146cc80551d820344277840d1b46128c762818100a20e3421b8e5900ee141c3b080f71d6a03a46fe85751f7503a60a28d991cea04ec72081951d8203442778da309463b140c08051071a10dc72c807701d23b1c19684a1094a0d6428184cf037a000c6888545131a1c5c3df873f1f9640d4742803505523afc1f6831b2a8653c428c829124310aa618b94e50db6173c154884d07c6292a2a2c7d91fba0642283cec706b236647ef871b00d200242e88842886f3b1c6cc80551f7a3afc21b871b20fe01bc6fe94510fb205fc7f14437881a1f7c4c38ec9086e272414083cf07a63ab475a917d1bf9060609d8e411cea3b040a28d991b46128c762840d01a213bc0018ebb006e552c18990c70e2e1c64390873f0fc6)))) (q (q (ReplayFast.packedGroup 6 0x21e46cc80011c6600e40888ec3002611ec0408105095e229439387bb1fbe1c8c1eb807500b603dc18990a70cb60cd437e86bd038a17c41518fe48103000471980e5027d004e45287270e72031c01c80810026041a088c8a50e4e1ce4063847d20ba004c04040f9881a0004719803901ea0f4c75f83cf018e15c471787e10ec606847dd81971cb2275476240f7881a0f5c07a40f181ee0dd407840f787da000c86b8001251a344400180f71d823b0c1f690d702da0c6c8ca8111009a12641ab864b01f214bcaa18e7502563b141488595249636648018a5a81f3000c02683ed06360d5c86b919501f2045c09584cb098a4d1c099800c822f192c0008161132e23c452d815481f30fb418d89d5225653c207bc3ed232a0bf486b8f3d05564d6a078cebd09320004719838f070e0e346cc8ec11d8e00cc066840d00d21c5c3df80f881d703ac1ca8d9881d73af407587170f7e0e1c75d83931d8e563c76440eb819200048a88e3281d3424c9d1905c815f126c251813f1d8500160028379000a3b046cc80cd000238cc019856306ee01a476387210fc602bc0c0400589fe0012041d54b201a24e2024d4d11f560e0484c4005800238cc75d8ec100063b0c0028e4101ca39d40ca891702ea05bc6fe8e591126161201ec66b1d91003e0008154800b37242c18e751d763b0c0008e3308fa055400283851d8e3d2c4bc89c70c02150c81389be800b0004719800302ea05bc6fe8e59008a026c449943d06e1000604180051d7600f475e80e91c82000476081371b3201242078ec5097a423a000c03d1d7a001475d800f00020dfc1be8d99006e045a000c003001e000422288651bfa1c743b180e91c82158c73a8fbb217a3962074c0e9010604a401e8ebd000204bc2c140e9807a3af406ec00301ed030e01b8558807b00140418ec3001e00042b1803d08ee14c424780f10186390424f94e70fee1efc39f8419293e3edc76280dd1d7d030e000803d000a020c89184771d76003c2b1800322ae39d472c81371b3200dc06480690e321c743dc87630ade3eec1e783f4807b003c0008003007a030c6fe8fa701d239040758edf2afd03a601e8003001e030c6fe8fa70c9a000429980831d86001475d849f088a3b041fe84db1cb203b494c90b6818700f400080c3088a3b0201ec0051d76003c00188651bfa03a475f83d5007a390409b8d99211a41fc38b87b5220a1a3c73a403d81d23afc2098003001e21946fe80051d760f5401e831301063b0c0008563093e41cc3e087c50f721ff419a81a509b903a6001800f10ca37f41ac80831d8600042b181851c82127c074890d1cea10748e08fba830b020c76180051d76003c09b8d9920fe1c5c3df90931d8a50f410440e9801e020c76180051d7600042b1849f20e61f147ac88111f6e396407692991d8a0674a7685468187020c76180051d76003c0008563081a122c0638049086a36643ef81371fbe5294720400581060004074852901863af40028ebf1e7a550c2c140c3800203a4299848d0dde1bac028800f063206141ab957906ee0994a2d4005801e000c074936d1bfa00040418ec30ac6104c18b80051b3204dc720849f1cea0d6c06195e6800b104c007800301d24db46fe80831d86000483f81b30e42126c3f18ec5000a15e476040e98106003c1338ebd03a63b048078dfd037a3afc13680e91b3109b60e9838b1d8106f604181d31d820e2c6cc831b07c24d6c007900f1bfa099c75e80511d8641fc38b871d0e7e1d8c3fe81bd08ee0d5c1c492c504ca03ac0768e411cb2127c7db42659e72049a0dec0831d86003c000856329ce1364720849b01d63b1494c81bd1cb1074e041842d04c900160008563019a074c002843484cf205c13383731d81099e1338dfd006200042b180af2ae23b24335871084cf003c807808304cb16140004185801e00042b18003030a37f4432900f03323b020e9c00f201e3b0400188650002158c06680108333000c1bc83771b323b1c06680110fbe1c6c0378545286506160758e4101da3964000856306f20ddc1b98d991d8e3b040cc81711ce90516688826c810713fc0004049801e00042b1848b2a96403442d400f8002158c0b6800f1bfa05fc73a8e590326020c75d80491d8203440d087610e36552c6cc8185028a3b0a0c2c0012b5201260418ebb001e37f473a817f1cb2064c000816d0ac601246cc8037019f032480f81a080930dfc0008ebd088a020c75d8313028a3b0c02d800f1bfa39d40bf8e59032601dc0c2804902da00040018d11013a033c132826922fa3cfc7428ead1d8a010c0d590930f8220cc38040cf8492158c6888eb5019e06843b08fdf0ece424c762826f1e7e3a141338043072e3ab47638de50356074a041c00f1bfa39d40bf8e59032605b4000808306e60aa4160c38b1b310aa62b180c903421d843b1871b055241e474242a9a0160fcc688959f04c609bc75a8ead121a443a041c0010a6a020c6cc81450b09020e0078dfd1cea05fc72c81930002158c0b68ec101a206843b0871b030a000c68890791d0a3f74a184011879e0fb43178434801f00040b6856300223aec0418d991cea003c760806b818241fc035871d1d8a1d8ca9e400f9cea020c6cc80111d76003c147c3871d85003e0b6800320fe1c743b1943f001d06660cc80310182048c83f83cf07a6) (q (ReplayFast.packedGroup 6 0x65c0028ebf000238cc01d8ebb008200f4009839506f6366475e80c900d21c6c4c340139d86001475f807b00763aec0068415032e00f40098d99000238cc23e831506fe242c75e403d801a00f402280491b310136057800c80930dfc1ca8ebd09363b0a022c03d014a00ec75d80051d7e003420a80451d7a431c24d8ec3072601aa022c003084202f201ec0a5007a36640008e3300763aec02080051d7e003420a80690e2e1c743df87fd20e63af41bd8ec30ace457201ec0051d7e00ec75d8315001a0004719837f072a3af49e38ec280770a3c01d800d032e00047198567058200ce01980ce80770004719816d02ea403c6fe400d800a3afc00684171d9100460b6801121ad004e02a80c91f52030a006cec5001a000c00a400d801a3b0c0028ebf000238cc0018ec1001e03442b88dfd1d92004c6cc803301061564ab88ebb0e2e1c84339804d0ef21f8c75a8011013a45f418082491d5a3a14014c1ab28d1004e0068ec31d823b140028ebf000238cc06e8ebd00263aec1e880a70051004e0068ec31d823b1476480dd1d7a001475f831700260982014c3d1267d004e335914d1fbe1f7c717400d801a3b12007c0011c6605d4009400d801e001475f800d1d7a0c5c20980011c660e1c1c7838d1d82366476380d1006601a438b87bf0101003e0028ebf001a3af42098ebb001e0e541c98d9902be3b1a007cebb000a3afc0068ebd062e104c76080d107a2003c1cc8d992a96431c38b87210f6a1f8c1d68db30ca23b22007cebb000a3afc76083d101a23af4763803d1b661f7c7ef85d10cb500360028ebf00f600047198375095a3aec020831506f63b04068840b07a20e0c1c08d991d8e020caa592630ac61c5c39085ad0e961ed43f18e85075a068ca6281fd0c4239642ff8eb51b26039c0c9815d29561b6c11b8eac800b000471980051cea00346fe817500260dec0068dfd1cea00047198175002603ac002400d801a0f9c7608e7500523b142b5840f001e3af406883cf000a10d41c180b11b3100a60078ebd1cea00140008e33095a00a41c1838129a239646cc874f0a0a10ea014c4ad0091003e126800d07ce3b042068e7501a20f3c0008e33084e0ecc762800f032e15ac0d0843502da05bc3ed8e590832455c720400d9cea003475d80011c66000c1418ec101a2093420484271d8a003c0cb856b034205b40b790c1013639646cc801b2a96059438b85050075003e0068ebb000a1d8438d954b1b3212bc0068ebb0ec21c6caa58d991fbe3b1405790a6801b0004719800d1bfa003c02d8012801f0e1c002400d863600141f6804d001a13e41ab400d800a0e34026800307da026c8ca9275001a003c915852f0051003e002838d070e3b0400783751d7a36640668507107a1034763804d00060fb404d842702c23b242e893510cd6188432e402980060fb48ca804d01360c6c07c83c6801f0e3c002c00f01d200141bc8eba800b041407480f51bfa003c02280f71d8a00a472c8ec3000238cc001809b07ce0fb466c8ec11d76159423e810709b2137c24c86cf000a03c44c94107800238cc07387f91f6a4174078c16f1ce903a607a8dfd001e011407b8ec51d86000471980031d7a126c074809b079e0f9c1f68ec11d76429caae933e81d303dc7628ec31d7a126c00780011c6600a472c80e701ea37f40b680e91d7603c41c58ec10aca0e4476385d10bd6160c61b40f7800238cc07a8dfd1d86344407b83cf07ce0fb41f783f11d823aec08381091b32552c38c87b9267e3af40a884bd074a177424485df08f1042607b80f51bfa0fb475d83e71d820f3c76180011c66042475e933f0f761f7c83a8e74821303dc07a8dfd000238cc76183ed1d7611f402083e707e20f3c0148e5901ce0424742811120ba1cf41c287bd1d8e16b419b4111870a00047198e851d863aec23e8cd91d8e172c7a585ad183e2ea42a181591ed2302a084c0f701ea37f408383ef0289041e0008e3301ea37f407b83ed1d760f9c7608cd9079e00a472c80e70006041c0828098820f00047198ec308fa0104022804b1b323a14aa587190f723ed419b810903a2503207bc0011c66109c0148e5901ea37f407b801f008a0f146cc85050e9e39d207bc0f71d7603d46fe8003013604160b68e75000238cc76180291cb2039c0c9891705063b0207cc3051a22511a07bc0f51bfa000c68891952a86532c86b80c7860a511a014c00300523b1421380bc814f1eec3ef9074805300a47608ec30aca029c73a819701a206843b287e3018e04b2053c0f51bfa00a4760800f1d86159420780011c6605b486083cf07da3aec020847d014e10d43ef87bb0ff60cdc0d284de814f00a476080d11ce900a607a8dfd07ce00a40b690c1001d00a600180f51bfa0f9c014809b0036058a014c0f701ea37f40148ec507ce107c76181611cea029c1e3800f008a3c3c9a3802c814f159c0008e3306220c6c1908ebb1d7a11f424d80a681ef03d46fe80291d8a0f9c20f8ec3000238cc91584cb078a3aec75e8311278e39d2014c3e70a3a2754014816a81eb39d40008e3302ea0a0c00940c78cde3b2202dc1751ce9004e02d80131d820e44763803d1d82004c0008e3306f23af4206838f1d8639d401c80f9050a03d2040c5d106b901ae2e88ec680b7366473a8ec1002615d403540139d823aec45287270e72) (ReplayFast.packedGroup 6 0x4e740e4861b166d0726049924d167d06f60e481bd23ae2cfa0e4c1bd05da2cfa0e2c83b0f5651e20dec1c5037a07242ca92e5249637ec0e9d17901f907260e481c50dee4fe459e41c9950a072459c81c5132a150c58580fd0dee2cf4989807f15e2463c50881f51361071637b8b3d03a607149258967010507260e481d381262cda0e2ca8502c6024c59b8af1064a071459c81c98c164dba0e2c6af0d761bdc2c68b3d0c8623e48ac815b161600eca458b2a837b069459b41b383a208d482f41999b1a1bec5c7813f05be268c10681992411068e33d932f19022a6457441a1a50e3baa0ccc511027e068463b81991b1a017c0d182ff061e0a249af800514d2267c255867d0dd614bc2cd88750ac1068e3648511027e0a840d08b8f033214fc02f89e1034606cc13a8c5502b248347c182f3247e116c3d786b129d6202483b850d223a0e9c1d491e50cf906ce05c89e1171e31dc6c68511027e15840d98289000a29a44cf8a4f0cfa01fc2cd87d117e106ce4f08b8f18ee3634288813f000a29a414581c7149e39f40b887a6834714fc70980bd187a1574a6a8c54834306646c6813f0a220a8437d8b9f0342068c3d58797265e29e20d1d47905e2321c119842b2a5d068637d805f051240cc53c81c705be0674643804d03ca39bc2ba8ea0833b0b7c4cf419983321bec5cf8d8d027e29e4997879b0fda1e4c3c5851105421b24a3c9067190e08cc2cd804d2a5e16ac4b78c810dca1bac88e86ab2442549c954836f07020ddc626848f0fe248fa0ccc2dd1b1a144409f8c77171e29a414581c7265e267c3cc867d103e1e0c026937b18d608cc2ff91df2a5e16ac4b7832d0dd62324b39418585be2e7a0b1c163178206145de86f7113a2f0a0c2c093249a2f0a0c0c2cd02c74c440b14169a49a017a0b2c53727a5058e0b28163178105965e180930d2e2ef20b1c6f7178505865f189d0818303048b28e9282bf52c43064117966a045c594415dab322d4a08bc1171625054630992090d9225cc2b086a5244250620a2c2fd288d04fe02f8226825f43e407e412d88521bd2095d62d08b1046e17f8974822f39341924111a9a63e9413940f794ee03dc192410993f201fcaa94107858a393a082c53109c215fa07cc9f113a226744eb89b723f226b207bc2df173903d65028afa81e3165c2e440eb8c76264492540e9933a27c44f489ad2a52260a073c9af19f903764d78ea481a3330400b8d06819f322c649956f194902c629890fe815f08d4153858d0ca2189a04ec5392a75026e40287ab0235020e47c80fc80b7026c02d80b1009a020c57c404d8d920132041ca170162016c04d8b4b26ce36b40fa80a7015e2c0c04e8b3313360564513809b00b6165431e8083163a18c486d8de1074e05a48708e211cba20142df88591cb611f494140b18136016c31e8b03013a2ccc35782fd0a964b947b6801313362be478f8159144e2c0c1538083163a0274599845f240a0bcc29f87ab24121e8c7c28b4a80b7289c1928b03013a2ccc04d8083163a4b9457c80b11336056402d87ab100a15349be8a8b1622030e17e95e480b72c0c57c82a724164b942a1832501062c7404e8b3308be026c42c883b25061634267805b169502c69728543064a2c0c04e809b0d5e3db447c864b01fa572c54590eb0b7a08d477693a7274a480a057ca5925c9029e92180fc813b4504972408381064b9204cc6b10d961684a2482ae8107026c04c84cf0a62020c58880fd0b0a2bdc9ac8349117a1e44b0e911b0846266c5458fa320020f148358b03064a572c7034099813248dc5994099810602744cd920f164e118429886b103922d1404c880510b202945139282814b0d24b2a40999622026419282c71e51026631e80990de102767b2809a8107020c04dc0931689020eb19888909820d3c041819b067a160204cc8bf16060e9c5d74083ac660204b19834f09ea448a040c1f7069e192429b84f5023a114c1a8806ba55a026496881f880b745fc3078ceb261a4824035855510ba016a035c63d1792409a02dc5430792572c788404d8b2618f4925892b22f245c2024cfcd2611011612296528083080c746403ba49a306401d8ab5012630441cf923e80772d9c01d8041247e17bc01d8c1723d20b741748a41162e268c2ff8c1308023042020cb67007a00ec60b8041162e01143618a4105160b7c99789a30f32304c3ba859b28c207bc30a4045807648fa020c03b2bb248fa01ec03b247e2d9caec8b17182a00ec60b8a4105be26845d3403b974e2d9c1538a410076182c30b94711832017c1718795162d00ee608809326223062019c4b729bd004e29987348023080c3649220801f29dc53c8a3d2c5219444a38624801b0a6c2154005967e29a416f8b8e800701cc56040019cea00340098ec10ad603440028ebf082a000471980111d7a000c75d8041062a0f4404184351b321f7c1c187bb25623b0a001c0111d7a004c0078dfd001a3b042b58197000238cc00183791b3200cc0cc803a8023004c0078dfd001a3b042b580d1032e001475f8003062e011475d803d1d86126cad287c51fbe1d8c3ef80110ed901160028ebf062e00340098ec10ad6034420a83d1010610d46cc87df009a3f7cad2403d8026003c6fe800d1d8215ac068819700060e3c1c685070ec21f7c00881a0807705b486b4013801a))) (q (ReplayFast.packedGroup 6 0x450449f423d82d2234c11e895f21d20d5441c423d82622f840bc4131916204c44b68897049601d403c81c7047a1dfc12c423d80ee1e2ca9a88fa8263225c458817914b2257c29a807500f2072c11e806305ba0be44b8828b0bfe226412a88d30f0251f4098881d12422dfc48442f980ee01e470688d320ca23ea11ec17914b2257c45881cb00ea01e414482550f0220748cf886b13ee01e403a88b103960a2412a877f0f161e0440e807712e217fc2d8869305f223ea0bcd24d11f601ec03b823d249a24fc0bc892121c2202c3d88933049705a44694179a49a01dc03a947d11a6028c4918877049605e43a8878b069d092e125823d249a24fca3e80a312461ac403b807b00f20d942878f1d0a1a116c496856709ce1b2c007816729d6398a1b2d24d28fa234c40583558f620d3e49988fa847b01dc03a81690496493446988fb12661eb43d787830faa1d6411e887721da05ec051892101fe444417d86b10a563d7445842fb865a01ec03a8079113e257c983834f121108f60b488d311f624cc3d688350faa1e0c03a80790a5e08f44af889f21d222c44b683551d3224248728970847b0bfc0b486af0479092e9268954847b028c92241b583ca38c20d0d615017904de14a86471c4504868a086a6821f0bec0e440a982d2068204cc4951609022e802827a8023024c9dc400f89c641dc23186b11f1e003c8d08ecd2c3e57eca5f810f002202641b8808b15ca23d437580a90d96231a054c2fd0d960e1a045c6eb05fa0d9419587ff04f602a4045888c81334e9426593a7073a04dc9654011a68e003cb0f8463297e45b404c400f824251f400783390692118c7898f8f09c641dc295848d0c820bf40088279047a059c0168133029a52341b74121801e19043588f5c802319040f481b52681003e1a484631e261ac40b486cb1dfa41dc27188a90d960d24196846305fa1ac439a839106d20db41bb837924fa083405e82932be24114090801100fa3694007824b14ed0e46365846309c6130c2af84c91e263e3c83b82fd0d6257c413c86eb1de22de4215438792fa00741fd438385660a121bac2b303910dc61498ac086df0de41c794ae8657165c19540d58df20722045c08b01aa14f4271839c86c30a64a5881e086b7239c854433d835e499a191c6ad0d860c8a19bc24502c508c62fa8230856f073c19782b70f321e6c40f8a1c8123192c236846f132e02440164333853e1afc3cf882526420b5c2ed845b025236d2190c7ff2b02415218ec1f505be0002161c28b0585089e16e853128fa23fc133831d03ca089a18ed4e101fe0b1c0e193d128fa00f42a186cf06334a0c42b8f9705760c5637b8284844f3f3404f403d80922a8401e4151889a23fa024c9fd007a054404980490f66027c37b81e514c6589a0a8c151007a4f4436786f70daa3f3439a81c302d245041428227180e273c618810323122eca113c6cf02d20a148a08fcd09a62f646068c271e4e42dc29f8e4d16da4a5c4024151807a133c28f403d8d9e27f40a8800901264c243578315007a0bfc47c80fd03861be437b803b269e134c321926b186e4914113431585c22d9201ec151285a05444fe86cf0012024c98489bd0c324fe4a5383f70e6a4c4c558807f1bc21be400581030079069630c942c82a3133c0a8811902350546049831909aa0c5463381a513fa072435884cf27720884627815108c231942c69253016e238218ad359099e0c74035831506c6487a035c53708a607dc1a78649023a448c035431d863213540d284cf058e070c4fe81c90dee0e7c32581d718e652546b68c6f18a61634b0143158632135437b831506c62b5a18ac9fd063213540e481a50dee0a7c04986cf06c622f418a8c7318a64a140b1431981261be461d836318690c56151836317d10c462348467132e0b1a180c16903c90bee7f8816285e7534c84c41a585f61a844a086c3171e069417942fb89f2447c5c7809305e733cc1b18b8685d71bec0e442e993ea2df2173c29f1f9d0b362c4867b039e17d48e542c7a52603f2162c2fd1e290b0692a82bf857e29e211bc237249a52b453c42bf846e52b2091c21d0ef900c60188122855f0b7c4d141f383e6495a155c059126d0aa61a487908547144c88e42078a5a081a148c5ab12dd0a3e5bb83e4850b016c5a9428380ea3a1a137c641268109b634f964e84cf052424b4265860a0bea130c2110ed5093615f8b96848b040c8c44237848a29e41268261142e289c11b84f514910986122805e849b09345a182e7049a2d0c16e8a17046e2c945244245848a0936a048a7905d6285c513823714922bdc29f853113023f3439a81c3146a3fb43c9914111423df452e88df14a108de11b8a79049a02ac528424d846e29e422e824d130228a414f94c705da140427e879d0dc629c469d861b14d9093611b8a79048b0bb42808b42846f09145288237130258fc3f7879d298e28a211bc4772b92482c29a82370a861b5c42b87e7100629d429a82ff2282297458d8b0f0a7e10f451d424589d62e2452e824528222602122c103231228d211bc23714f2024c5368a59130228d476788a114a108de05582ed0a021b8c2c28397211d089e5b98c39185a1afc14f931d0b1a4162075c0eb25890826a1c8b8e83fb50ac05e41c9a49a2cfc0de81c9167a024c1cf8b368393072437b8b3e8393) (q (ReplayFast.packedGroup 6 0x187459a8c6118b6297ca948b8487370184052869707da4c44323864502d22cd46308c5b159e07441cd94f917ce303c992953f13ad0e6e0b48b350c8e2b3c0e8864517ce318437686eb18aa0e6c607832f1bce4c941f892f113ae30cc07f8ac1031a3ebc277936087371bac6308647159e05a427c83f70c8a2cd40e8858b17ce0fd4b0a844305121bd4214839b065a339403f830b1b7a275a1fbc169166a1a842478491170a0cb407f829f25e90fd67ba949b0d0d0fc69ee87f087db4e4c1e0cf750d050e5634f88fc814b029434b839486eb1be442b8f9706e90e561ca86f90126313a1cad53f07823f6404981c327a205a45db8b2d13a630bc15083951816134c8b14395a7a205a44c740a5872a05a459983e71f9a02921f3c2e11705029605283958df2314a052c09318b203f43878bb902d22ccc0e18fed0f3a21843cd87ed072a1c240529655291e30321cac49902d200f4269863d0b2a303415688ff0c623e8c79d426f8bde54da0f7d31d16ad067605382f901fa1a7c2cb8f511f21018637b8061249a2eec92683e7033a1e14016c2a11542303c0b482f513ae237408187990f3620a43f68fd91542303c0b4802d18c20bd4b2f832d1f9a297c5c28be7056e373462d894f0419067692684cc805b13345dd802d18b605a417a8fcd18ae303c5f3832f252a297a016c64105fa05a4357859505ea07bc0cd933d22e22884196833b069a09bc607802d033a28fc4eb933517be2e120f7cbbb054205a417a85950c82070c7f6872f0f25067632086af28621332030c3e7249a018437b8a5f159e0a2c3338b85072a08340268c61033a2eea030c1690dee2b3c52f82f518b60a2c44c85ff046632e43b9946103de2e144bb952918c20184a7f43e7a49a05a437b8b3487cb080c18e43c596b20f121f1c195032e064c7218ed9105639720edc641052602f401186350d3e076a1eac03f14550f46364820285ef0c940e78c7e835b3734413881b035a19442c685f903ea1b0c36586b50d420a7c87d902b26664af4af587cf21420bda1e3c6c30d92492c30f43a387460ece30f85bf07390eb64dc861e875726b44c1898b055e27ca1d2cb7d14a62b1c1578c4c872b318c5c28a5f055e2b3a1c8ca531306292c1c3c103226e44e45ae92e30fdd0dd60e4944106e90e0e15f865114ed0de62ae8f7486df146c50c43698bfa0e0a1b2c6f728050d561068b9514562bec5ae81cf0aa601e21a7cc6514c207d45c34307a0620aea0dec6f903790bee5be8b29063a294a17cc9b901f90bde34f8a990c9617241a489b90a790bd617a8a5e81d7186407542f5970a0b7c59a42c785420b7c8b18b6e84ab1bec051424b96ba2c1416f8a36847b2c4c51e82df16c5028e051828483cf079c11e82e305be04fa11ec2bf0dee05e20f3ccf31ca200120c2c185047a079c2fd8a14847b0afc51585f71449061609882bf02f20b849b341798df60012098c2e305be5112097c12f13de279a097c2e9143d028e0c282be80f7450463540798bea4b9a03bcb13133a01fc54640758146024c03a823d00f601dc03c816911864194477407b80ea028c049823d038601ec37c894307d2027a058d31513c501ee09880a302f201d603d80a30496027c9c8812f00f6028c12589fb013e27f409880751276233447c928310e6133c05882c71239092e03d813100ee01e40e1824b02d2233483288f68497070c03d80a300ee01e49e881690df20724832816280f7028c4fe807a847b028c46d82e3111501d603a80a3228204c437c895080f7028c03d82e305c221f203dc23d10fd01d605180751426024c125407580ea450403d80a28497028c37c9141128501ee37c888680eb028c12586bb05c6024c04f807b1e4a01d203dc0a3013e05a409781e5114e3c948a089150dae135c4a1407580ee01ec03a86af0d121864321815b25ee386c70a8ddf0a2e0c1a125c0a322821be446c423d81460b94459412f825e215c0b487a90146024c44188c282f3024c4ad412f90ae1ea47cb807700f205a4097817912660bdc459417982d2226c45a88d5265e2202097c16910621ea403d8079047a04bc2c385950c5605e211ec64b02d2200c3d4807700f6248c562823d126623a487088ea847b01dc03d823c825f1ea403b8079025e22cc17b88b4825f1ea44998f970ea6028c03b807511aa21b498790ed038604bc474423d9172438445d4179864a24cc47941318dee028a082c1c7209102c603b807b00ea2002051c179281205e4098887705ea25b417c895f27a225c408288b101462484125807700ea01e487687570f0620d445b8256814704c443b810511620bd44b6817905f2257c051807700f601d403c80b111a623eca9a87ad0f061f5441a82fb04b256f4315410585f2257c35780a302f201dc03d82fd2b5624fc12a8809047a143c286892108c214fc082892c85f3028c17a896d02f243a441b82f911620bf411e82ad12410be687488390f0e0be444b40a382d2028a17cc07500f225a217ac24b026221dc17a88b100ee01d403c88fb12661eb43d787830faa1d6444f90ed12be248417d95b303350bd60bc82fd18ae1904490823d04ab1ebc47d807700f20bd211ec13110ee05e403b807b00ea1d6440490ed21c2234c49f86b32b5504c60bc807700f604c40b488d3047a25b462b892111f624cc3d7880921c2) (ReplayFast.packedGroup 6 0x1d603a938e826301d4184411780ea1bf205ac075016904360e4905f02c503e60b186f90a2103ce2ab80bc81ab0cbc0e78041056e1a4c34a85b5230e120a058c78b1efa056408689568157071ca3b4047820646a415c4041805a011c10180d500820b8c16e80ab22821b7c09f40ab8156011c0ff81b90406167c013801d0d9200b40b48f05298613e455081168157011c0ff81b9040602ac773920900660b7447284ef158201cc0a940ab82d200b402394d3040607fc0dc80a5064a167c01586c901aa010417182dd0dca1ab437486af0dce16cc142824b227e2d1c1ee8a8d022202c407c8b7900c2408c096962d0e2a045c2f19209047a0e3465640a5aa5e1b943464047805a05a402384fb00820a1455082ea808f0354016804105c6011c055813f1fb2011e06a802d02d2011c17182dd01e6493427f812f163e423c5a1845d072e40dc85b85290a7e0292079c02d02d20724020924d26e102fe47a819b048d0196926861e808f0b740208131077a011c0b490da808f019410b820f01aa0b3c05f8e4505ba010409883bd22ee011c0fa82e3026a13b40ec820c817f0104032821701aa04c416781f5042a0b8c9af829b094e02fc06b80df1afa35e4079813b20de49549ec820c81e7019410a82171b0600b46bd89ff02ea03cc6c081931f7103ce0328217042a36ac6c180d5059e35f40f8805905ba452407990af02aa280c3bd84b3032e36a4141413185fa0b7418782dd23d20a4c06a806503ea0b8c0d0820c80cb04c411682dd00ca514473c954900820354171802d02d247a41f1824b22f63acc0ae945d249607920aed17b1d6605a41428e7900aa09a45bc81db1c0610241928239045104c60b481311b3e4934039815d008200b414280d505c62a34145829b1d71057617e80d5005a49341718173041a233c02082850262367c038807305ba02f42048edb02ba195c0f7934703d2379473c81db07c6429470182298df60a0a0f7c07300820b74962924b1c320c3a0ecc4ef270a0db48b9859c82e704c40ec8d9e8263010406a81730fea05a409881d980e606820b9c2dd00820354171802d0fea05a41428131227e164c9c2917f211e08f427f81c90862382c6ce404182d20b7492f93110d2e010406a802d05c626bc54686130d2e0354171802d168e092c15380410bde08340fa86bf233e07647f288190f3e1e2c16d947909420c944f783611581010634b82dd0082529c0f281731bca0a640d0d419017905ce020950b00823f4402082dd03fe167c375941307a20b2c4b9404181aa00b434b82e305ba47a45a3820d294e17d40fa81e5135e010206ac169005a03549268afa81ab00b43678315005a00fc9e880d4805b0b94a50802c81630bf416e94cd08e100b616f80b1153a0ac416e8173014600b4106817901f30bf41878ceb16f100b616f81a1056205cc0518b5d01622a740f782e902f22e742c68651056213fc7e6851f22822d8c07c92a5005907be1588fd902f1068616f80b1153a19040d081ef04430bcca9741ef856205cc05182df01622a7417e820d03de2e540e784f110461e745ae8dcb02f20b7427f851f1fce03d20f7c1a105be02c454e82fd05ba4b14187917b03b50686158817301460b7c0588a9d05fa0b740d08b950df6152c00285350a620c3c0ed8953052638640cd41a18562028c16f80b1153a0bf416e85a70c3e533415886fb000a33ac05e417385be02c454e82dd24bd02c616f81c703de2e7c5ae82a101622e7411a94790f561eb440e878304a60964144822900fa46fcaef8b950c320682058c2df05622d74150817303de2e7ca5882f5038e02c41b09511041a2b042f7861905d20a3c5ca84611fc902c630980b082e70884158800502e60b7c0f78b9f05ba0bfc18782990a5e418c5ca8e9908e22d745ce820d0bea113a0b9c2df02e62dbc0f78b9f038e0ac44d6825505d21344163824a84ab092427782dd158245a43b495de84430b7c0f786d1173d07be12482df0562199c0cc91411fb20bd41748f270aa22d7485b89ad05423bea0c4c1c7058505ce16f82dd0d1614aca3e800509f23d0c37d8b9f296243f411081e106f2454a08bc061249a04bc5a780050a82062423082dd12ca045c004941f0149045e9268b4f027e49345a782dd022e0d8c0b986450c8e36f40f289af0ed201dc6fa4173825e259403080050a82118449180a4822f1a5c9268b4f163e25945a38117088e19140b980f724d61914030812f000a1504230820d040617d40fa91d11daa0cb42b080a5084e564a0b9d24d169e2594030812f000a150423082dd02e6029208bcb1f00c204bc0028541047a272c96f87eb0fca207c7be8473022e0a5c1064189969e49340978061000a062416f825509a22dbc926812f0a8207ba12ac18905be0184926812f000a150412a81efa9be2d744a082a103dd09568a4906f16ba09544d680f502b238a212ad14905ba0bfc0c6908f233214ec4e1829504a90626030924d025e00142a091490252118416e89650d82029483794df05fe06240c68941211e466429d80091386097c25481db0fe6200c08b40a580c20b8c16f899d014a092a0f7d4d51359029604c920480c3018405281ef249a318a0f7c061014a0e6c34b924d18b605a49268b3514be073c17a863b24d6083405b8acf1ae207ba1cdc061014a1a5c0b4839b0bde))))) (q (q (q (ReplayFast.packedGroup 6 0x521c16e8207250500e670e8e81289e042c7d78e391c9200e40ca819e81130c2c847404b82d22d3c0254083807a064a025c01100320e7c34f804b0046085a025c01100320e7c34f86c9008e08cc0e1816900960b7402dc6f90219012e008801923322a62023c6cf01fa0eb4a8d4019808e436400c404780220064025882f0092011c47c816900b61abc04181851ed60d147a7806107fe1c340cd82dd017a13bc0448196833705a436786f9243e48fc19b92e483271b3c5494083a046012e0088049003223e4023804b2732150c041819d0451020e0b4833e8097011c008801911f2016c357804b03ee066c243806a809705a47d181c3008e150c00880190c92016c3578049124e078c1a9804b255a14cc0d280830b72582a023c24f0021006602d80110d5e03f400c863d0b2a18c44688f532d1500660c9804709ea064c0238531241e016c00882270b0a571c5a486ed211e053c1cb8018808f00440c993d101fa070c02d86af009205a47ec8927008e0bfc29a89ba83a7376c84a404782d2482c0234197ac4628c20c9c0110d2e01240cb801101fa45e40b4924b0a86070c0d2806103a6064c22f86f90075074e7d28652832f004407e917902d2492c0e1805b0d5e0d8c0e98a55032d074e0b490db099e00f42318f53033607ac249408382d2436c041419381fa070c36792e50cfa33cc54783648107249c0c9944a80b70964008825501fa070c04193d10d961ad4350804902d2016c00e801f03a64af4925804680b7004412a80fd0d3e05a402d863d200218ca02dc25902d2004412a80fd0386020c9e886cb0d6a1a8402480470a6223fc27a912d1692089c1c58152808f00f437b805b0bfa097c12983e705c2011c5b6425f80b600f42a186cf06323e648c042598022095407e808300920bfc29a95d1024a446c379920283a700440e982559f9a020a11cc6cf0471094e02d82e11355020e0088083049f093c05341818bde51aa041c6c90d961ad4008804902d2150c01e8253072a1be40e4818104b23e6412a81c3010509660b4842e84ab00ec01e85430dae230442a82c913b6566c4ee425382d2295410bc16900921b2c364803d0a861ad436b820790aa07a636786f90dee4b9433e8cf306ca30ec9e58c5283c305a45ac83ca811b0bfc7b8808d254203b4500413795821d043eb40bbac5a3f1c0fe407185fe0492008c16901760ec405d81370c7e00441da830c802301c400840bb80e2024c05d4071826e01240b48fcd09fe1cd41808c570c824d1c12a87ff03d20784ac08071141e432c7ec8065064107860b48451266e0fa4225413783c200440f0813702d2024c35b82170e6a111c1298207266e545a129c217057a1cd210bc1e1026e05a404986b7038607941038ac108aa4cda103c543007a094a0f0c16903c211447e6803f266e112a0f0c0931f9a3f640f04137812604dc008929f1f9a07862a181e0826f4c5409b41e182d200f43c48735038606e60b486cf2506215c37b8f97047104de0b4803f24121b240248735120e112c7e382fd0c8e0a5499b95e9026d06160b48b59079901260c28207042e0de42ad8049099e00f489181cd07120782024c185040e085c1bc82590ab6012404986b9114e45040b486f90e2606e212cc5ef10e2150a129c6f9037306e40e44217a282085c103855b009205a404986f903922e1c0b1803b13b230d41708ece842f081c2ad8253007a150c12c804901261ae436b88571f2e14bc2ae914102d202f412f959d01fe085a12fc44b1f0e4ee212cc04904a9094e74c8184840f024c024820704a6450474c93b884a7024c0248253040d09560b4803e84a745040b486f9277207245c38eb70c760b8439a86f503861a7c494810c840f024c024914102d2150c10386f9277207245c38c6702c6229c90482e1007631942c6825313b2531c76788c10f2630d426786cb069e0cca129c64705fa14bc8598e73026e3dfc132420782d2012410383b083732e1c0dc8162840f061437a8f870d42081c05e4185812601248a093b880931a5c12980fd0386450402484cf02d208b412980fd0092133c2f796550b820612129c8bd2282094c35781690a5a49bc47c8345067e5954410822884a713bc024c275009108e61b4805a845300f40b496932506215c114921e834b05a401e822c80934504357823902b6012430c9693243e012430c8169228222f40d285ef2506215c114c7e70d9e30ec91f963f25c901268a088bd0d9e08a402481cd27a908a61148239030b150c0e689fb0386595419686af02b622f48a0816904424d9c4bf86cf030a2cbc91f4229a28208a465580fc845308a4783960b2d2508a60e1816905ba582c1144239a28205a432486430c7a03f42a1803d038608e416e8228832f150c0b4920b032d08e631e8543007a192407e85bd0c864504b498f06845b29540b4822986ea4a0a10bc6f9021d08562779168841f1af455341ff95f607d450c417390ae3e5c7f6817283e30a7c6f741ef80823e220ecc20d041207d40ded68116f906e61708f98834306841e040b58ec602d200cd489223216642e180190b890686b1686808337013c0b49352832f06f47cc817283273e8c86d847482e71be40b1415d9fb248fc560836102d22c7c6148bad02ba1eac3cb8b6f265e292a0aec169141a2c7a0aac9b31342260a09dc6af076d) (q (ReplayFast.packedGroup 6 0x406c78d8c068007000c79386f3216d000e0018022808b32044f9940b22c5008e01181690d86011458f8075050a012c041839f168d020e0b486c314321b2410686cb165216242fa8b3112ba2c4a025c6cb0d8605a4594845d14321b24106804b16261a5c8098b46809705a43618a8d0d92083450c869f009620748cf8dfb168d012e0b486c3151a2bec0e486c9041a1ad435087ab100a012c192858d160a0a9c829854d0e160e9c0ab881920da467c04c8b4711f22672025c6450d961b0c0b48b290d3e012a03ac169008a0baa025c7d10c62527459a40458046011402580750106058c36186cb187a05a400286c9041a29a45c782af15b20a7c33382090d6a1a7c0478485275a3d9c8d5967b0b1a1f943f787e901fe2b1463a879f0f3a31549a382d70566026c09481c302ae52349ca408f95b22e3c14f8a69000a0cb419481c300720aca041c6fb009501d602586670d8648fa025c0450d86012c34b8c2a80970114011804b0d862e7c364820d046e07d40b480a30d96313463b86b50d3e1a645e8838713e601d431e88f902b6318c2a0808303863fb43c98f7d1e3a0e9c31840839b5a18f434f85c50b920e3419d826d1da901d614f8c870b1a083c9d68793065a068c7f686eb2295016e32c918480971a5c022c6c30046011460f86c30d9208345ca8a6f03ea01043658c4308ba31ac35a8169178e44dc08086fb190202dc4d781e5263a1e4c3cd88850fda0f442c8858f08fe39ac18e8e8b026205246c240458d861b2410680230d961ad40b48589008a012c14f805b05ba0104051812f24be292c4d7845d109a0cbc7f2826f0479016e14f86c30d9208342c480230d961ad434c805b14d2294c525845d072228dc107884d0f260cbc1598a3d1e6e506a02dc6c30d920b34106404b8d861b240b48a2b00820d52022c6c30d9205a4025804506a9012e0b486c302f1011636186c9041a07c43618d9480471b2436586c302d20024011934f000608343d280450e7659fc02081f0808b1b0c36581690012000c364820d004601143d2934f2cfe0e941578ad909a22afa022c6c30d9605a400480030f4a0a7c36486b50d3e192c17e804b13720ca4b3f834d00820764022805b04f1011636580030d921b0c325804b2cfe0764020869f06520ceca8d816900121e9414f86b50d32056c022805b84660c0c169919d20cd011636586c305fa0f44b3f80030f4a1b241068023269e05a4004869f0d460f1c0e081ad0089012e36586c30d92000c106967f0082070c3d2816900121ad41818fed00731e4c3cf81ee80471b2c011803d012603ac98440238d861b2c0b480090d92083401181bd2cfe0b3434b873a80471b0c011869718d5008e01d86c30d9630f422e8b8f0d9208340b480090afa29a200cc28517a23fac4f9401383ca0372008c023007200f42a1801100322a64001801303860bf41cf864b0d5e1b3c0b4804b0aae3cfc2bb805b05ba4a0c5bc88571f2e1bcc05e823900e61c0c30781d30765016e001804b0aae0bbc00c40399fb2000a011c0390046012e0018049a1a6011e1e190b6804700442ca80191532000c00982fd0c961abc2ab8f3f16f238441318022807300440018047216e1bcc01c4047872e0e2c81340398022000c00c85950186192c3578049009604340564003802200641cf816900b629540088019038603f404a83cf0106192c17e8003008e00e435785a703e60be465583450d4a23c41cc8385122257c40718eb120860c2c0008f011dfe0164189804300e9016e0088019073e05a402d89fb011e4b9202dc0470072004400c864b0092016c04796550a8616ec0c0804b00e602f2047c003002200641cf816914aa05cc941405b802200641cf89e4800700e40088019073e1b3c267805b0b2a020c0eb800327aa1abc0b4831106921aac25c84928107029c008405b807a000e00180478072004400c839f00b60a4c02381d703be38640ed8083099e00f41498b791c2604b444a40838022006455c839f00b60a4c0238e1903b6070c0484047802200641cf8169145a004400c805b007203f447c804716f258b4096839f073a133c16289fb0215011e023801080b7004400c8a9905fa192c02d80fd208609ec1fc80be80b7006400880391532012402d80830b2a023c29e813708920382047c011010616540b4801903ae00e435788e3001e1aac943912f223213e40a6408380b6006417e801103ae192c01c8a990092091c13b8083017a023c29e800f0fad020e00c82fd0022192c0eb824704ee016c18782dd03be00e454c839f017204b4adc936d058a0fbc041855f065622544cb81411721020e2a18169010502462a181b880b71b3c008801905fa0c3c16e81d70c96044401c8a99073e012402d8247017609dca158187017a04b48dd809102820e8a048c14d012207542a184cf250605a410340918a86133c941885502d202440f4405b8022006447c816905fa0c3c16e81c30c9600e40248595009602f4a15823300b504360b483c480970efcb288326808f0d1407e4039802200641cf869f0d961b24023804b0526386401c80230079042e0b481928073004400c839f0d921a7c01c9655008e070c0b4822c8073004400c839f0d3e1b24023804b0c9606441498e1903ae1b2c54c8249009205a42df83450692430c925853d0a8600f401c838f0216) (ReplayFast.packedGroup 6 0x4a8a02ac3890f7e029c02a8d231a4a0c4c1ae841b1a55029e6808cff0626039a02ac7bf00aa00c40d580a71a5e34b418992c3022e126424f80e3026a333a053c21d019609f40f64085806234dc68483a11aae0874065803500ce1c5c3df8fc929ca558c6ae8d1d26b60214053406580a2033c003803106fa0dcc69b8d090086087406580670e2e1c647e487252ac634740428d29024618840328d6f0c463572042c0310dd21b940db80bd01b209ec11f406580620df469b96052ad60f3c0428cbc80a3001c02883730086033c1be8d09006234dc10e80cb00ce1c64392806501b202f2032cd09006234dc35786e90d5a1b94359827b197a26bc1d883cf01090146067800700621b9c37486e500ca34dc68483a11aae0874065803501ba126400b88510baa357402880ba81bb01941d080071a12173400484452072080406e40658b9a0192067cca70d5e1a6c34c86ad1be2001c64980310d5e1ba435686e50d66033c22280ed29a609cc22589ae81db0b7404440cf8d5a1abc653861f000e324c652869d0012033c8e28139011103ae0188d2f2ac63452073c35d0836342a072c03122be33ea036c0350b9a00c403687170f7e0d7420d8d3881bf17340188d69194a34d46aa8389006a08740658d4b00ce0c4c38b87bf06ba106c6b540b3835202ca053cd290c42048a032c6ad0d5e187a021c065193a010c6494007814e001a06ed5732b09001e00380310d5e1ba437286b301b706bc0f294d328ad024e018821904263262003c0070bde1a6c34c85e501171abc3569500800f024c01886e70d5e1ba4372800706fa555c6538d37006e022c2ea950d1a3a583438f878f006234dc357950d1a3a09fc10880cb0d661c14146408b800e0df41bd8d69002e126435786b301161ffc82a408b80620df41bd8d69002e1264aab80ff194e34dc06585cd01161cdc0a6914901b633d2045c0e501ba335a003c08b01be001a070d45703c9001e6ab932d000e463c68e4007806234dc10880071add037e35686af0126187c34d869901be54342f640df8d5a1abc30f85cd0d66079412480310dd21b9406f8cc504c2044466140df8d5a1abc30f85cd0726053406ec6af0d664b1c0f2824900621ba437281350932044400b8d1b04c234d2045c0930d5e1ab43598c9f193a329c1898393258e187c65285cd0116323409c8c8b002e126409a408b8d5e1acc96381e500621ba435886e5093e005c1af8c8b0f8a43540838f5901163edc0bf8c8e81771abc358831b07c20d5a053c05300621abc37486b10dca1acc0f287ff219e0d5c1f9808a81271abc35981e500624dfa044c03119dd019601b803519fd00c601880650d5a080c7d286130112004404980a7017604fa062c0410dfe08ba05dc041039e0382053c6e727e9024e35686af00620194101861300221b9c64093f50d5e1ab442340898062019410186130dce1ab415f80a701120e5c81b8092814f00c403282030c261ab415f84ff01271bdc3568d9480cb1abc35980a70062019414a85ef018a1ab41478093008204bc1ea803f0b662864537845d041a26bc14f8fe4812700c405380930d5e019404483810d660a540f2830b1936000469e8d4519fa082c0034089818a0222049c0a70062031437386af0d5a1ac43598397073240dc032829503ca0c2c0498041007e59fc4d78d0681271abc35880e71a82024c98440a780621a6c34c80a7070a17b2053c30b0062031437386af0d5a1b9435980a7017602e406b829301fa423c1c684070762039c4d79597047902ee185869b0d3202ec848836b0bd902ee34d869901f6054a053c0310c261abc34d86990d5a37c2043d3090e75002635786ad0d621acc004967f010e073c9848c4281371b9c37486e5194e33d465e8d43109e051c0ba85d48063026c01880a7265a080a053c0110062355c34d86990d5a17a468e820d0bae35ba04dc0310d5e1ab404d932d2a01026e00880310d5e1ab437286b3052a07944d78d0124d61ab410682032aed00c637393f500621a6405395512966026ca8840a78dca00c435786ad014e0884a8040a780221abc35680a714de01041858d42814f004401880bb0dca031437386af0dd21ab435886b30df6028c6268285269e30ac4e280a71a8635a414f8d0922c6051c0c895388177031435786ad0dca1acc53481c918d631dc0e785ff1a1202ec11086d881b705bc66f403180221a6437281a100621a640964031817a1abc35686b30172036c06f80d7052603f44d780dd1a0a324c6708cb12a020d9c01892db01d60f4c6814031996241fc38c87250d621b9435983cf150600c42f3816d02e2330466d80ed2af103ae35786ad27cd031606280ea81fb1abc3598b7903c9039e35786ad0d66079407340d181a233f2075c37101d5034624c869d0e6213bc09c80d081d71abc35686b303ca00444d780e1861633f206ec6af0d5a1acc4e040c59d121ab43598fd903cd02ee35786b304ba0792053c6ad0d660a140e7823681371abc359829503ca1ab422383b1041a26bc67b8d090ba6342a04ac011135d02460628668811f023c0b483250b4e00449268c7513e21ccc07b8a7705ee03541838bfd189608546308245179d023e0088c29007605a419282ed273a2dac37d8c270c22291c1f28c2081070724833816280eb18fc1da404b8c8e0c14a178e228047))) (q (ReplayFast.packedGroup 6 0x534c0e381cf04e62b6a017c0250d5a35a435795011ad600c469a8d690cda1a6c34c85e51f4a341c10f82c0804b00c4003814919dd001e003802508aa00c434c86e51c4500a60088c08804b001c0188cdc800f00a40038031007e17340178025006a32646908d0f05a2197a01ac025005e00fc2e68029000e00c435786e90dca1acc01a81e528ae069c01b82d1007a34647a09560807b00c416886ad057e19dc35986e500621ba435781e528ae069c00e82770ffe4b1c2e6806f0e2e3f24ab0803c806f1ab401282bf000e010a012c02f007e1734014800700621abc37486e50d66010401281e504ee00dc0278ca3192a326c64b80590126329c0288053193e0db41c08ca9194a19cc0324053865a328c0698359081a196c1ce8fdf02824ba464681951921014665386b30d5e1ffc3588c9d2a9e0e34aad9581193e329465083cf29ca3f7c3ef90751921013e35986e500621ba435781e528ae069c00e82770ffe4b1c168822b0422346401ecd0d04fa347412485cd0d5e1ab4358804f1a26552c38b87210ef21efc3f1823b0cb6188468a836d0702347c68d86731206465c01e8c2b190221ec626404f8d5e1ac435983772ab6560468a8d17012e407409387c9009e330a01bc6b3005e1b9401886e90d5e00a401281e528ae007413b87ff258e00fc2e680070d6234cc64c8d211a1e0b440498d37006e34b4676955b2b0234c404b901d024e1f24662804f8e42454201bc5cd006200dc027805d1a5d013e35786b3258e00c41b68d39082201a438b82ab026a333c0ca8ce6805f001c01886af0d6601440f281b1200609248678053005e34cc64c8cb500aa34b2017c02f00a206c486780530d5e1acc0f28249200600a4003804f042234646598d1300ab0f5c420404f800e1acc02890030362433c02986af03ca09246518c89193a42a41eb872b0fc6240c654402f8d66014480180070362433c029804f005e1abc0f282490d5a0afc02a80430d5a1ac435980671976331c060806d80220dba033c6731aa20c7c38c8725215232fa02ac0311a66326465a8d2d01de0c7a028c031006a33ec0148d0f0352326400382d1004a00fc2e690a30e2e3f24ab281fa806b1ab40148025057e001c01a8043994619cc65440358d5a00a401282bf000e00d468c86731a3d00d601f86ad0052009415f8043006a1734ad395628087001c68286731a15009602180251926084467b4025843a0092021c031193233ec1058d0e807f00a400380310d5e1ab430f9501194e34dc6b18d1d042219e415f402980621abc37486ad0dca1acc014861f2a02081401f8d0904e6025201fc0310d5e1ba437286b3035e0382014c029000e1abc35686b300aa079401f8ca3192632a43398285046e086c0e38ada807f014402a8029000e00fc35686af0d6607942e6869b0d32178c1c6804300ce19cc6858d6b043a00d44d7806d1ab2134c16c406d8d621acc6018a0a80cf08dc020821d1a0e0344032c6e70d5a1ac481b934e808735946a98d050502087401a80bb0e2e1c7c3df878f29ca02446ad955b197500fe35786b300a201540f280290b9a001c021803f1aa5010e02185cd00ca35646a88d0b0cb640b405d40658ce608dc10e8d0100ca33fa028c02900a2001c2f08ca71ac635bc3398237043a3e9468440658cb61f1c409866280ab00c437486e5022100fe01882d11aca4bec6a4402980a2001c01886e90dca34dc6998c990bc2033469780550052534c13940298062001c2e68051193234dc2f08d2f1a7234cc0328cb5019a015467d8ef30d5e1a6c35686e50d6626bc01f809f079e019c4878d2d2ab634c4318901d25561f046908fdb0051019e0188c99006a001c6998d2f019a1734036838d1a5a0c4c32d87c10f921ee439083350396019a036c0070062326469786b30d5e0e74aad8d31062e01b437b8e3a80cb00c469b8d33019a015467d86af0dd21ab437286b300fa09ec04a405580621abc35686b300aa563419e81e51a5a00bc65a824906b5014601886af0dd21b9435980db00ca00c40288c990d5a33ec11282be80cb00c402880070cea34ca028c00700a219b433b8d6480ab014cac6405180a208ac0534051800e328c33b80310d5e1ba437286b3046e087c06d8c92800f00c400380510bde019402a83a1010a32646528c930116087c04d408580ca01442f780550742001c01880851a6a33ec69682250b5a026e35786ad0d6254045378a4306da55d2042c09b000e015402180cb00a208ac033871f105a01942f783a10d5e1ab435880850b9a0db4053866d1a1635442d68607010e111439a40a78d5a0afa04dc00700aa010c06580510456019c38f882d0f1e1c5c7e480651a0e352c2d6809b0166029c11182051a4d02ce2e68605014f19b46b5409b800e019468380510d5e1ab468d95010b9a558a02ac05106e60152045cc930b5a3272042c08b00a101961bd805100ab17bc357869b0d321ab42f1950080a301441c98007006234dc68490f3002a0364076809b04a232f2028c051084643ca028c0070d5e1ab40288d691a0e0df406f861e80a3033c003805100ca02141c4804300aa037438b87bf1f92029c01880e31a5e343c6968313041602ca071c21d2ac603ac689831306ba106c68f4055800e033c0288065010a0e2402194d300aa1c5c06ec0e50ab200c467380bb843a) (q (ReplayFast.packedGroup 6 0x44074419d80220d1a0cdc0110419065e008886e832700446c641918022502a0c3c011283506160088e6c830700444e54181802210ca0bfc0112ce505e60088ade82eb0044999417380224ffa0b7c011189905b60088bb482b7004461e415380222ca20a8c01117b505260088b62828f0044557414580222c4a0a0c01117fd04f60088bf0826f00444c14131802226da096c01113c1049e00889f2824b00444c5412380222c12090c01115f504760088b1e82370044534411980222afa08bc01115d104560088ad88223004463b410d80222e3a085c0111745041e0088aa4820300445e840fd80222d7207bc011175903be0088a9c81db00445cf40eb802226ca073c011146d03960088a3c81c7004456340e18022294a06fc011151903760088a0881b700444ce40d980222862067c0111455033600889d08103004452540718022271a025c04b0cfa1a5c047404b8022023c0b4804b153214c407b8070809700440b480f7009601c60388bce8097004453b8ae7011e4f446439141009627c40b4832501022ff403f8a4f1739023e008816914ee03dc17b808f18ea00445e780112282018402589f102d23fac192408f802205a453b82f701ee001c192804b13e2158c04780cd179e3fb43cc8793103e1e2c03c820d0d9248245ce94dd02ae0564030852b08ca0454292830d013e4e5a066c5630cf901c6008914100c205a4192804b13e20914614404b819a01c40258b3b0cf9012e0668003019e191c14a8e230096034e7e39068819f01c433e40cd80e219f400880d1173a30a40678ae717fa03340388c75179e05a41928a7728be071c3cc87930f36207c3cf87ed1f0a08343058007065e2dfc3f885b50bde312c1b6858725b9034608c84f90235033e17f80710a76022c33e40cd802205a407b40718022450403893d1190e1e145738169064a060c03e8b9d149e29da038d53f0f0a450403380710c9d024e2328060811b36dc03040658c9a019203dc2ff0a7601ba031c09300c1014e16e853500c645040388053024101c621e8557011a02f2003c0d118d63f345fa807b15ba001c4f4807f019a32040b480cf168d001e03d8add019a32040b48b4700e20bfc0038b9514de31ac527853500fa049203dc2fd02d22d1c5e380d118d601ec3c2806113d229bc02080d31fce14c447f826729c203fc8c440d382d22d1c1228c1e81a3033429140cf972a293c53740cd819a2e5405b8add02d22d1c53780cf188602263658275057a0222067c29f00824d543c9879f0d8227340f7820c819b02dc56e8169168e31fc5e382a114de021e02093550cfe1e4a042c09f230501c60428071019a31aa042c56300f501c6038800718d501c604287850b8d014e06b8070800f001c29182ff00a614e429780030111001e5e382ff000e01ac327914118fe2b7411a86a70172431416e80d2800f31fc6358bc72c96001c62180cf0dd6034404340d38dd605a45a382ff01a6055c0c680ff1349034e0b48b47135e4192068c169168e0bfc56e81191b7a29bc0c682dd02ae02aa043d64b178e05a45a382ff18fe2b74043824314de26a40f2804101563a3c1208e94819f05a45a3809300c21f3c2a08f1b10161ec48334007ac9631ac3658243019e024c3e7800709de3ba42b98e7a819f592c5e38169168e193cb0982dd20ce2e543d58797135e4c72066c53b0df60bfc0458c80818f040c87b408585fa191c04240c1802230aa05dc64d0a66010a059c04105020a1c11740a983a20aea053d14100c1001e00381e0813f001c5ac409b800e02a204cc007018d025e00394468127001c0ad4091800e13ca045c00720e10226003891a810b001c922406f800e412a035c007286101a600392a880cf001c7b64065800e3caa02ec00724dd016600395f080ab001c8844053800e4482028c0072a4d013e00392208087001c7ae403f800e3cfa012c0070d55005601284f7240e119c354909b068641dc7a3814310be0c8c1dc839d002a4922012cfcd27824d1403084f9075e03fc43480250c92193431f864500223634b3d8511027e19f412182a102b208d4a9a8e630f561ebc3cb8759056a372c7cd82dd03a215cc7a4402580220ebc08f93c101fe3f349a2806120ee00940e4899d160a2ca404c894510161d6c0bd807d231a04fa012c025268a4f041a183af023a0cc40fc83a7023e14dc27c848f08b603fc03089b5007e142440287970576372c125403f868614dc27c848f0d424e22012c34327820ebc08e8331023e14dc27c848f0d4a009487c9001249500f64d686c113a100de0038144806b001c37840318eaa05ec0ac8510805f00ac1a0402586a201aa00bc52d00c1002e27a94750b4605443a080bc801304ec0054007805e0094267800700621b9c357869b0d321ab4372869d0112050c01a86850b0a005c1c2861f099217b40048fa51999005e00380890dce00942678143006a161401886e50d0a1abc34d86ad0d62005ca80938b269e59fc2ff8086802f00c43728685004a1b9c37486ad0d6235bc69b8d630baa19cc00b8499269d00d60178025000e00c437386af0dd21ab4372839706fe1a0c99695011aae335cac185d4805f00c4003813d19dd009600380310dca44cc0128d6b006234d400386af0d361a6437486ad0dca1acc0178385072e357c33982850c3e0b042f68fa51a0e) (ReplayFast.packedGroup 6 0x20644128457024216246e38072808f025400380dd01b2011c15c829f07a9004e0038095227620640f285890036158c0538fd91ce2004c06c81af01c1004e00380952276208c3bb81e50b120104059801300e604e432a8e3f0286015c0ca8d9120b6032405a4073822e011c142406d8c3e540404a81b4807b03bc03f814880731e140c140298a7e006c0538555075200a43c98f7d007a143401c80cc808f07448e580a8807b006c0538e4d217200a2019c127020247ec0b7402980420ad2012c9010095006e01280ff09fe006c0a6807301e5009607f84ff003605340398046803701240e99409003603dc019803d0af214fc0b680d702d203d403884e9004a00a40b9858707b1009600184e9225e009201ec01b03a650240b4811d1f9a054404080d700e2504c0ce818d01ee067c54c8037000e0604065804a8037035c7e684ff007a03fc036870d21a202848f8814d216e006c1ce84bd026901b606b81692812074c05b810309fe03d4062812301fe01b4044814c818b059c053408989fe03fc6ee847d1bb2535c1c5816d216e14fc906406d81ae074c0b49409007a13fc7e6806d008202dc06281030246067c04490bd0002029c0ce815905160c2c6ea40c581ae03fc0a78769217a12c205bc0d7281200f40e98169033e3f34036804101b613fc00080a70006049c0d181550336012c7939429039900f6a0480d7007a05a40c1403d8176502406b81d30562040c0368131008203d414f80b701ae074ca0480f509fe04c407f80a700063c9c67580bd285242dc2748073039a14fc01e814d009604a48dc82d50f46201205bd409033603143d088032812066c0e980d7056213fc05b8185014e117c07a857d0e92001c02581d51e4e160a0eac0a70a7e14240d6c3a70159063603f8a4f01e901b6036813681af109407f80d70af60a7206bd4851b9214d417f818d0f0a1114787911b003605ac0d69676801b0c3c01a80d704d600320e9c0ff2012277c47f41cf812605d424841cb80061bd20c1c0010306029c09f41838382051409180db02b207140c186eb0a62047400181cb064a07340cd8121024653743d587a3005e03620e6cceb2196027e04f95a28397048c9be880b0f6253740904183824605640008285006e2a641928007054a051408e818308be16ba0e2c001027d070600080bb027d06fe282853c837b141423a41bb8a0a0f220b3c50502cd05ae282816a80c3148403041b98a4a01820dbc52700c106c61dd8060835b153c03041998a5e01820bac52b00c105b6294806082bf11ac030414b803a2612084c667033103f60208dc48197010433040c58d7e07ba055c0410155024602089a0811f010494a402f80823e1200fc01f005d022e020945e811309240844075808212ea016c02d0edd014e0208dee808b02441f5403982b205b2000d31100010086150829f01f900060298203016e0004010807506190006010816900a6066c01c81ad01b2010400080150006011201cc04b0042005401080030072039c0678081011204dc37a853f241a0c3473980608073000c010816900a6066c020803901de07d435f8089033e0b9a044c53b05fe022a02dc55b00c101163228f870616388a01cc041004219140e3803901fa169414486f51bae0c3201cc05303361afc01c932e8043014c0cd81690042051407281a50216052405b8147265e27ac3c940218d2e05a401080b7012900860038053033616240108799103e20d489d85b50bde17d4196832f01ce020427c9123016e073403080dd235e023a010c00700a6066c2c481690042012c02281ad01b2048409180410bea1afc15385b11fca206405b80890f3e20940a982d7094212d2022c0070042012c02280410cf6016a022c00700a6066c2c480c50b6220640dd816901ce033c7998fed2aaa03fc16e80b7039a022406e814b035204d42308045004e35b403040c58bde0732010c0530336008406285f501ce286cada80dd28f208d40df40c580a6066c2c485b110321e2c06280e7143602dca3c80dc818b0104a94805b9fda03f2010c053033616240b481ad01b2048409180410bea1afc15382310b6203147f280cb103202dc3cf878b104a037c01082d708ae12d42a684a100b5014e0af8613241228bc14c8379017a09c49919418808b074412480450b1205d42d88079010216242e682a1041e1e4c7f682b900a6040c98d41758d7a126415088190e1645040ba40458d7a06dc35e849903a2169c12482a1056206e491f845d1be64d3c0d8804483731af42c485cd03a20a840dc845d041e3f943c982b9020606c498d41b98d7a12642c482a1037a09243c5870b28f205d43e1804a836f12642c481d1054206dc0dc8003037a1e2c385947902ea012c7398361017906f640c8079010106e62c482b1041e20643c985b51fda0cbc0d241b78b120a8c91f832f041e206449e41b185fe1624150853b00f6012c045923f08ba07120d7d379019d00460089546800f0044003403d802200f2018c011006106b600881fe8033004400c415580220552009c01100250576008815c808b004402241ab802259ea03bc01100ed06a600882fa834f004412541a5802208f20d1c011075503d600880f4834300441c140a38022028a0ccc011033104fe008813e82c300440b0410980220422002c0110009067e00884c681d3)))) (q (q (ReplayFast.packedGroup 6 0x36004804b00c20004006819b002604340578114801b05a400480050486010402580a719d606ec0038061000205a403980d901ba061c0f291b2801301840b480090082007c006805301b2037405981a480a7007c32080a7000205a4029400d803e029c0048041000205a431e800d01ba014e62b802100060732006c01f001205a4030863d014e0b740068003039a066c02080d9034a36b47ec80b70351003631e8531133213d42c28af70846003200fc169000a0022006c0a7003e568c45f40098012018400081690072014c006802080a7002432080532196011404d94ba80a705a4004803900a6018408d819b02d200e4320810d1b5a0c7417e830b005e1e847cb87a91fda228c041403980720722029c0610002014c006801280a70184003800900a6003c0bf808f0235014e15080450336014c08d4009801201b4030800100363fc43c9800d0336004c52c878b014e0184000843f0345003600d80a702d21b24675859b134a08cc04f8638801301840b480010392029c00480130d923f6490481530a7e04840e68461240a1bac376815702b2036c0c78905001a258486440098036029c0b4806114b2036c03b800902b2003c0bd81530ea211847be850b0a7e2bda004c00302d2165431e88cb00110186030810b020e05a409180e7038e0004080828b034e03e4053801b05761e643c1818904b603ac03e853500d753d4369816a80c305a403581230216000402580610f0a069c0108ceb017a00a4869407580ea046a035c06b0c8200040b48079000601840e6802080f3000415680f880d7029c030c00101f1015600b805c809f06e49cb8060807b06cc0254031850a001c0c88023009d003e000920f00f21b341b6800f06920932007c079007a2c0408f8f8f001e01ac07f805b0062015203cc03d01fe01ac007819b00f2001ca80858900be01ac00380950b62208c3ce805480f301ac01e80ff09c6118c1a4809d2a761bac0ba813f006201e40e18f0901e256c203cc2bb0572010414f80ce806300f407f806b001e00543cb8051054601a403f803080ab001c028813f03a2015415c86fb053e043202ac00703220a1497e80ec807b138c883800f002a118c9fd91f100d60cb482b8007238601e4052809503ca0154a8085b71bee208c0288069027e065c2d4803c814b01ac02f405589c6441c1a5846306da4714a36813300a901e627191010dd601ac23193fb220e0cb482b80072386003c2f783770c3e4734aa181692196025402580e90b6e03e40288515027d01ae272925480d300040d540518002064a027d3db00950136a9a804a8047045c11b8023000e0404150808b0f321e4c40f878b00f2066c2cd86c905e208cca978291014a1bac027805100d203ec2f7837723be123c0bc40238202045c026819b01161e4c3cf802f01d90076182864b00d604440c58101050a0a840a0804b1532248ca1580a3046e0664060800308be0ea4076812b003a066c37a853f1c26008c40287971fda070c92b401d8b9a163435f81f50406425c2b685691ced006608980a305fa0594089864b017e08cc00c81c304f200740a588e32979006600c8175153102fe09381650096044c1428101054205040078a9902de485c0ba40b7814e11840cd82490002006c0098a59016e00040d140b58166029c7ec801b000205bc07684610d8202d40cd96110096296409380b782b201fc058875102f502d600d800102d2013402580a3134d02ce1e782a10036029c0008169000e004c0e886c919d60ae43cc8793106a1e2c8d782f1009608cc04f91e48143029c7ec82a102d2006c050819b2412013429f804b075202cc020812f01ba3c6c7c0947881670a844d282b5046a1e4cb3080e281431944025924b046602b41d38fd9014e29640d183cf02b219bc4ab87ad0f5e1f5440483db0a1e11840b0400b850a037c050800b009602a61ee80d88017002c09f40a1823a169c09f80a70036004c67590df2bae3ec43628153099e14fc7c587e51efa3dcc0ab815920a2036a024c13f014214fc02440a1814245fc0cd40a181be04fc0538285002a010c050804b120220dc40488f90a16056406d40a1814e0474021859501420e9cb2340a1814e142440287e900361204267966e8113163472f91f6810306b480d4073828e050407281450122042a036c1090235015e482853529ea446c901404388be05cc0ae8118807f06c486540338df605ba010c0210026192c17e803f00ad0086009864b05fa00cc02b80f30026192c01082fd052609cc05f833b018601b4ad1829326fe0b74009864b05fa0aa4061878502d2011c02b8039005202b4025403382da010a010d0b709d2029c009864b05fa26640b9853f0186011c0ee80390f0a066c00d802100964ddc05180328043004c0ee80390386006c0ea8021284901b62208557216d015e4cc81ca808f05a401c80a70f0a04c40a881a5048a042a009c0470176004a023c19b000e162400d95010026011c02b814102d203f401c4057800e540400980470336015ca3e80410036370c01c4057800e540400980470336162400d805702d200e202bc0d501fa0302023c19b0b12006c07280a7008e1d1c040404782d200e40538c57241e012c0d080e123f2033a009c1692a02187c0cd801b00da004c00d800703361624a8080952276208c3ce80470082) (q (ReplayFast.packedGroup 5 0xa140a080610012158c0938185037e23740be80c702be016c3cc857502e2055c3ea803107b5008e000802102d2028c0114031874e06da011c001004208dc009806102d2000401082850542050400680c1009600b4003864b1532008c05c803101a60072018c001001a0084060816f02d20a1400180090ac6018409381bf018e057c02d8157010a06da014c05b0de9008e0008021158205ba010c6fb0011004e00485630002004c09f4019820a022a009c061054200242b180010df60144007804b010e08da007c001004500360048001001e00cc06880090ac60184000800d0542004c00c82a30df601a402892850046012a00cc00d0026002403081690ac6000437d8069128a20140768797046e028c33d8ff11fda001c07f81c3267a0062009c17500260bf404b809302ea13e40e7848f067244a40274013812605d4030800d0542002400081690df613e4247832d0692028c018400d8012158c0e24009800200240068117022205a41428141016a0182006c001001204440538169050a018400d8785014646240934009800205a4004804b001a0bf401c80130c9600ec0538785133200840018ceb0b2606ec09d80470006029c1d4878500360184014815902ce389a014c785026e010401486f4807700340098a9900c205a401c82a10012012c09e8053033619442c680570076018c1d4845f01120432031c64b02d200e40258063002201d40864057801e42840ba815b254a04b2029c13d001a004c54c864b00c205a401c82a105fa00240258593000a014c00790a102ea35340ad812d075211840ac92170a1e08cc40282790f2e4ef2029c169001a004c002864b0072002401d810d00a6056c22e92570c1e478c7d28fc7065a50645ef81fd0259014e89e801380c205a400680390012012c003801f02360bf40308001014e006c3c28013026e33ac8c48b79259d007e2ff80ca801b00240b4800d003e010402980d902d2029c020804b00c20004150807301ba028411a8f2d234651e2029c169000a007e0068009009601840b4801f03920454048811a803f01840b4804b014e006c00f823500a6051402b80db00ee235c3ab8783106a095c3388f2c80af012c0298061046a029c0b4853501b20a2c02b88390f0e095c03e806a80af029c025816900a605141d48061046a24040cd8ceb048606ec771830b1db9014e03082350036269200fc01b014e0184000816901be051c0508ff107521e643c99189106a3df4092862505fe14d434885090a1e14fc0ab8056801b01840b4800900960004003864f001a007c053801b00ce014c06f91890249014e0b481b30151007e0e481b30229) (ReplayFast.packedGroup 4 0x5bc014815902ee54d2009c00d0096040402f8117050a0a8433f87e4801b0024060801d02220404011812700be000c0ce8027000e192408b82850b2a04ec00687e50042004a006c05f004606740938101003a044400480c1227205bc006816702b23e2c2b98e1e804f045c14281911b961e4c3cd8f7d0f161d643f68a0d22724a04025800d02dd008e08080090a76008c003805f00ba0a1408b807b0096028c0d9402391f20022010c78b08be0564058804c803b3f340044019836202b2009c595036218dc00b8345137210140b49002801f00f4003400d80b60232004c0090df6004c24c800d00060184000816902820a1406082a1001e012c0108019046e00b40039265003a06641238059004e00ac0de401980420024006806102d2000414280c10026008c89b80ff001e012c08b8235046e02ac00c815711d9008e0b48001014500860098001001a03040308169050a0084004400f8026000400680c1001205a41428061001e00860c280a3226d003e0098001001a030422e8169050a00242b1806101da1264007809903321504022819b046e15f4003802f0f42200c040401380c200040b4801305fa0084142816f004619045608293061e0b740189069266250aa018c01305fa008c000802102de2b04149830f05ba00dc00680c102d2))) (q (ReplayFast.packedGroup 3 0x3e0c0ac8136801f006c0098003001a0ac40008667001200740d58011021e045412287990f26005c40f88350f16003c376801f000e45fc00c80250335007e00482a1129251e40cd803f0095003e004803500de1924007401b802600340008667247e01c4004801b014e010c362853f23e5004e000866705fa004c91f80650011004e17e800d0002199c004805500ca09140d5400d8002002447c807b000e012c006801f0df60024a07811a801b0024a07816300071bec000c0010046049c080801d02220024060805f050a000c02a815907bd000e080805f050a008c0ce8003024e007408880c1022e003402580132272) (q (ReplayFast.packedGroup 1 0x140018009024601240058006800b000c0e08008800700043338003003a03e2001c003001e0ac40028009001e0104150800d014e02ec02186c50a7e) (ReplayFast.packedGroup 0 0x49340008015001100060b480010cce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38721 : (runProg 6 (evenMask 217) (s38721,get4 s38721 0) p38721).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h64 h69 h76 h80 h84 h95 h96 h100 h119 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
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
  have good : Claims4 f s38721 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5067 u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1973,Z5754,Z1973,Z1973⟩,⟨Z2681,Z6966,Z2681,Z2681⟩⟩,⟨⟨Z268,(R (R Z4135 u84 84) u93 93),Z268,Z268⟩,⟨(R u7 Z1139 7),Z5199,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5860,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z2925 u119 119) u128 128),(R Z7484 u80 80),(R (R Z2925 u119 119) u128 128),(R (R Z2925 u119 119) u128 128)⟩⟩,⟨⟨Z450,Z4535,Z450,Z450⟩,⟨(R u126 Z1544 126),(R Z5336 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u76 Z2287 76),Z6374,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3319,Z7750,Z3319,Z3319⟩⟩,⟨⟨Z685,(R Z4918 u84 84),Z685,Z685⟩,⟨(R u100 Z1852 100),(R Z5484 u91 91),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6777,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3782,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z984,(R (R Z5095 u84 84) u91 91),Z984,Z984⟩,⟨(R u71 Z2010 71),Z5779,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2719,Z7055,Z2719,Z2719⟩⟩,⟨⟨(R Z298 u69 69),Z4223,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u57 Z1242 57),(R Z5229 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2204,Z6006,Z2204,Z2204⟩,⟨(R u121 Z2956 121),Z7526,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z483,Z4583,Z483,Z483⟩,⟨(R u65 Z1698 65),Z5383,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2344 u125 125),Z6450,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3359⟩,⟨⟨(R Z780 u12 12),(R Z4956 u91 91),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u100 Z1868 100),(R Z5539 u93 93),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u121 Z2550 121),Z6823,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5150 u84 84),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u100 Z2061 100),Z5804,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u126 Z2807 126),Z7217,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4290,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1322,Z5278,Z1322,Z1322⟩,⟨Z2235,Z6114,Z2235,Z2235⟩,⟨(R u57 Z3034 57),Z7592,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z582 76),Z4650,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1746,Z5403,Z1746,Z1746⟩,⟨Z2402,Z6554,Z2402,Z2402⟩,Z3424⟩,⟨⟨Z859,Z5016,Z859,Z859⟩,⟨Z1911,(R Z5569 u93 93),Z1911,Z1911⟩,⟨Z2605,Z6894,Z2605,Z2605⟩,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3864,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1106,(R Z5172 u84 84),Z1106,Z1106⟩,⟨(R u57 Z2095 57),Z5833,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2849 u63 63),Z7333,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4355 u91 91),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1398,Z5304,Z1398,Z1398⟩,⟨Z2269,(R Z6294 u80 80),Z2269,Z2269⟩,⟨Z3121,Z7644,Z3121,Z3121⟩⟩,⟨⟨Z632,Z4695,Z632,Z632⟩,⟨(R Z1790 u36 36),(R Z5461 u91 91),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2449 u79 79),Z6678,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3471⟩,⟨⟨Z910,Z5040,Z910,Z910⟩,⟨Z1951,Z5722,Z1951,Z1951⟩,⟨Z2649,(R Z6933 u80 80),Z2649,Z2649⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3739,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z972,(R Z5071 u84 84),Z972,Z972⟩,⟨Z1977,Z5759,Z1977,Z1977⟩,⟨(R Z2691 u36 36),Z6978,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨Z286,(R Z4166 u84 84),Z286,Z286⟩,⟨Z1182,Z5203,Z1182,Z1182⟩,⟨Z2171,Z5954,Z2171,Z2171⟩,⟨(R Z2930 u128 128),Z7496,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R Z464 u12 12),Z4547,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u96 (R u95 Z1634 95) 96),Z5365,(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6394,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3326,Z7766,Z3326,Z3326⟩⟩,⟨⟨(R Z699 u80 80),Z4934,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u100 Z1856 100),(R Z5489 u91 91),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u57 Z2509 57),Z6796,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z988,(R (R Z5099 u84 84) u91 91),Z988,Z988⟩,⟨(R u71 Z2021 71),Z5784,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7064,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z308 7),Z4235,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1250 57),Z5262,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2212,(R Z6026 u119 119),Z2212,Z2212⟩,⟨(R u121 Z2963 121),Z7562,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z493,Z4610,Z493,Z493⟩,⟨(R u65 Z1704 65),Z5388,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2377 126),Z6486,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3376⟩,⟨⟨(R u1 Z814 1),(R Z4962 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,(R Z5545 u93 93),Z1879,Z1879⟩,⟨Z2563,Z6864,Z2563,Z2563⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3835,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R Z5154 u84 84),Z1076,Z1076⟩,⟨(R u100 Z2069 100),Z5811,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u126 Z2815 126),Z7288,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4299,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1337,Z5285,Z1337,Z1337⟩,⟨Z2239,Z6162,Z2239,Z2239⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7596 u119 119),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u76 Z592 76),Z4658,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u100 Z1752 100),Z5408,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2425 u63 63),Z6610,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3430⟩,⟨⟨Z876,Z5021,Z876,Z876⟩,⟨(R Z1921 u69 69),(R Z5578 u93 93),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2611,Z6898,Z2611,Z2611⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3881,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1114,(R Z5176 u84 84),Z1114,Z1114⟩,⟨(R u121 Z2119 121),Z5840,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 Z2883 64),Z7393,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4383 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1433 96),Z5310,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u100 Z2273 100),(R Z6310 u80 80),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u126 Z3206 126),Z7674,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z4711,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u100 Z1796 100),(R Z5467 u91 91),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u64 Z2462 64),Z6694,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3498⟩,⟨⟨(R Z914 u84 84),Z5045,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1955,Z5732,Z1955,Z1955⟩,⟨Z2663,Z6946,Z2663,Z2663⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3754,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z976,(R Z5081 u84 84),Z976,Z976⟩,⟨(R u7 Z1987 7),Z5768,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2697,Z6995,Z2697,Z2697⟩⟩,⟨⟨Z290,(R Z4175 u84 84),Z290,Z290⟩,⟨(R Z1207 u32 32),(R Z5212 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2185,(R Z5970 u80 80),Z2185,Z2185⟩,⟨(R u57 Z2945 57),Z7506,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z472,Z4562,Z472,Z472⟩,⟨Z1659,Z5370,Z1659,Z1659⟩,⟨(R Z2321 u61 61),Z6410,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3337,Z7838,Z3337,Z3337⟩⟩,⟨⟨(R Z704 u80 80),Z4943,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u100 Z1860 100),(R Z5494 u91 91),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u57 Z2522 57),Z6804,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3803,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z994,(R (R Z5108 u84 84) u93 93),Z994,Z994⟩,⟨Z2044,Z5793,Z2044,Z2044⟩,⟨(R (R Z2766 u119 119) u125 125),Z7093,(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),Z4247,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1288,Z5268,Z1288,Z1288⟩,⟨Z2223,Z6046,Z2223,Z2223⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7574,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z519,Z4623,Z519,Z519⟩,⟨Z1732,Z5393,Z1732,Z1732⟩,⟨(R u126 Z2386 126),Z6510,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3386⟩,⟨⟨(R u65 Z843 65),(R Z4976 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1898,(R Z5553 u93 93),Z1898,Z1898⟩,⟨(R (R Z2582 u54 54) u58 58),Z6885,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3841,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R Z5162 u84 84),Z1088,Z1088⟩,⟨(R u100 Z2073 100),Z5819,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2826,Z7307,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z343 7),Z4306,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1362 u31 31),Z5292,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2243,Z6202,Z2243,Z2243⟩,⟨(R u64 Z3088 64),(R Z7622 u119 119),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u76 Z596 76),Z4663,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1756,Z5413,Z1756,Z1756⟩,⟨Z2429,(R Z6626 u119 119),Z2429,Z2429⟩,Z3451⟩,⟨⟨Z882,Z5027,Z882,Z882⟩,⟨Z1925,(R Z5584 u93 93),Z1925,Z1925⟩,⟨Z2619,Z6918,Z2619,Z2619⟩,Z3671⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4110,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1123,(R Z5184 u84 84),Z1123,Z1123⟩,⟨(R u121 Z2126 121),Z5845,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z2887 64),(R Z7409 u80 80),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4403 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5320 u91 91),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u76 Z2278 76),(R Z6334 u80 80),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7695,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z654,Z4723,Z654,Z654⟩,⟨Z1817,(R Z5473 u91 91),Z1817,Z1817⟩,⟨Z2472,Z6713,Z2472,Z2472⟩,Z3506⟩,⟨⟨Z922,Z5052,Z922,Z922⟩,⟨Z1960,Z5736,Z1960,Z1960⟩,⟨Z2667,Z6953,Z2667,Z2667⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3775,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z980,(R Z5086 u84 84),Z980,Z980⟩,⟨(R u7 Z1995 7),Z5772,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u100 Z2704 100),Z7024,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R Z294 u69 69),Z4191,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1228 96),(R Z5216 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2189,Z5986,Z2189,Z2189⟩,⟨(R u121 Z2949 121),Z7512,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4575,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u65 Z1689 65),Z5376,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2332,Z6430,Z2332,Z2332⟩,⟨Z3352,(R Z7851 u119 119),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z716 7),Z4948,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1864 100),(R Z5501 u91 91),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u121 Z2542 121),Z6808,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3809,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1038,(R Z5141 u84 84),Z1038,Z1038⟩,⟨(R Z2055 u36 36),Z5798,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z2771 u119 119) u125 125),Z7168,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4275,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5272,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2230,Z6070,Z2230,Z2230⟩,⟨(R u57 Z3021 57),Z7586,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z575 76),Z4638,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u100 Z1740 100),Z5398,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u126 Z2393 126),(R Z6530 u119 119),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3415⟩,⟨⟨(R u65 Z851 65),Z5012,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1903,(R Z5563 u93 93),Z1903,Z1903⟩,⟨Z2590,Z6889,Z2590,Z2590⟩,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3860,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5167 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2080,Z5825,Z2080,Z2080⟩,⟨Z2837,Z7322,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z364 71),(R Z4343 u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1366 u31 31),Z5296,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6234 u80 80),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3117,Z7630,Z3117,Z3117⟩⟩,⟨⟨Z609,Z4679,Z609,Z609⟩,⟨Z1765,(R (R Z5424 u91 91) u93 93),Z1765,Z1765⟩,⟨Z2438,(R Z6650 u119 119),Z2438,Z2438⟩,Z3456⟩,⟨⟨Z899,Z5036,Z899,Z899⟩,⟨(R (R Z1945 u46 46) u54 54),Z5714,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2635,Z6924,Z2635,Z2635⟩,Z3679⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4123 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1127,(R Z5190 u84 84),Z1127,Z1127⟩,⟨Z2138,Z5854,Z2138,Z2138⟩,⟨(R u64 Z2898 64),(R Z7421 u80 80),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4414 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5324 u91 91),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6354,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7729 u119 119),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4911 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u100 Z1848 100),(R Z5477 u91 91),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2482,Z6729,Z2482,Z2482⟩,Z3517⟩,⟨⟨Z938,(R Z5063 u84 84),Z938,Z938⟩,⟨Z1968,Z5745,Z1968,Z1968⟩,⟨Z2673,(R Z6958 u119 119),Z2673,Z2673⟩,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z968 u84 84) u87 87) u91 91),(R Z5068 u84 84),(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨Z1974,Z5755,Z1974,Z1974⟩,⟨Z2684,Z6969,Z2684,Z2684⟩⟩,⟨⟨Z269,(R Z4147 u84 84),Z269,Z269⟩,⟨(R u7 Z1141 7),Z5200,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5864,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z2926 u119 119) u128 128),Z7490,(R (R Z2926 u119 119) u128 128),(R (R Z2926 u119 119) u128 128)⟩⟩,⟨⟨Z459,Z4539,Z459,Z459⟩,⟨(R u126 Z1545 126),(R Z5337 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6378,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3321,(R Z7753 u119 119),Z3321,Z3321⟩⟩,⟨⟨Z687,(R Z4919 u84 84),Z687,Z687⟩,⟨(R u100 Z1853 100),(R Z5485 u91 91),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z6791 u80 80),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3783,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z985,(R (R Z5096 u84 84) u91 91),Z985,Z985⟩,⟨(R u71 Z2012 71),Z5780,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2735,Z7058,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z302 7),Z4226,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 Z1244 57),(R Z5232 u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2207,Z6010,Z2207,Z2207⟩,⟨(R u121 Z2957 121),Z7528,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z485,Z4594,Z485,Z485⟩,⟨(R u65 Z1700 65),Z5384,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2345 u125 125),Z6462,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3372⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z4957 u91 91),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u100 Z1869 100),(R Z5540 u93 93),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u121 Z2551 121),Z6829,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u93 93),(R Z5151 u84 84),(R (R (R Z1073 u69 69) u87 87) u93 93),(R (R (R Z1073 u69 69) u87 87) u93 93)⟩,⟨(R u100 Z2062 100),Z5805,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u126 Z2809 126),Z7225,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4291,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1325,Z5279,Z1325,Z1325⟩,⟨Z2236,Z6118,Z2236,Z2236⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7593,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u76 Z586 76),Z4651,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u100 Z1749 100),Z5404,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2408,Z6562,Z2408,Z2408⟩,Z3425⟩,⟨⟨Z864,Z5017,Z864,Z864⟩,⟨Z1914,(R Z5570 u93 93),Z1914,Z1914⟩,⟨Z2607,Z6895,Z2607,Z2607⟩,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3866,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,(R Z5173 u84 84),Z1108,Z1108⟩,⟨(R u121 Z2112 121),Z5835,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2850 u63 63),Z7339,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z387,(R Z4358 u91 91),Z387,Z387⟩,⟨Z1403,Z5305,Z1403,Z1403⟩,⟨(R u100 Z2270 100),(R Z6298 u80 80),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R Z3123 u128 128),Z7646,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),Z4699,(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1791,(R Z5462 u91 91),Z1791,Z1791⟩,⟨Z2454,Z6682,Z2454,Z2454⟩,Z3472⟩,⟨⟨(R Z911 u84 84),Z5042,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1952,Z5723,Z1952,Z1952⟩,⟨(R Z2660 u119 119),(R Z6936 u80 80),(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3741,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z973,(R Z5078 u84 84),Z973,Z973⟩,⟨(R u7 Z1981 7),Z5762,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2693,Z6986,Z2693,Z2693⟩⟩,⟨⟨Z287,(R Z4167 u84 84),Z287,Z287⟩,⟨Z1195,Z5205,Z1195,Z1195⟩,⟨Z2177,Z5958,Z2177,Z2177⟩,⟨(R u57 Z2939 57),Z7497,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z467 76),Z4553,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u96 (R u95 Z1637 95) 96),Z5366,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6398 u119 119),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3327,(R Z7768 u119 119),Z3327,Z3327⟩⟩,⟨⟨(R Z700 u80 80),Z4935,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u100 Z1857 100),(R Z5490 u91 91),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u57 Z2512 57),Z6798,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3792,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z989,(R (R Z5100 u84 84) u91 91),Z989,Z989⟩,⟨(R Z2024 u119 119),Z5786,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7072 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z309 7),Z4239,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1270 121),Z5264,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2217,Z6030,Z2217,Z2217⟩,⟨(R (R u121 Z2964 121) u125 125),Z7564,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z506,Z4614,Z506,Z506⟩,⟨Z1706,Z5390,Z1706,Z1706⟩,⟨(R u126 Z2380 126),(R Z6490 u119 119),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3380⟩,⟨⟨(R u1 Z817 1),(R Z4963 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,(R Z5548 u93 93),Z1893,Z1893⟩,⟨Z2570,Z6876,Z2570,Z2570⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,(R Z5155 u84 84),Z1077,Z1077⟩,⟨Z2070,Z5812,Z2070,Z2070⟩,⟨(R u126 Z2816 126),(R Z7297 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4302,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1339,Z5286,Z1339,Z1339⟩,⟨Z2240,(R Z6174 u80 80),Z2240,Z2240⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7605,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4659,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u100 Z1753 100),Z5409,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2426 u63 63),Z6614,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3441⟩,⟨⟨Z877,Z5022,Z877,Z877⟩,⟨(R Z1922 u69 69),(R Z5579 u93 93),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2612,Z6899,Z2612,Z2612⟩,Z3661⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3955,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1118,(R Z5178 u84 84),Z1118,Z1118⟩,⟨(R u121 Z2121 121),Z5841,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2884,(R Z7398 u80 80),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z415 65),(R Z4391 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u76 Z1436 76),(R (R Z5313 u91 91) u93 93),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u76 Z2275 76),(R Z6318 u80 80),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u126 Z3207 126),Z7675,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),Z4714,(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R u100 Z1797 100),(R Z5469 u91 91),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2463,(R Z6698 u119 119),Z2463,Z2463⟩,Z3501⟩,⟨⟨Z915,Z5048,Z915,Z915⟩,⟨Z1956,Z5733,Z1956,Z1956⟩,⟨(R Z2664 u119 119),Z6947,(R Z2664 u119 119),(R Z2664 u119 119)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z977,(R Z5082 u84 84),Z977,Z977⟩,⟨(R u7 Z1990 7),Z5769,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u100 Z2698 100),Z6996,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨Z291,(R Z4179 u84 84),Z291,Z291⟩,⟨(R u96 Z1222 96),(R Z5213 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2186,Z5974,Z2186,Z2186⟩,⟨(R u57 Z2946 57),Z7507,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z476,Z4563,Z476,Z476⟩,⟨(R u1 Z1663 1),Z5371,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2323,Z6418,Z2323,Z2323⟩,⟨Z3339,(R Z7842 u119 119),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z707 7),Z4944,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1861 100),(R Z5496 u91 91),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u121 Z2535 121),(R Z6805 u119 119),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3805,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R (R Z5109 u84 84) u93 93),Z1023,Z1023⟩,⟨Z2050,Z5794,Z2050,Z2050⟩,⟨(R (R Z2767 u119 119) u125 125),Z7097,(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4255 u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5269,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2224,Z6050,Z2224,Z2224⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7576,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z523 76),Z4627,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1734 u36 36),Z5394,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u126 Z2388 126),Z6514,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3388⟩,⟨⟨(R u65 Z845 65),(R Z4977 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1899,(R Z5556 u93 93),Z1899,Z1899⟩,⟨(R Z2584 u58 58),(R Z6886 u80 80),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5163 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u100 Z2074 100),Z5820,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2829,Z7308,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z344 7),Z4307,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1363 u31 31),Z5293,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2245,Z6214,Z2245,Z2245⟩,⟨(R u64 Z3089 64),Z7625,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4666,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1757,Z5415,Z1757,Z1757⟩,⟨(R u127 Z2430 127),Z6634,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3452⟩,⟨⟨Z887,Z5030,Z887,Z887⟩,⟨Z1928,Z5708,Z1928,Z1928⟩,⟨Z2620,Z6920,Z2620,Z2620⟩,Z3674⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4111,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1124,(R Z5185 u84 84),Z1124,Z1124⟩,⟨(R u121 Z2128 121),Z5847,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2888,(R Z7411 u80 80),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z424 65),(R Z4407 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5321 u91 91),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u100 Z2279 100),(R Z6338 u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u127 (R u95 Z3256 95) 127),(R Z7717 u119 119),(R u127 (R u95 Z3256 95) 127),(R u127 (R u95 Z3256 95) 127)⟩⟩,⟨⟨Z657,(R Z4904 u84 84),Z657,Z657⟩,⟨(R u100 Z1845 100),(R Z5474 u91 91),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u64 Z2473 64),Z6717,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3509⟩,⟨⟨Z924,Z5054,Z924,Z924⟩,⟨Z1963,Z5740,Z1963,Z1963⟩,⟨Z2668,Z6954,Z2668,Z2668⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z981,(R (R (R Z5088 u84 84) u91 91) u93 93),Z981,Z981⟩,⟨(R u7 Z1996 7),Z5774,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u100 Z2706 100),Z7025,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4199 u93 93),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5219 u91 91),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2194,Z5990,Z2194,Z2194⟩,⟨(R u121 Z2951 121),Z7517,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z480 76),Z4578,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u65 Z1692 65),Z5378,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2334,Z6434,Z2334,Z2334⟩,Z3353⟩,⟨⟨(R u7 Z720 7),Z4949,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1865 100),(R Z5503 u91 91),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u121 Z2544 121),Z6810,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,(R Z5145 u84 84),Z1046,Z1046⟩,⟨(R u100 Z2057 100),Z5799,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u126 Z2800 126),Z7202,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4283,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5273,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2232,Z6082,Z2232,Z2232⟩,⟨(R u57 Z3022 57),Z7589,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z576 76),Z4639,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u100 Z1741 100),Z5399,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u126 Z2394 126),Z6538,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3417⟩,⟨⟨(R u65 Z853 65),Z5013,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1905,(R Z5564 u93 93),Z1905,Z1905⟩,⟨Z2596,Z6890,Z2596,Z2596⟩,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3861,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5168 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2083,Z5826,Z2083,Z2083⟩,⟨Z2838,Z7324,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z366 71),(R Z4347 u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1367 u31 31),Z5300,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R (R Z2266 u12 12) u36 36),Z6238,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R Z3118 u128 128),(R Z7632 u119 119),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z615,Z4683,Z615,Z615⟩,⟨(R Z1787 u36 36),(R (R Z5428 u91 91) u93 93),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2439 127),Z6654,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3458⟩,⟨⟨Z907,Z5037,Z907,Z907⟩,⟨(R (R Z1948 u46 46) u54 54),Z5715,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2637,Z6926,Z2637,Z2637⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4126 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1128,(R Z5193 u91 91),Z1128,Z1128⟩,⟨Z2145,Z5855,Z2145,Z2145⟩,⟨Z2916,(R Z7428 u80 80),Z2916,Z2916⟩⟩,⟨⟨(R u65 Z431 65),(R Z4415 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z5325 u91 91),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u76 Z2284 76),Z6358,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7742,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4914 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u100 Z1849 100),(R Z5478 u91 91),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2485,Z6746,Z2485,Z2485⟩,Z3519⟩,⟨⟨Z940,(R Z5064 u84 84),Z940,Z940⟩,⟨Z1969,Z5747,Z1969,Z1969⟩,⟨Z2675,Z6959,Z2675,Z2675⟩,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z5069 u84 84),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1975,Z5757,Z1975,Z1975⟩,⟨(R Z2689 u36 36),Z6972,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨Z270,(R Z4162 u84 84),Z270,Z270⟩,⟨(R u7 Z1145 7),Z5201,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5866,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z2928 u119 119) u128 128),Z7491,(R (R Z2928 u119 119) u128 128),(R (R Z2928 u119 119) u128 128)⟩⟩,⟨⟨(R Z461 u12 12),Z4543,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u126 Z1546 126),(R Z5338 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2295,Z6382,Z2295,Z2295⟩,⟨Z3323,Z7754,Z3323,Z3323⟩⟩,⟨⟨Z695,Z4930,Z695,Z695⟩,⟨(R u100 Z1854 100),(R Z5486 u91 91),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2506 u80 80) u128 128),Z6793,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3784,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z986,(R (R Z5097 u84 84) u91 91),Z986,Z986⟩,⟨(R u71 Z2016 71),Z5781,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7060,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z305 7),Z4227,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1245 57),(R Z5233 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2209,Z6014,Z2209,Z2209⟩,⟨(R u121 Z2961 121),Z7529,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z486,Z4603,Z486,Z486⟩,⟨(R u65 Z1701 65),Z5386,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2346 u125 125),Z6466,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3373⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R Z4959 u91 91),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨(R u100 Z1870 100),(R Z5542 u93 93),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2556,Z6837,Z2556,Z2556⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1074 u69 69) u93 93),(R Z5152 u84 84),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨(R u100 Z2067 100),Z5808,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 Z2812 126),Z7246,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4295,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1328,Z5282,Z1328,Z1328⟩,⟨Z2237,Z6126,Z2237,Z2237⟩,⟨(R u121 Z3046 121),Z7594,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z587 76),Z4654,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u100 Z1750 100),Z5405,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2422 u63 63),(R Z6566 u119 119),(R Z2422 u63 63),(R Z2422 u63 63)⟩,Z3427⟩,⟨⟨Z873,Z5018,Z873,Z873⟩,⟨(R Z1919 u69 69),(R Z5574 u93 93),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2608,Z6896,Z2608,Z2608⟩,Z3647⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨Z1109,(R Z5174 u84 84),Z1109,Z1109⟩,⟨(R u121 Z2115 121),Z5838,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2851 u63 63),Z7360,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4362 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1409,Z5307,Z1409,Z1409⟩,⟨Z2271,(R Z6302 u80 80),Z2271,Z2271⟩,⟨(R u126 Z3204 126),Z7650,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4702,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u100 Z1793 100),(R Z5464 u91 91),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2459,(R Z6686 u119 119),Z2459,Z2459⟩,Z3475⟩,⟨⟨(R Z912 u84 84),Z5043,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1953,Z5729,Z1953,Z1953⟩,⟨(R Z2661 u119 119),(R Z6938 u80 80),(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3750,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z974,(R Z5079 u84 84),Z974,Z974⟩,⟨(R u7 Z1984 7),Z5765,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2694,Z6988,Z2694,Z2694⟩⟩,⟨⟨Z288,(R Z4170 u84 84),Z288,Z288⟩,⟨(R Z1203 u32 32),Z5206,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2180,Z5962,Z2180,Z2180⟩,⟨(R u57 Z2940 57),Z7499,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z469 76),Z4554,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u96 Z1643 96),Z5367,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6402,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3328,Z7821,Z3328,Z3328⟩⟩,⟨⟨(R Z701 u80 80),(R Z4937 u91 91),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u100 Z1858 100),(R Z5491 u91 91),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u57 Z2518 57),Z6799,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3547⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3799,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z990,(R (R Z5105 u84 84) u93 93),Z990,Z990⟩,⟨Z2030,Z5789,Z2030,Z2030⟩,⟨Z2755,(R Z7074 u80 80),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z310 7),Z4243,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1271 121),Z5265,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2220,Z6038,Z2220,Z2220⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7568,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4615,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1712,Z5391,Z1712,Z1712⟩,⟨(R u126 Z2382 126),Z6502,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3382⟩,⟨⟨(R u1 Z823 1),(R Z4964 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1894,(R Z5549 u93 93),Z1894,Z1894⟩,⟨Z2576,Z6881,Z2576,Z2576⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3839,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,(R Z5158 u84 84),Z1079,Z1079⟩,⟨Z2071,Z5814,Z2071,Z2071⟩,⟨(R u126 Z2818 126),(R Z7299 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4303,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1340,Z5289,Z1340,Z1340⟩,⟨Z2241,Z6178,Z2241,Z2241⟩,⟨(R u121 Z3058 121),Z7612,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4661,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u100 Z1754 100),Z5410,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2427 u63 63),Z6618,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3443⟩,⟨⟨Z878,Z5023,Z878,Z878⟩,⟨(R Z1923 u69 69),(R Z5581 u93 93),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2613,(R Z6900 u119 119),Z2613,Z2613⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4067 u93 93),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1119,(R Z5180 u84 84),Z1119,Z1119⟩,⟨(R u121 Z2123 121),Z5843,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2885,(R Z7399 u80 80),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z418 65),(R Z4394 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z5317 u91 91),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R u100 Z2276 100),(R Z6322 u80 80),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u126 Z3208 126),Z7676,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z652,Z4715,Z652,Z652⟩,⟨(R u100 Z1799 100),(R Z5470 u91 91),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u64 Z2464 64),Z6702,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3503⟩,⟨⟨(R Z916 u84 84),Z5049,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1957,Z5734,Z1957,Z1957⟩,⟨(R Z2665 u119 119),Z6949,(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3757,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z978,(R Z5083 u84 84),Z978,Z978⟩,⟨(R u7 Z1992 7),Z5770,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u100 Z2700 100),Z6999,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z292,(R Z4182 u84 84),Z292,Z292⟩,⟨(R u96 Z1223 96),(R Z5214 u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2187,Z5978,Z2187,Z2187⟩,⟨(R u57 Z2947 57),Z7508,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z477 76),Z4567,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u1 Z1666 1),Z5373,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2325,Z6422,Z2325,Z2325⟩,⟨Z3341,Z7844,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z710 7),Z4945,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1862 100),(R Z5497 u91 91),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u121 Z2538 121),Z6806,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3806,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,(R (R Z5112 u84 84) u93 93),Z1032,Z1032⟩,⟨(R Z2052 u36 36),Z5796,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z2769 u119 119) u125 125),Z7135,(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4259 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5270,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2226,Z6058,Z2226,Z2226⟩,⟨Z3018,Z7578,Z3018,Z3018⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4631,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1735 u36 36),Z5395,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u126 Z2390 126),Z6518,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3390⟩,⟨⟨(R u65 Z847 65),Z5009,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1900,(R Z5557 u93 93),Z1900,Z1900⟩,⟨(R (R Z2585 u54 54) u58 58),Z6887,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3858,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1099 u54 54),(R Z5165 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u100 Z2075 100),Z5821,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2831,Z7318,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4315 u91 91) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1364 u31 31),Z5294,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2248,Z6218,Z2248,Z2248⟩,⟨(R u64 Z3090 64),Z7627,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4667,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1758,(R (R Z5421 u91 91) u93 93),Z1758,Z1758⟩,⟨(R u127 Z2433 127),Z6638,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3454⟩,⟨⟨Z895,Z5033,Z895,Z895⟩,⟨Z1931,Z5710,Z1931,Z1931⟩,⟨Z2623,Z6921,Z2623,Z2623⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4114,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1125,(R Z5187 u84 84),Z1125,Z1125⟩,⟨Z2131,Z5848,Z2131,Z2131⟩,⟨(R u64 Z2895 64),(R Z7413 u80 80),(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4410 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5322 u91 91),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u76 Z2281 76),(R Z6342 u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),Z7723,(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨Z663,(R Z4905 u84 84),Z663,Z663⟩,⟨(R u100 Z1846 100),(R Z5475 u91 91),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u64 Z2474 64),Z6718,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3512⟩,⟨⟨Z926,(R (R Z5058 u84 84) u91 91),Z926,Z926⟩,⟨Z1965,Z5741,Z1965,Z1965⟩,⟨Z2670,Z6955,Z2670,Z2670⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z982,(R (R Z5092 u84 84) u91 91),Z982,Z982⟩,⟨(R u7 Z1997 7),Z5776,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u100 Z2709 100),Z7032,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R Z296 u69 69),Z4211,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1235,(R Z5220 u91 91),Z1235,Z1235⟩,⟨Z2196,Z5998,Z2196,Z2196⟩,⟨(R u121 Z2952 121),Z7518,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4579,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u65 Z1694 65),Z5379,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2336,Z6442,Z2336,Z2336⟩,Z3355⟩,⟨⟨(R u7 Z723 7),Z4950,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1866 100),(R Z5504 u91 91),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u121 Z2547 121),Z6813,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3821,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1056,(R Z5146 u84 84),Z1056,Z1056⟩,⟨Z2058,Z5800,Z2058,Z2058⟩,⟨(R u126 Z2803 126),Z7205,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87),Z4286,(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87),(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87)⟩,⟨Z1316,Z5274,Z1316,Z1316⟩,⟨Z2233,Z6094,Z2233,Z2233⟩,⟨(R u57 Z3032 57),Z7590,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z580 76),Z4642,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1743,Z5400,Z1743,Z1743⟩,⟨Z2396,Z6542,Z2396,Z2396⟩,Z3420⟩,⟨⟨(R u65 Z854 65),Z5014,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1908,(R Z5566 u93 93),Z1908,Z1908⟩,⟨Z2599,Z6891,Z2599,Z2599⟩,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3862,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,(R Z5169 u84 84),Z1103,Z1103⟩,⟨(R u57 Z2086 57),Z5830,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2846 u63 63),Z7330,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4353 u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1394,Z5301,Z1394,Z1394⟩,⟨(R (R Z2267 u12 12) u36 36),Z6262,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R Z3119 u128 128),Z7637,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z620,Z4686,Z620,Z620⟩,⟨(R Z1788 u36 36),(R (R Z5429 u91 91) u93 93),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2441 127),Z6666,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3469⟩,⟨⟨Z908,Z5038,Z908,Z908⟩,⟨(R (R Z1949 u46 46) u54 54),Z5718,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2642,Z6928,Z2642,Z2642⟩,Z3690⟩⟩,⟨⟨⟨Z247,(R Z4127 u84 84),Z247,Z247⟩,⟨(R u7 Z1132 7),(R Z5194 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2151,Z5857,Z2151,Z2151⟩,⟨Z2917,(R Z7434 u80 80),Z2917,Z2917⟩⟩,⟨⟨Z436,Z4526,Z436,Z436⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5333 u93 93),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u100 Z2285 100),Z6362,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3317,Z7743,Z3317,Z3317⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4915 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u100 Z1850 100),(R Z5479 u91 91),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R Z2501 u128 128),Z6762,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3521⟩,⟨⟨Z943,(R Z5065 u84 84),Z943,Z943⟩,⟨Z1971,Z5748,Z1971,Z1971⟩,⟨Z2677,Z6961,Z2677,Z2677⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3738,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z971,(R Z5070 u84 84),Z971,Z971⟩,⟨Z1976,Z5758,Z1976,Z1976⟩,⟨(R Z2690 u36 36),Z6976,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨Z285,(R Z4163 u84 84),Z285,Z285⟩,⟨(R u7 Z1148 7),Z5202,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2166,Z5869,Z2166,Z2166⟩,⟨(R (R Z2929 u119 119) u128 128),Z7493,(R (R Z2929 u119 119) u128 128),(R (R Z2929 u119 119) u128 128)⟩⟩,⟨⟨(R Z462 u12 12),Z4546,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u96 (R u95 Z1633 95) 96),Z5363,(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2310,Z6386,Z2310,Z2310⟩,⟨Z3324,Z7764,Z3324,Z3324⟩⟩,⟨⟨Z696,Z4931,Z696,Z696⟩,⟨(R u100 Z1855 100),(R Z5488 u91 91),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2507,Z6795,Z2507,Z2507⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3786,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z987,(R (R Z5098 u84 84) u91 91),Z987,Z987⟩,⟨(R u71 Z2018 71),Z5783,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7062,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),Z4231,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1248 57),Z5260,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,Z6022,Z2210,Z2210⟩,⟨(R u121 Z2962 121),(R Z7530 u119 119),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z491,Z4607,Z491,Z491⟩,⟨(R u65 Z1703 65),Z5387,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2347 u125 125),Z6478,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3375⟩,⟨⟨Z811,(R Z4960 u91 91),Z811,Z811⟩,⟨Z1871,(R Z5544 u93 93),Z1871,Z1871⟩,⟨Z2560,Z6846,Z2560,Z2560⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3833,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u93 93),(R Z5153 u84 84),(R (R (R Z1075 u69 69) u87 87) u93 93),(R (R (R Z1075 u69 69) u87 87) u93 93)⟩,⟨(R u100 Z2068 100),Z5809,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u126 Z2813 126),Z7255,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4298,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1336,Z5283,Z1336,Z1336⟩,⟨Z2238,Z6150,Z2238,Z2238⟩,⟨(R u121 Z3047 121),Z7595,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z588 76),Z4655,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u100 Z1751 100),Z5406,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2423,Z6602,Z2423,Z2423⟩,Z3428⟩,⟨⟨Z875,Z5019,Z875,Z875⟩,⟨(R Z1920 u69 69),(R Z5575 u93 93),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2610,Z6897,Z2610,Z2610⟩,Z3649⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3875,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1112,(R Z5175 u84 84),Z1112,Z1112⟩,⟨(R u121 Z2117 121),Z5839,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2878,Z7390,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z392 1),(R Z4379 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R u76 Z1432 76) 96),Z5308,(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨(R u76 Z2272 76),(R Z6306 u80 80),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u126 Z3205 126),Z7673,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),Z4703,(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R u100 Z1794 100),(R Z5466 u91 91),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2461,Z6690,Z2461,Z2461⟩,Z3491⟩,⟨⟨(R Z913 u84 84),Z5044,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1954,Z5730,Z1954,Z1954⟩,⟨(R Z2662 u119 119),(R Z6942 u80 80),(R Z2662 u119 119),(R Z2662 u119 119)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3753,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z975,(R Z5080 u84 84),Z975,Z975⟩,⟨(R u7 Z1986 7),Z5766,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u100 Z2695 100),Z6993,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z289,(R Z4171 u84 84),Z289,Z289⟩,⟨Z1205,(R Z5211 u91 91),Z1205,Z1205⟩,⟨Z2183,Z5966,Z2183,Z2183⟩,⟨(R u57 Z2941 57),Z7502,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4555,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5369,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6406,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3333,(R Z7822 u119 119),Z3333,Z3333⟩⟩,⟨⟨(R Z702 u80 80),Z4942,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u100 Z1859 100),(R Z5492 u91 91),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u57 Z2521 57),Z6801,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3550⟩⟩,⟨⟨⟨Z35,Z3801,Z35,Z35⟩,⟨Z992,(R (R Z5107 u84 84) u93 93),Z992,Z992⟩,⟨Z2038,Z5790,Z2038,Z2038⟩,⟨Z2764,(R Z7078 u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z314 7),Z4246,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1282 u91 91) u93 93),Z5266,(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2222,(R Z6042 u80 80),Z2222,Z2222⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7572,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4622,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1729,Z5392,Z1729,Z1729⟩,⟨(R u126 Z2384 126),Z6506,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3385⟩,⟨⟨(R u65 Z840 65),(R Z4973 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1897,(R Z5552 u93 93),Z1897,Z1897⟩,⟨(R (R Z2581 u54 54) u58 58),Z6884,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3840,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,(R Z5159 u84 84),Z1082,Z1082⟩,⟨Z2072,Z5817,Z2072,Z2072⟩,⟨Z2821,(R Z7303 u80 80),Z2821,Z2821⟩⟩,⟨⟨(R u7 Z342 7),Z4305,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1349,Z5290,Z1349,Z1349⟩,⟨Z2242,Z6190,Z2242,Z2242⟩,⟨Z3071,Z7621,Z3071,Z3071⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4662,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1755,Z5412,Z1755,Z1755⟩,⟨Z2428,Z6622,Z2428,Z2428⟩,Z3445⟩,⟨⟨Z879,Z5026,Z879,Z879⟩,⟨Z1924,(R Z5582 u93 93),Z1924,Z1924⟩,⟨Z2616,Z6901,Z2616,Z2616⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4094,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1121,(R Z5181 u84 84),Z1121,Z1121⟩,⟨(R u121 Z2125 121),Z5844,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 Z2886 64),(R Z7401 u80 80),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4399 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1464,(R Z5318 u91 91),Z1464,Z1464⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z6330 u80 80),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u126 Z3209 126),Z7683,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z653,Z4722,Z653,Z653⟩,⟨Z1805,(R Z5471 u91 91),Z1805,Z1805⟩,⟨(R u64 Z2471 64),(R Z6710 u119 119),(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3505⟩,⟨⟨Z917,Z5051,Z917,Z917⟩,⟨Z1959,Z5735,Z1959,Z1959⟩,⟨Z2666,Z6952,Z2666,Z2666⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z979,(R Z5085 u84 84),Z979,Z979⟩,⟨(R u7 Z1993 7),Z5771,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2703,Z7023,Z2703,Z2703⟩⟩,⟨⟨Z293,(R Z4183 u84 84),Z293,Z293⟩,⟨Z1224,(R Z5215 u91 91),Z1224,Z1224⟩,⟨Z2188,Z5982,Z2188,Z2188⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7509,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z478 76),Z4571,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u1 Z1672 1),Z5375,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2330,Z6426,Z2330,Z2330⟩,⟨Z3351,(R Z7845 u119 119),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z714 7),Z4946,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1863 100),(R Z5500 u91 91),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u121 Z2541 121),Z6807,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3808,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1034,(R (R Z5113 u84 84) u93 93),Z1034,Z1034⟩,⟨(R Z2053 u36 36),Z5797,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z2770 u125 125),Z7158,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4271,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1312 u58 58),Z5271,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2228,Z6062,Z2228,Z2228⟩,⟨(R u57 Z3020 57),Z7580,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z574 76),Z4635,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1738 u36 36),Z5397,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u126 Z2391 126),Z6526,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3413⟩,⟨⟨(R u65 Z849 65),Z5010,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,(R Z5560 u93 93),Z1902,Z1902⟩,⟨(R (R Z2586 u54 54) u58 58),Z6888,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3859,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5166 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2076,Z5823,Z2076,Z2076⟩,⟨Z2832,Z7320,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z363 71),(R Z4342 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1365,Z5295,Z1365,Z1365⟩,⟨Z2254,Z6226,Z2254,Z2254⟩,⟨(R Z3095 u58 58),Z7628,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z599,Z4675,Z599,Z599⟩,⟨Z1763,(R (R Z5423 u91 91) u93 93),Z1763,Z1763⟩,⟨(R u127 Z2435 127),Z6646,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3455⟩,⟨⟨Z897,Z5034,Z897,Z897⟩,⟨Z1937,Z5711,Z1937,Z1937⟩,⟨Z2632,Z6922,Z2632,Z2632⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4115,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1126,(R Z5188 u84 84),Z1126,Z1126⟩,⟨Z2136,Z5850,Z2136,Z2136⟩,⟨Z2897,(R Z7418 u80 80),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z428 65),(R Z4411 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5323 u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u100 Z2282 100),Z6350,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7728,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4906 u84 84) u91 91),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u100 Z1847 100),(R Z5476 u91 91),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2481,Z6725,Z2481,Z2481⟩,Z3515⟩,⟨⟨Z935,(R (R Z5059 u84 84) u93 93),Z935,Z935⟩,⟨Z1966,Z5744,Z1966,Z1966⟩,⟨Z2671,Z6957,Z2671,Z2671⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z983,(R (R Z5093 u84 84) u91 91),Z983,Z983⟩,⟨(R u71 Z2007 71),Z5777,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2714 u84 84),(R Z7053 u80 80),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R Z297 u69 69),Z4215,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u57 Z1239 57),(R Z5225 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,Z6002,Z2198,Z2198⟩,⟨(R u121 Z2955 121),Z7520,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z482 76),Z4582,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u65 Z1695 65),Z5380,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2342 u125 125),(R Z6446 u119 119),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3357⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R Z4952 u91 91) u93 93),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u100 Z1867 100),(R Z5506 u91 91),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u121 Z2548 121),Z6816,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R Z5148 u84 84),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨Z2059,Z5802,Z2059,Z2059⟩,⟨(R u126 Z2806 126),Z7213,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z334,Z4287,Z334,Z334⟩,⟨Z1317,Z5275,Z1317,Z1317⟩,⟨Z2234,(R Z6098 u119 119),Z2234,Z2234⟩,⟨(R u57 Z3033 57),Z7591,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z581 76),Z4643,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1744,Z5401,Z1744,Z1744⟩,⟨Z2401,Z6550,Z2401,Z2401⟩,Z3422⟩,⟨⟨(R u65 Z856 65),Z5015,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1909,(R Z5568 u93 93),Z1909,Z1909⟩,⟨Z2602,Z6893,Z2602,Z2602⟩,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3863,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,(R Z5170 u84 84),Z1105,Z1105⟩,⟨(R u57 Z2089 57),Z5832,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2848,Z7332,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z370 71),(R Z4354 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1396,Z5303,Z1396,Z1396⟩,⟨(R (R Z2268 u12 12) u36 36),Z6286,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R Z3120 u128 128),Z7639,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z621,Z4687,Z621,Z621⟩,⟨(R Z1789 u36 36),(R Z5457 u91 91),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2444 127),Z6674,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3470⟩,⟨⟨Z909,Z5039,Z909,Z909⟩,⟨(R (R Z1950 u46 46) u54 54),Z5719,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2647,Z6930,Z2647,Z2647⟩,Z3691⟩⟩,⟨⟨⟨Z267,(R (R Z4131 u84 84) u91 91),Z267,Z267⟩,⟨(R u7 Z1135 7),Z5198,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5858,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2923,(R Z7451 u80 80),Z2923,Z2923⟩⟩,⟨⟨Z440,Z4531,Z440,Z440⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z5334 u93 93),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6370,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨Z3318,Z7744,Z3318,Z3318⟩⟩,⟨⟨Z683,(R Z4916 u84 84),Z683,Z683⟩,⟨(R u100 Z1851 100),(R Z5481 u91 91),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6767,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3527⟩,⟨⟨(R (R (R Z964 u84 84) u87 87) u91 91),(R Z5066 u84 84),(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨Z1972,Z5750,Z1972,Z1972⟩,⟨Z2679,Z6964,Z2679,Z2679⟩,Z3732⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38721 ok38721)
