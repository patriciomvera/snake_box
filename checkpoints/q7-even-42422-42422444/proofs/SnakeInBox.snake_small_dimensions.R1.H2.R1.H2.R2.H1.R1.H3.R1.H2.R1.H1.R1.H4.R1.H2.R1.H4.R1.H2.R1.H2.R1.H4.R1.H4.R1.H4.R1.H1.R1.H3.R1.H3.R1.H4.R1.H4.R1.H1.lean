import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s35470 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539277) (lf 7969876233336327274528) (lf 90117)) (node (lf 3825524745) (lf 1116991671687970868) (lf 3825524745) (lf 3825524745)) (node (lf 1908935) (lf 1080987064327864416) (lf 1908935) (lf 1908935)) (node (lf 7047274597) (lf 6051207673089068548108) (lf 7047274597) (lf 7047274597))) (node (node (lf 112161730035853) (lf 918828887084204043) (lf 8191183122324250886182) (lf 112161730035853)) (node (lf 1450155) (lf 963870384271835190) (lf 1450155) (lf 1450155)) (node (lf 5704933395) (lf 1130494776001740822) (lf 5704933395) (lf 5704933395)) (node (lf 16175145137) (lf 6493929535256949604372) (lf 16175145137) (lf 16175145137))) (node (node (lf 14564139159) (lf 136347898544139) (lf 8781541988576371720240) (lf 14564139159)) (node (lf 105015777091751) (lf 1035940071326974016) (lf 105015777091751) (lf 105015777091751)) (node (lf 136904298930391) (lf 1130522265135022122) (lf 136904298930391) (lf 136904298930391)) (node (lf 1126034063100707004) (lf 7453205264187376533526) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 6375612447) (lf 810742499382820908) (lf 8781695136252470034526) (lf 6375612447)) (node (lf 11732696719620923899934) (lf 1080976069211586636) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 53332690018337) (lf 6272640657369000624136) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293473) (lf 6051252716781923729434) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1597587) (lf 3162463) (lf 8781397866791225835556) (lf 1597587)) (node (lf 10920940896786848186376) (lf 981883683269722164) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 58829174317131) (lf 1080990362862747750) (lf 58829174317131) (lf 58829174317131)) (node (lf 16712081641) (lf 7969687071156861091852) (lf 16712081641) (lf 16712081641))) (node (node (lf 1812111379) (lf 1080963973643681803) (lf 8191264187117543702566) (lf 1812111379)) (node (lf 62126769446957) (lf 9150666024534118629430) (lf 62126769446957) (lf 62126769446957)) (node (lf 46734814781461) (lf 1130511268944838682) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056371) (lf 7010501419716539875348) (lf 2056371) (lf 2056371))) (node (node (lf 972878685320413320) (lf 9150404801462079504412) (lf 8560172056890246201400) (lf 972878685320413320)) (node (lf 3825655861) (lf 1026938369496236096) (lf 3825655861) (lf 3825655861)) (node (lf 52232909840411) (lf 1130511271360757822) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195139) (lf 7969741119849947774998) (lf 3195139) (lf 3195139))) (node (node (lf 15033704604) (lf 1080958476085624876) (lf 15033704604) (lf 15033704604)) (node (lf 13624713411) (lf 1026937271729553492) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 7010555456314998652936) (lf 15504023779) (lf 15504023779)) (node (lf 3440941) (lf 8781415875692177211418) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11074084997) (lf 3539303) (lf 8560118002699601379364) (lf 11074084997)) (node (lf 1053944578930204834) (lf 7527109351664846848054) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1679437) (lf 1130512367248523272) (lf 1679437) (lf 1679437)) (node (lf 16175177963) (lf 6789149493632830849036) (lf 16175177963) (lf 16175177963))) (node (node (lf 10182981059645553156100) (lf 8456241163) (lf 8781505956480817807402) (lf 10182981059645553156100)) (node (lf 12550856883) (lf 9150503897146556252218) (lf 12550856883) (lf 12550856883)) (node (lf 48934106587159) (lf 1130522264463933472) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986798679) (lf 8781442893991406600212) (lf 7986798679) (lf 7986798679))) (node (node (lf 119859250946194) (lf 1116978477548437532) (lf 8560181067388035842110) (lf 119859250946194)) (node (lf 34638576050203) (lf 1117015860944044096) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956382669815962) (lf 1130531063375659082) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260685) (lf 8191147084731138834454) (lf 3260685) (lf 3260685))) (node (node (lf 1351717) (lf 8412724198492798189612) (lf 1351717) (lf 1351717)) (node (lf 15369543875) (lf 9150593984532266614870) (lf 15369543875) (lf 15369543875)) (node (lf 1603338648727093284) (lf 8191210127429340741640) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3473719) (lf 7969903251635556663322) (lf 3473719) (lf 3473719)))) (node (node (node (lf 221195) (lf 3408249) (lf 6494019617145101828134) (lf 221195)) (node (lf 130303739125925) (lf 1026920777310011446) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854107422429315212) (lf 1130514566540247052) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438324303) (lf 7969822179145682452492) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10256777044238822162438) (lf 1080983764853276683) (lf 8781478938181588418608) (lf 10256777044238822162438)) (node (lf 103915996881045) (lf 1008908579568877626) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798001593970114710) (lf 1103486373450989606) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1121531563521933528) (lf 8781650059574266019860) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88521223348365) (lf 8412724189696705167388) (lf 8781695121958818873412) (lf 88521223348365)) (node (lf 12685107381) (lf 136347898544192) (lf 12685107381) (lf 12685107381)) (node (lf 69825498701911) (lf 7453178234893030866952) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293463) (lf 7969876227838769135638) (lf 3293463) (lf 3293463))) (node (node (lf 1026915284114751620) (lf 8264961099116549947444) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630687948871) (lf 8634112174264247173210) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608643271) (lf 5682263784414951669772) (lf 128108608643271) (lf 128108608643271)) (node (lf 3195205) (lf 7453250305681208459296) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286727) (lf 3490133) (lf 8781541979780278698016) (lf 286727)) (node (lf 3288637449) (lf 8265096207105371308084) (lf 3288637449) (lf 3288637449)) (node (lf 1777861) (lf 9150621013826612281444) (lf 1777861) (lf 1777861)) (node (lf 7584161893) (lf 7231799293808627335180) (lf 7584161893) (lf 7584161893))) (node (node (lf 647185) (lf 94566456066059) (lf 7305766428382346068006) (lf 647185)) (node (lf 1400999) (lf 981884782781349942) (lf 1400999) (lf 1400999)) (node (lf 6107586579) (lf 1103486372377247766) (lf 6107586579) (lf 6107586579)) (node (lf 679987) (lf 7453160227091591118868) (lf 679987) (lf 679987))) (node (node (lf 12416360585) (lf 8412490002516081475612) (lf 8781560002974881234992) (lf 12416360585)) (node (lf 105015642841239) (lf 112158642372672) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885015) (lf 1130504673351368752) (lf 16711885015) (lf 16711885015)) (node (lf 69826438225983) (lf 8781370837496880168982) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4228112407) (lf 8486322023603420708908) (lf 4228112407) (lf 4228112407)) (node (lf 35738356228145) (lf 8412679184486756958292) (lf 35738356228145) (lf 35738356228145)) (node (lf 123710025212065) (lf 7231871349203642138632) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260711) (lf 7969714100451206758426) (lf 3260711) (lf 3260711)))) (node (node (node (lf 872488965) (lf 3318163) (lf 6789194542823244169252) (lf 872488965)) (node (lf 10994520700901422022666) (lf 9150593965840568942644) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 99739700883462732043010058) (lf 1117021358905032810) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545429098570) (lf 7305631306099873546252) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10403094675) (lf 1026922976333217803) (lf 8560262118987189125158) (lf 10403094675)) (node (lf 11216124835161333661712) (lf 954865381221597242) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1531270608053633044) (lf 1130522264061280282) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 9224480056518695862450) (lf 8191093040436098662420) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85231410240267290920763402) (lf 8043618171436002656284) (lf 7969903268128231079992) (lf 85231410240267290920763402)) (node (lf 8120639543) (lf 1117010363385823296) (lf 8120639543) (lf 8120639543)) (node (lf 1558295504352788506) (lf 1130522266477199422) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3285391) (lf 7305676347593705472022) (lf 3285391) (lf 3285391))) (node (node (lf 2886000675) (lf 9150503889449974857772) (lf 2886000675) (lf 2886000675)) (node (lf 14161600707) (lf 1035944470984310868) (lf 14161600707) (lf 14161600707)) (node (lf 15772475619) (lf 8560081958509419560968) (lf 15772475619) (lf 15772475619)) (node (lf 3178801) (lf 8781442897289941483546) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221601413) (lf 3506539) (lf 8560145024297365651492) (lf 13221601413)) (node (lf 24741897609229) (lf 8264979114614571089974) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495237412451287052) (lf 1130534357481406472) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175177957) (lf 8191102043237306908684) (lf 16175177957) (lf 16175177957))) (node (node (lf 99516339626131) (lf 1080976068271767563) (lf 7969903260431649685546) (lf 99516339626131)) (node (lf 12550824083) (lf 954865384040333370) (lf 12550824083) (lf 12550824083)) (node (lf 47834326425623) (lf 1130496975964553252) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130775) (lf 7453340371076686266388) (lf 16712130775) (lf 16712130775))) (node (node (lf 15944730714125) (lf 7896161312436369653788) (lf 8560199081786545356862) (lf 15944730714125)) (node (lf 1414164371814563866) (lf 1080989262411497536) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832853149) (lf 1130534363252768862) (lf 14832853149) (lf 14832853149)) (node (lf 3244303) (lf 7453313350578433622038) (lf 3244303) (lf 3244303))) (node (node (lf 3557072901) (lf 8634112148975479734316) (lf 3557072901) (lf 3557072901)) (node (lf 15369609413) (lf 9150621006130030886998) (lf 15369609413) (lf 15369609413)) (node (lf 9003074085041039229124) (lf 7453376393276635529224) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3391803) (lf 8560262112390119358490) (lf 3391803) (lf 3391803)))) (node (node (node (lf 24740152582149) (lf 3416479) (lf 6789194543922755797030) (lf 24740152582149)) (node (lf 97318390243469) (lf 1116992771199598646) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 1130488178797658132) (lf 6375989319) (lf 6375989319)) (node (lf 132507192090855) (lf 7969849200743446724620) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14429642899) (lf 1080987063388209163) (lf 7969849220534656024624) (lf 14429642899)) (node (lf 9002857884217955877012) (lf 8634112156672061128762) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769431) (lf 1130514568285077542) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121530463204868280) (lf 7010456384819777716246) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 121506840682637) (lf 1008892086894460956) (lf 8560262136579375169606) (lf 121506840682637)) (node (lf 12685058205) (lf 8412724216084984234060) (lf 12685058205) (lf 12685058205)) (node (lf 105784551419033653416149022) (lf 7453205256490795139080) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244315) (lf 7969885235038023893014) (lf 3244315) (lf 3244315))) (node (node (lf 1368103) (lf 819754096684089396) (lf 1368103) (lf 1368103)) (node (lf 12027736550504854511622) (lf 1053962168028708954) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 135805324288199) (lf 6272559594774731063308) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211591) (lf 7453277327278972731424) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286739) (lf 3227993) (lf 8560262115688654241824) (lf 286739)) (node (lf 7046733833) (lf 8265105214304626065460) (lf 7046733833) (lf 7046733833)) (node (lf 15637979273) (lf 1053967665586847844) (lf 15637979273) (lf 15637979273)) (node (lf 136904835916005) (lf 8781325796003048243212) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1140957193) (lf 1026919677798285323) (lf 8781505954281794551846) (lf 1140957193)) (node (lf 1958055) (lf 8855464076158700388406) (lf 1958055) (lf 1958055)) (node (lf 14295916691) (lf 1130534358420930582) (lf 14295916691) (lf 14295916691)) (node (lf 2007267) (lf 7305604288900155785236) (lf 2007267) (lf 2007267))) (node (node (lf 14563942537) (lf 810733699129049116) (lf 8781695110963702595632) (lf 14563942537)) (node (lf 7010591510958326464662) (lf 1026937269984591936) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885013) (lf 1130522265537675312) (lf 16711885013) (lf 16711885013)) (node (lf 1040449) (lf 7453223278585886048278) (lf 1040449) (lf 1040449))) (node (node (lf 35736342749213) (lf 8633913990591875072044) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592289) (lf 8265123246295321624660) (lf 4362592289) (lf 4362592289)) (node (lf 123709890961569) (lf 8560036922513145774088) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522857) (lf 7969732114849716273178) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1409392645) (lf 3391845) (lf 7969786163542802956324) (lf 1409392645)) (node (lf 12550774955) (lf 8855473082258443518004) (lf 12550774955) (lf 12550774955)) (node (lf 120410282221763) (lf 1130485978969063432) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407546245323) (lf 6272631652368769122316) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14161207443) (lf 116553870213131) (lf 6789194546121779052586) (lf 14161207443)) (node (lf 3691421747) (lf 1026922976333267002) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 1130494776672829472) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007221) (lf 7453232284685629177876) (lf 2007221) (lf 2007221))) (node (node (lf 102814874558611) (lf 918820090991345692) (lf 8781695115361749106744) (lf 102814874558611)) (node (lf 8120705081) (lf 1035947767908483136) (lf 8120705081) (lf 8120705081)) (node (lf 121510733373595) (lf 1130514570298343492) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178761) (lf 8560054944608236683286) (lf 3178761) (lf 3178761))) (node (node (lf 11476967587) (lf 954857687458938924) (lf 11476967587) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 1080980467258097748) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442787) (lf 7305739390291907379208) (lf 15772442787) (lf 15772442787)) (node (lf 3391797) (lf 8560117997202043240474) (lf 3391797) (lf 3391797)))) (node (node (node (lf 73735) (lf 3309935) (lf 8560181053094384680996) (lf 73735)) (node (lf 1351106279510458380) (lf 8855274924974350483510) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 13758980237) (lf 1130488178260787212) (lf 13758980237) (lf 13758980237)) (node (lf 15906676909) (lf 7969759128750899150860) (lf 15906676909) (lf 15906676909))) (node (node (lf 12147925125) (lf 1053958868151468043) (lf 8781695107665167712298) (lf 12147925125)) (node (lf 1387139475112869908) (lf 8265123232001670463546) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122609976631495) (lf 1130512369127571492) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577650871) (lf 8191237155624174780436) (lf 16577650871) (lf 16577650871))) (node (node (lf 1279038238836817932) (lf 954848891365916700) (lf 8781623061066245931070) (lf 1279038238836817932)) (node (lf 103916399583387) (lf 1080990361923141696) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832804045) (lf 7969624018563054534664) (lf 14832804045) (lf 14832804045)) (node (lf 3178773) (lf 7305766419586253045782) (lf 3178773) (lf 3178773))) (node (node (lf 125905692565667) (lf 9150638997438796218412) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377247941) (lf 1080981566769725526) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041038983332) (lf 7969903241739952013320) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522875) (lf 7453223284083444187168) (lf 3522875) (lf 3522875)))) (node (node (node (lf 81000834017446539126980612) (lf 85766202163211) (lf 7969786164642314584102) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 918834387998048310) (lf 103915460010125) (lf 103915460010125)) (node (lf 1974477) (lf 1130500273425743892) (lf 1974477) (lf 1974477)) (node (lf 62129856913457) (lf 8560199054298754662412) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10805764245) (lf 125352782102539) (lf 7305793455477668479024) (lf 10805764245)) (node (lf 34638441930775) (lf 9150639005135377612858) (lf 34638441930775) (lf 34638441930775)) (node (lf 12691900407449987498068) (lf 1130534359494672422) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2056429) (lf 8559982887014198624278) (lf 2056429) (lf 2056429))) (node (node (lf 8117288054694580748428) (lf 9150638988642703196188) (lf 8781695123058330501190) (lf 8117288054694580748428)) (node (lf 35738356244535) (lf 8634103159368411021388) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195735) (lf 6493992579054663139336) (lf 123710025195735) (lf 123710025195735)) (node (lf 3440925) (lf 7969903249436533407766) (lf 3440925) (lf 3440925))) (node (node (lf 126456052375714) (lf 954862082686713908) (lf 126456052375714) (lf 126456052375714)) (node (lf 15503909063) (lf 8634103170363527299168) (lf 15503909063) (lf 15503909063)) (node (lf 9076870068535266394278) (lf 7231790286609372577804) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342663) (lf 7453313356075991760928) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 6789149506826970382372) (lf 1204357)) (node (lf 7046897673) (lf 963869284760207412) (lf 7046897673) (lf 7046897673)) (node (lf 15638143113) (lf 8855491124144743727206) (lf 15638143113) (lf 15638143113)) (node (lf 16712016103) (lf 6493947545257412608012) (lf 16712016103) (lf 16712016103))) (node (node (lf 3288473609) (lf 837769590141796359) (lf 7969885243834116915238) (lf 3288473609)) (node (lf 4362477613) (lf 1035927978309894198) (lf 4362477613) (lf 4362477613)) (node (lf 14698569923) (lf 1130496975293464602) (lf 14698569923) (lf 14698569923)) (node (lf 2023635) (lf 7305631310497920057364) (lf 2023635) (lf 2023635))) (node (node (lf 972865490509791368) (lf 810733703289798684) (lf 8191210153817619808312) (lf 972865490509791368)) (node (lf 9076653869361651826838) (lf 1117009263874179136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843417) (lf 1130507972423172152) (lf 1843417) (lf 1843417)) (node (lf 925793) (lf 7010510428015306260502) (lf 925793) (lf 925793))) (node (node (lf 10625756950164884652048) (lf 963864884029161516) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5033730115) (lf 9150593983432754987092) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 7453250292487068925960) (lf 1859683) (lf 1859683)) (node (lf 3260715) (lf 7231889373497756303386) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630683653) (lf 3539301) (lf 7010591500505180471332) (lf 4630683653)) (node (lf 129205167038635) (lf 9150666023434607001652) (lf 129205167038635) (lf 129205167038635)) (node (lf 128656552321218) (lf 1130496974085505032) (lf 128656552321218) (lf 128656552321218)) (node (lf 9224444023324234498218) (lf 7453223273088327909388) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 46732801187861) (lf 128649974513671) (lf 7453313361573549899818) (lf 46732801187861)) (node (lf 12282405043) (lf 1116994970222854202) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 1130507970812559392) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147479) (lf 7010555462912068419604) (lf 8121147479) (lf 8121147479))) (node (node (lf 102265051635858) (lf 1008892084880932892) (lf 8781532989073698357310) (lf 102265051635858)) (node (lf 16711622839) (lf 1026943867054456896) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675210) (lf 1130531063107223622) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326217) (lf 7231916392896497319958) (lf 3326217) (lf 3326217))) (node (node (lf 15235080355) (lf 963864886713696300) (lf 15235080355) (lf 15235080355)) (node (lf 11953868503918561476612) (lf 981902374967394390) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1603338648727339076) (lf 8560117987306438590472) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3522869) (lf 8191210137324945391642) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122313) (lf 3391859) (lf 8191327236412815376420) (lf 1122313)) (node (lf 103915728511147) (lf 954863182198341686) (lf 103915728511147) (lf 103915728511147)) (node (lf 14832738445) (lf 1130496974353940492) (lf 14832738445) (lf 14832738445)) (node (lf 62129856929895) (lf 7969786150348663422988) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7822230220957683957892) (lf 1035945568885194763) (lf 7453313364872084783152) (lf 7822230220957683957892)) (node (lf 103915996995749) (lf 981886981804605498) (lf 103915996995749) (lf 103915996995749)) (node (lf 8191327264458147414166) (lf 1130496976098770982) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872496543862660726840) (lf 8560199058696801173524) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 86322065875085) (lf 9150548916650155622428) (lf 8781541999571487998020) (lf 86322065875085)) (node (lf 9224227824150620029082) (lf 1117021358502264896) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 6493929528659879837704) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 8560145016600784257046) (lf 3162391) (lf 3162391))) (node (node (lf 125905692565637) (lf 1116987274044571692) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172895966150788) (lf 9150593986731289870426) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273252903) (lf 8560262102494514708488) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309887) (lf 6789149504627947126816) (lf 3309887) (lf 3309887)))) (node (node (node (lf 112711552966797) (lf 85770362912779) (lf 7231952430489609371686) (lf 112711552966797)) (node (lf 8707655931444491223180) (lf 954863185017077814) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 1130534358286712852) (lf 1728595) (lf 1728595)) (node (lf 16175194289) (lf 8781623033578455236620) (lf 16175194289) (lf 16175194289))) (node (node (lf 10805764233) (lf 1117021358502264843) (lf 7453376415266868084784) (lf 10805764233)) (node (lf 65425170161703) (lf 954875276826345536) (lf 65425170161703) (lf 65425170161703)) (node (lf 123709622509781) (lf 1130511270018580522) (lf 123709622509781) (lf 123709622509781)) (node (lf 2007229) (lf 6789122477532624715798) (lf 2007229) (lf 2007229))) (node (node (lf 8117414157133615890572) (lf 810742495222071340) (lf 8781695125257353756746) (lf 8117414157133615890572)) (node (lf 69823216705567) (lf 9150621000632472748108) (lf 69823216705567) (lf 69823216705567)) (node (lf 15034212566) (lf 7969732104954111623176) (lf 15034212566) (lf 15034212566)) (node (lf 3178785) (lf 8781623039076013375510) (lf 3178785) (lf 3178785))) (node (node (lf 7046750245) (lf 1026919677798383668) (lf 7046750245) (lf 7046750245)) (node (lf 14564253893) (lf 9150621011627589025888) (lf 14564253893) (lf 14564253893)) (node (lf 9076870067985174806694) (lf 8191020978444014092300) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375437) (lf 7453340377673756033056) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 155653) (lf 3375445) (lf 8781532972581023940640) (lf 155653)) (node (lf 7046897703) (lf 98964502741044) (lf 7046897703) (lf 7046897703)) (node (lf 1630345) (lf 1117015861346893920) (lf 1630345) (lf 1630345)) (node (lf 7584161895) (lf 6272568601973985820684) (lf 7584161895) (lf 7584161895))) (node (node (lf 918828892453707908) (lf 1026915279751708683) (lf 8560118003799113007142) (lf 918828892453707908)) (node (lf 1450151) (lf 8265123229802647207990) (lf 1450151) (lf 1450151)) (node (lf 6107619411) (lf 1130496975025029142) (lf 6107619411) (lf 6107619411)) (node (lf 1085498367919587504) (lf 7010438369321756573716) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10805747849) (lf 6641602571436743295004) (lf 7969903263730184568880) (lf 10805747849)) (node (lf 105015777091735) (lf 1053954470104891456) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272279) (lf 1130525563669954602) (lf 15101272279) (lf 15101272279)) (node (lf 8523735135) (lf 7969714098252183502870) (lf 8523735135) (lf 8523735135))) (node (node (lf 2080595991) (lf 6863008545114027376684) (lf 2080595991) (lf 2080595991)) (node (lf 11732696719070832541726) (lf 1117004866230616140) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 6510338081) (lf 6494001586253917896712) (lf 6510338081) (lf 6510338081)) (node (lf 3359011) (lf 7010483408616565243930) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1597603) (lf 3211615) (lf 7010528450110397169700) (lf 1597603)) (node (lf 1400875) (lf 8412724202890844700724) (lf 1400875) (lf 1400875)) (node (lf 58829979623499) (lf 1117019159881777254) (lf 58829979623499) (lf 58829979623499)) (node (lf 1117024664621465828) (lf 8191048000041778364428) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1812127763) (lf 100064014286859) (lf 8560199068592405823526) (lf 1812127763)) (node (lf 4362477585) (lf 1080963974583681078) (lf 4362477585) (lf 4362477585)) (node (lf 48933972254741) (lf 1130512368456482842) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859795) (lf 7305649324896429572116) (lf 1859795) (lf 1859795))) (node (node (lf 1269787) (lf 819740902544556060) (lf 8781532985775163473976) (lf 1269787)) (node (lf 66524279136309) (lf 1035945568885194816) (lf 66524279136309) (lf 66524279136309)) (node (lf 1558297154224275530) (lf 1130512370872401982) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227907) (lf 8191102048734865047574) (lf 3227907) (lf 3227907))) (node (node (lf 1335331) (lf 1116987273641459756) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 8634112170965712289876) (lf 14161584323) (lf 14161584323)) (node (lf 15772459235) (lf 7231916385199915925512) (lf 15772459235) (lf 15772459235)) (node (lf 3457325) (lf 7010555466210603302938) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221568645) (lf 3359083) (lf 8781478931584518651940) (lf 13221568645)) (node (lf 1417261) (lf 7822257256844736544822) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 1103492968507588616) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726117) (lf 7010510422517748121612) (lf 15906726117) (lf 15906726117))) (node (node (lf 10537312403) (lf 963882476215304203) (lf 7453367404769078444074) (lf 10537312403)) (node (lf 12282388643) (lf 918836587021303866) (lf 12282388643) (lf 12282388643)) (node (lf 52232775721031) (lf 1130525562998865952) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798647) (lf 7453313349478921994260) (lf 7986798647) (lf 7986798647))) (node (node (lf 1286173) (lf 85770363207708) (lf 8781541996272953114686) (lf 1286173)) (node (lf 32439015923739) (lf 123153758814272) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305051) (lf 1130534361910591562) (lf 15101305051) (lf 15101305051)) (node (lf 3293453) (lf 8560081966206000955414) (lf 3293453) (lf 3293453))) (node (node (lf 3557072931) (lf 1008900882987483180) (lf 3557072931) (lf 3557072931)) (node (lf 125907840311491) (lf 1008923972731666518) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307766132901) (lf 8560145008904202862600) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522871) (lf 8560199061995336056858) (lf 3522871) (lf 3522871)))) (node (node (node (lf 352267) (lf 3449251) (lf 6789167522324991524902) (lf 352267)) (node (lf 103915460059277) (lf 1035927976698970166) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302214727) (lf 1130525561656688652) (lf 5302214727) (lf 5302214727)) (node (lf 69826438291535) (lf 8560117989505461846028) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10256777044239291965446) (lf 119855223881739) (lf 7231979457584931782704) (lf 10256777044239291965446)) (node (lf 9002857885867424759972) (lf 8634103149472806371386) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 1130507971215212582) (lf 1777753) (lf 1777753)) (node (lf 1121531563521933496) (lf 8781695095570539806740) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 103914654638229) (lf 8486511165991677591580) (lf 8560199086184591867974) (lf 103914654638229)) (node (lf 12685107373) (lf 954875279644983372) (lf 12685107373) (lf 12685107373)) (node (lf 52232909938767) (lf 7969687068957837836296) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326231) (lf 8191237156723686408214) (lf 3326231) (lf 3326231))) (node (node (lf 1026919682161262724) (lf 8486322028001467220020) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12027664488512300269574) (lf 8855473103149164445786) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 128108608643239) (lf 5903624713299868942348) (lf 128108608643239) (lf 128108608643239)) (node (lf 3227973) (lf 7969759139746015428640) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155659) (lf 3539285) (lf 7969903254934091546656) (lf 155659)) (node (lf 7046832165) (lf 9150539922645040398388) (lf 7046832165) (lf 7046832165)) (node (lf 1908933) (lf 1035953267077333092) (lf 1908933) (lf 1908933)) (node (lf 8121032805) (lf 7305586270103599759372) (lf 8121032805) (lf 8121032805))) (node (node (lf 253963) (lf 837768490630152203) (lf 7453340380972290916390) (lf 253963)) (node (lf 1564843) (lf 8412724203990356328502) (lf 1564843) (lf 1564843)) (node (lf 14430150867) (lf 1130507970141470742) (lf 14430150867) (lf 14430150867)) (node (lf 1666396739890462770) (lf 7969669061156398088212) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14563844233) (lf 8486276978811053899804) (lf 8191327243009885143088) (lf 14563844233)) (node (lf 105015642742935) (lf 963886874261880896) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272277) (lf 1130507971886301232) (lf 15101272277) (lf 15101272277)) (node (lf 1040505) (lf 6272631657866327261206) (lf 1040505) (lf 1040505))) (node (node (lf 6375596055) (lf 819749698637578284) (lf 6375596055) (lf 6375596055)) (node (lf 35738356228129) (lf 8486466160781729382484) (lf 35738356228129) (lf 35738356228129)) (node (lf 15101321433) (lf 7453232278088559411208) (lf 15101321433) (lf 15101321433)) (node (lf 3309863) (lf 8560009910810986151962) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409359877) (lf 3342687) (lf 7010555471708161441828) (lf 1409359877)) (node (lf 10994736873683535806474) (lf 1008905281033994292) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 99740291179273090748661770) (lf 1117024657439916144) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630363545428901930) (lf 7453205258689818394636) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 12013707411) (lf 1080966172666970123) (lf 8560289140584953397286) (lf 12013707411)) (node (lf 16174686381) (lf 963872580610555962) (lf 16174686381) (lf 16174686381)) (node (lf 1531272257522401300) (lf 1130525562596212762) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2040053) (lf 8560027921910960783380) (lf 2040053) (lf 2040053))) (node (node (lf 85232590831888008332066826) (lf 8264979100320919928860) (lf 8560199078488010473528) (lf 85232590831888008332066826)) (node (lf 4362543157) (lf 117656200593472) (lf 4362543157) (lf 4362543157)) (node (lf 122610379350219) (lf 1130525565012131902) (lf 122610379350219) (lf 122610379350219)) (node (lf 3318163) (lf 7453250300183650320406) (lf 3318163) (lf 3318163))) (node (node (lf 6644129827) (lf 918828890439909420) (lf 6644129827) (lf 6644129827)) (node (lf 15235342531) (lf 8855491114249139077204) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 8781442887394336833544) (lf 15504007363) (lf 15504007363)) (node (lf 3211569) (lf 7010591495007622332442) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074183301) (lf 3539307) (lf 7305793448880598712356) (lf 11074183301)) (node (lf 26941055082509) (lf 8412553067204515938358) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980293) (lf 1103463281961631756) (lf 13758980293) (lf 13758980293)) (node (lf 16175177933) (lf 8560036924712169029644) (lf 16175177933) (lf 16175177933))) (node (node (lf 10537312389) (lf 1117004865827602443) (lf 8560199070791429079082) (lf 10537312389)) (node (lf 6863008549520194945170) (lf 8043744288718243676218) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232641372183) (lf 1130500274499485732) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130743) (lf 8560145015501272629268) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888187405) (lf 8265096193911231774748) (lf 8781560010671462629438) (lf 18143888187405)) (node (lf 1414162721943142426) (lf 1117018059967332416) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305045) (lf 1130534363923857512) (lf 15101305045) (lf 15101305045)) (node (lf 3260687) (lf 7969822184643240591382) (lf 3260687) (lf 3260687))) (node (node (lf 6778429477) (lf 8855473077860397006892) (lf 6778429477) (lf 6778429477)) (node (lf 15369674949) (lf 1035945570495938646) (lf 15369674949) (lf 15369674949)) (node (lf 9003074085041039229092) (lf 7969885227341442498568) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440955) (lf 8781623041275036631066) (lf 3440955) (lf 3440955)))) (node (node (node (lf 42334217805837) (lf 3383707) (lf 7010555472807673069606) (lf 42334217805837)) (node (lf 130304007577765) (lf 100064014368822) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731143) (lf 1130491477332590612) (lf 7449731143) (lf 7449731143)) (node (lf 16175194347) (lf 7453376395475658784780) (lf 16175194347) (lf 16175194347))) (node (node (lf 14429905047) (lf 123153758814219) (lf 8191210149419573297200) (lf 14429905047)) (node (lf 9002857885867424645268) (lf 8855473085556978401338) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526963769429) (lf 1130522264866586662) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056427) (lf 7453178242589612261398) (lf 2056427) (lf 2056427))) (node (node (lf 103914386137229) (lf 1026906485403975708) (lf 8781623065464292442182) (lf 103914386137229)) (node (lf 12684992669) (lf 8634085144969901506636) (lf 12684992669) (lf 12684992669)) (node (lf 105785658228184424664121374) (lf 7969714090555602108424) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277083) (lf 8191246163922941165590) (lf 3277083) (lf 3277083))) (node (node (lf 6912532515) (lf 837768491032854580) (lf 6912532515) (lf 6912532515)) (node (lf 98531217821735768159698950) (lf 1080983765792981082) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805324288167) (lf 6493920523659648335884) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227975) (lf 7969786161343779700768) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548883) (lf 3277145) (lf 8781623044573571514400) (lf 548883)) (node (lf 3825606665) (lf 8412679166894570913844) (lf 3825606665) (lf 3825606665)) (node (lf 1908953) (lf 9150666049822886068324) (lf 1908953) (lf 1908953)) (node (lf 15638257893) (lf 6051225687487578062860) (lf 15638257893) (lf 15638257893))) (node (node (lf 2214731789) (lf 1053941275965161483) (lf 7305793449980110340134) (lf 2214731789)) (node (lf 1958079) (lf 1026920779055136822) (lf 1958079) (lf 1958079)) (node (lf 14698602707) (lf 1130491477735243802) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 7453178241490100633620) (lf 2007251) (lf 2007251))) (node (node (lf 14564139169) (lf 8264952078723155656732) (lf 7305766438277950718008) (lf 14564139169)) (node (lf 9076653869361651925158) (lf 1035944469373550656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777877) (lf 1130525564072607792) (lf 1777877) (lf 1777877)) (node (lf 991345) (lf 7969732112650693017622) (lf 991345) (lf 991345))) (node (node (lf 35736342732817) (lf 837764097147093036) (lf 35736342732817) (lf 35736342732817)) (node (lf 35737953509409) (lf 981901275455766612) (lf 35737953509409) (lf 35737953509409)) (node (lf 15101304993) (lf 8781397851398063046664) (lf 15101304993) (lf 15101304993)) (node (lf 3162411) (lf 6789149501329412243482) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 3424613) (lf 8191147092427720228900) (lf 2483134469)) (node (lf 15772000427) (lf 1035926878798266420) (lf 15772000427) (lf 15772000427)) (node (lf 129206375243971) (lf 1130488177992351752) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411962059) (lf 6493992581253686394892) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14161240211) (lf 117653516058631) (lf 7010555475006696325162) (lf 14161240211)) (node (lf 3959857203) (lf 1035930175722225722) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834406084) (lf 1130496975696117792) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023543) (lf 8560036929110215540756) (lf 2023543) (lf 2023543))) (node (node (lf 120407060603027) (lf 954848888547180572) (lf 7453367415764194721854) (lf 120407060603027)) (node (lf 11511308769138242404404) (lf 1080983764853276736) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 122610245066955) (lf 1130534361507938372) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211529) (lf 8781415873493153955862) (lf 3211529) (lf 3211529))) (node (node (lf 12013838499) (lf 8265105209906579554348) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 1117009264277127252) (lf 1613893) (lf 1613893)) (node (lf 8634112179769926238370) (lf 7453313342881852227592) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424565) (lf 8781478926086960513050) (lf 3424565) (lf 3424565)))) (node (node (node (lf 188423) (lf 3342703) (lf 7969903257133114802212) (lf 188423)) (node (lf 1351104630041640972) (lf 9150422830154240180278) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 121509793849541) (lf 1130491476795719692) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906480301) (lf 8560054939110678544396) (lf 15906480301) (lf 15906480301))) (node (node (lf 14295408773) (lf 1080980466318344203) (lf 7010591507102250238000) (lf 14295408773)) (node (lf 11363446580124630417428) (lf 8486484160886587736122) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122609976533143) (lf 1103492970386636836) (lf 122609976533143) (lf 122609976533143)) (node (lf 2039929) (lf 8560181044298291658772) (lf 2039929) (lf 2039929))) (node (node (lf 88521223397525) (lf 8043744272225569259548) (lf 8560289153779092930622) (lf 88521223397525)) (node (lf 105015911211163) (lf 1117019159478976576) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832803997) (lf 7453151213295266594824) (lf 14832803997) (lf 14832803997)) (node (lf 3195157) (lf 7453340372176197894166) (lf 3195157) (lf 3195157))) (node (node (lf 125906229436579) (lf 1053936879261270060) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111747289221) (lf 1117010363788755030) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 8191264170624869285896) (lf 1892455) (lf 1892455)) (node (lf 3211583) (lf 7969732118148251156512) (lf 3211583) (lf 3211583)))) (node (node (node (lf 81000834017453136398098442) (lf 1026906483658555403) (lf 8560081975002093977638) (lf 81000834017453136398098442)) (node (lf 130303739076749) (lf 8265096208204882935862) (lf 130303739076749) (lf 130303739076749)) (node (lf 16175079629) (lf 1130507970007253012) (lf 16175079629) (lf 16175079629)) (node (lf 7584210993) (lf 8781559983183671934988) (lf 7584210993) (lf 7584210993))) (node (node (lf 10134659209) (lf 1080990361923141643) (lf 7453367408067613327408) (lf 10134659209)) (node (lf 31339772698647) (lf 1053944575842664506) (lf 31339772698647) (lf 31339772698647)) (node (lf 1549304248486510676) (lf 1130500274902138922) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2056413) (lf 8781343815899115896854) (lf 2056413) (lf 2056413))) (node (node (lf 8117414157133615939732) (lf 1053928083168247836) (lf 8191327257303536304202) (lf 8117414157133615939732)) (node (lf 69823350956091) (lf 9150611993433217990732) (lf 69823350956091) (lf 69823350956091)) (node (lf 123160269373654) (lf 6789140484234552836104) (lf 123160269373654) (lf 123160269373654)) (node (lf 3473693) (lf 8560199059796312801302) (lf 3473693) (lf 3473693))) (node (node (lf 3288653861) (lf 963869282075672628) (lf 3288653861) (lf 3288653861)) (node (lf 127008023044291) (lf 9150612004428334268512) (lf 127008023044291) (lf 127008023044291)) (node (lf 8781695141208057757862) (lf 7305577262904345001996) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162443) (lf 7969822190140798730272) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 7453232293481722200100) (lf 1335429)) (node (lf 10920724719606016802824) (lf 8265123228703135580212) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 1044953874094915720) (lf 9150639029324633423974) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 136905372803301) (lf 7010456379322219577356) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3288604689) (lf 100059853537291) (lf 8191246172719034187814) (lf 3288604689)) (node (lf 3288702993) (lf 8855491097756464660534) (lf 3288702993) (lf 3288702993)) (node (lf 14698569875) (lf 1130500273828397082) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 7453205263087864905748) (lf 2023603) (lf 2023603))) (node (node (lf 972878685320429716) (lf 6863008536317934354460) (lf 8560145035292481929272) (lf 972878685320429716)) (node (lf 9076653868811560468630) (lf 116556688949312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711950553) (lf 1130514569493037112) (lf 16711950553) (lf 16711950553)) (node (lf 925761) (lf 7231871356900223533078) (lf 925761) (lf 925761))) (node (node (lf 87046201075363972919820304) (lf 1008900880973955116) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 6644342851) (lf 1008922873220038740) (lf 6644342851) (lf 6644342851)) (node (lf 6913040483) (lf 7969759126551875895304) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 7305676349792728727578) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630814725) (lf 3359079) (lf 7305739405685070168100) (lf 4630814725)) (node (lf 12550758563) (lf 1080962875072053300) (lf 12550758563) (lf 12550758563)) (node (lf 128657491853515) (lf 1130500272620437512) (lf 128657491853515) (lf 128657491853515)) (node (lf 9224444023324234301610) (lf 7969732107153134878732) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10182836931262867980292) (lf 128649974513675) (lf 8781478934883053535274) (lf 10182836931262867980292)) (node (lf 12550840499) (lf 102263037624378) (lf 12550840499) (lf 12550840499)) (node (lf 9003002018649834291348) (lf 1130511269347491872) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523800679) (lf 7453277320681902964756) (lf 8523800679) (lf 8523800679))) (node (node (lf 119857237680274) (lf 1026906483658850332) (lf 7453376422963449479230) (lf 119857237680274)) (node (lf 16711622837) (lf 1035951066443415616) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675162) (lf 1130534361642156102) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178765) (lf 7305703369191469744150) (lf 3178765) (lf 3178765))) (node (node (lf 12013887651) (lf 8486484153190006341676) (lf 12013887651) (lf 12013887651)) (node (lf 11953940561512599404548) (lf 8412724221582542372950) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1603338648727339044) (lf 8781478916191355863048) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3359031) (lf 8560145018799807512602) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1188959098322862084) (lf 3424627) (lf 8560262117887677497380) (lf 1188959098322862084)) (node (lf 97318390292621) (lf 963870381587300406) (lf 97318390292621) (lf 97318390292621)) (node (lf 15906480269) (lf 1130500272888872972) (lf 15906480269) (lf 15906480269)) (node (lf 69826572574827) (lf 8560081960708442816524) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1237015) (lf 1053959967663112203) (lf 7969822198936891752496) (lf 1237015)) (node (lf 99517816152213) (lf 8486511182484352008250) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571222) (lf 1130500274633703462) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775456473) (lf 8781559987581718446100) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 103914386186389) (lf 963856090620674076) (lf 8560199085085080240196) (lf 103914386186389)) (node (lf 9224227824150619963546) (lf 128651317035072) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690034775) (lf 6789077433839769534472) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211543) (lf 8781505945485701529622) (lf 3211543) (lf 3211543))) (node (node (lf 125906229436549) (lf 819754092523339828) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 1008926171754922074) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 8560289124092278980616) (lf 61029808136231) (lf 61029808136231)) (node (lf 3350935) (lf 7010510433512864399392) (lf 3350935) (lf 3350935)))) (node (node (node (lf 94568470126724) (lf 810742494416699403) (lf 7305739406784581795878) (lf 94568470126724)) (node (lf 8707709976289488486540) (lf 8412679167994082541622) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839167571) (lf 1130488178931875862) (lf 5839167571) (lf 5839167571)) (node (lf 16175177961) (lf 8781695091172493295628) (lf 16175177961) (lf 16175177961))) (node (node (lf 12416458903) (lf 128651317035019) (lf 7969885249331675054128) (lf 12416458903)) (node (lf 93696104730989123407855654) (lf 963882476215304256) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384981) (lf 1130512369530224682) (lf 14564384981) (lf 14564384981)) (node (lf 1941725) (lf 7010483406417541988374) (lf 1941725) (lf 1941725))) (node (node (lf 2214846491) (lf 7896017206044386557996) (lf 8560289168072744091736) (lf 2214846491)) (node (lf 69823216672799) (lf 1035940072937799756) (lf 69823216672799) (lf 69823216672799)) (node (lf 14967062742) (lf 8191093033839028895752) (lf 14967062742) (lf 14967062742)) (node (lf 3211553) (lf 8560289131788860375062) (lf 3211553) (lf 3211553))) (node (node (lf 3825606695) (lf 1035926877187342388) (lf 3825606695) (lf 3825606695)) (node (lf 15637995717) (lf 1035951068054077536) (lf 15637995717) (lf 15637995717)) (node (lf 1908841) (lf 8559955859918876213260) (lf 1908841) (lf 1908841)) (node (lf 3440973) (lf 7969849211738563002400) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 286725) (lf 3424597) (lf 7969885240535582031904) (lf 286725)) (node (lf 7046750217) (lf 918833288486420532) (lf 7046750217) (lf 7046750217)) (node (lf 14564253833) (lf 8634112179761805312100) (lf 14564253833) (lf 14564253833)) (node (lf 8121032807) (lf 6493929530858903093260) (lf 8121032807) (lf 8121032807))) (node (node (lf 139275) (lf 1053936877918584843) (lf 8781478932684030279718) (lf 139275)) (node (lf 1564849) (lf 8634058111277509328950) (lf 1564849) (lf 1564849)) (node (lf 5839151171) (lf 1130500273559961622) (lf 5839151171) (lf 5839151171)) (node (lf 811091) (lf 7231799298206673846292) (lf 811091) (lf 811091))) (node (node (lf 12416458901) (lf 6715389547731715719196) (lf 8191264192615101841456) (lf 12416458901)) (node (lf 101717107859607) (lf 1080976068271767616) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885015) (lf 1130531061228175402) (lf 16711885015) (lf 16711885015)) (node (lf 8523735103) (lf 8191075027137100775446) (lf 8523735103) (lf 8523735103))) (node (node (lf 4228112411) (lf 819749694476828716) (lf 4228112411) (lf 4228112411)) (node (lf 12819325111) (lf 8043744303011894837332) (lf 12819325111) (lf 12819325111)) (node (lf 6510288929) (lf 6789149491433807593480) (lf 6510288929) (lf 6510288929)) (node (lf 3211559) (lf 7305631313796454940698) (lf 3211559) (lf 3211559)))) (node (node (node (lf 106663500726404) (lf 3244383) (lf 7453250307880231714852) (lf 106663500726404)) (node (lf 32438613270563) (lf 8634085131775761973300) (lf 32438613270563) (lf 32438613270563)) (node (lf 58829979639883) (lf 9150666053121420951658) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 8559982881516640485388) (lf 1925227) (lf 1925227))) (node (node (lf 5570224147) (lf 102258876825607) (lf 8781559997477323096102) (lf 5570224147)) (node (lf 7583834161) (lf 1116992771602710582) (lf 7583834161) (lf 7583834161)) (node (lf 1531272257522516036) (lf 1103492969715548186) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1859763) (lf 7453223277486374420500) (lf 1859763) (lf 1859763))) (node (node (lf 50031738724379) (lf 837755296893321244) (lf 8560181064089500958776) (lf 50031738724379)) (node (lf 4362543159) (lf 1053959967663112256) (lf 4362543159) (lf 4362543159)) (node (lf 1558297154224275482) (lf 1103492972131467326) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3252619) (lf 6494019608349008805910) (lf 3252619) (lf 3252619))) (node (node (lf 2617548835) (lf 94566456229932) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 8855473099850629562452) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 7453277314084833198088) (lf 15369789635) (lf 15369789635)) (node (lf 3506477) (lf 7453277323980437848090) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10000375941) (lf 3441003) (lf 7453340379872779288612) (lf 10000375941)) (node (lf 26941055131685) (lf 7896044233139708969014) (lf 26941055131685) (lf 26941055131685)) (node (lf 182524098199620) (lf 1130514566271811592) (lf 182524098199620) (lf 182524098199620)) (node (lf 15906726093) (lf 7453232280287582666764) (lf 15906726093) (lf 15906726093))) (node (node (lf 12147925139) (lf 1026932871938015243) (lf 7453376411968333201450) (lf 12147925139)) (node (lf 12282388627) (lf 8265096210403906191418) (lf 12282388627) (lf 12282388627)) (node (lf 52232775720983) (lf 1130534359092019232) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986667575) (lf 7969822183543728963604) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143888236565) (lf 7896125283639350624284) (lf 7969903271426765963326) (lf 18143888236565)) (node (lf 1414164371814629418) (lf 1035953265466703936) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853205) (lf 1130534362850115672) (lf 14832853205) (lf 14832853205)) (node (lf 3162383) (lf 8781442895090918227990) (lf 3162383) (lf 3162383))) (node (node (lf 3557138469) (lf 8855464070661142249516) (lf 3557138469) (lf 3557138469)) (node (lf 125908377182403) (lf 9150611998930776129622) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474179749) (lf 7453367386077380771848) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309881) (lf 8781559990880253329434) (lf 3309881) (lf 3309881)))) (node (node (node (lf 614411) (lf 3187075) (lf 7453250308979743342630) (lf 614411)) (node (lf 130303739125901) (lf 1053942375476887606) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989323) (lf 1130534357749841932) (lf 6375989323) (lf 6375989323)) (node (lf 13503521126143666995278) (lf 8781478918390379118604) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 84023517546408279781031942) (lf 1026943867054456843) (lf 7305766433879904206896) (lf 84023517546408279781031942)) (node (lf 9002857885867424759956) (lf 8855464078357723643962) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348821) (lf 1130512369261789222) (lf 53332287348821) (lf 53332287348821)) (node (lf 1121531563521802424) (lf 5903651740395191353366) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 121506840682645) (lf 8855446047466539712540) (lf 8781560015069509140550) (lf 121506840682645)) (node (lf 12685107357) (lf 8265105227498765598796) (lf 12685107357) (lf 12685107357)) (node (lf 69825364451415) (lf 6051252706886319079432) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162395) (lf 8560172038198548529174) (lf 3162395) (lf 3162395))) (node (node (lf 8412526040113556504708) (lf 8855256909476329340980) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736546106338197510) (lf 1035947769519194202) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407277777095) (lf 6051198665889813790732) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342661) (lf 6789194540624220913696) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286731) (lf 3178841) (lf 8560199065293870940192) (lf 286731)) (node (lf 3825508361) (lf 954862085505450036) (lf 3825508361) (lf 3825508361)) (node (lf 1613961) (lf 8855491123045232099428) (lf 1613961) (lf 1613961)) (node (lf 8121098345) (lf 7453160222693544607756) (lf 8121098345) (lf 8121098345))) (node (node (lf 647199) (lf 98960341893131) (lf 7969849215037097885734) (lf 647199)) (node (lf 1958059) (lf 9150593966940080570422) (lf 1958059) (lf 1958059)) (node (lf 14698586323) (lf 1130514567211335702) (lf 14698586323) (lf 14698586323)) (node (lf 2023669) (lf 8559964871516177481748) (lf 2023669) (lf 2023669))) (node (node (lf 14564139157) (lf 8855211860285916020764) (lf 8560262124484747264048) (lf 14564139157)) (node (lf 135802505322647) (lf 981901273039798336) (lf 135802505322647) (lf 135802505322647)) (node (lf 136904298930389) (lf 1130512369932877872) (lf 136904298930389) (lf 136904298930389)) (node (lf 1040497) (lf 6493992586751244533782) (lf 1040497) (lf 1040497))) (node (node (lf 6375858207) (lf 837764092986343468) (lf 6375858207) (lf 6375858207)) (node (lf 35738356162593) (lf 8855401042256591503444) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025179297) (lf 7969741112153366380552) (lf 123710025179297) (lf 123710025179297)) (node (lf 3408169) (lf 7010501423015074758682) (lf 3408169) (lf 3408169)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 7231916400593078714404) (lf 2483101701)) (node (lf 10994736881380184383498) (lf 8855464075059188760628) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 99740291233317385855918090) (lf 1130480481410842632) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1630361895557480490) (lf 7969714092754625363980) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10403111059) (lf 102263037575179) (lf 8781650069469870669862) (lf 10403111059)) (node (lf 16107577516) (lf 981886979388473402) (lf 16107577516) (lf 16107577516)) (node (lf 119311307530437) (lf 1130531060154433562) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007269) (lf 6789149498030877360148) (lf 2007269) (lf 2007269))) (node (node (lf 85232590957989897477251082) (lf 8633913981795782049820) (lf 8191327247407931654200) (lf 85232590957989897477251082)) (node (lf 66524816023605) (lf 1008926169741606976) (lf 66524816023605) (lf 66524816023605)) (node (lf 122610379350171) (lf 1130531062570352702) (lf 122610379350171) (lf 122610379350171)) (node (lf 3350935) (lf 7969759134248457289750) (lf 3350935) (lf 3350935))) (node (node (lf 87650737709102135901454371) (lf 8634031084182186917932) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14161633475) (lf 1053958869493825620) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 7010591485112017682440) (lf 15504007331) (lf 15504007331)) (node (lf 3309873) (lf 7453313352777456877594) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221666949) (lf 3162479) (lf 7969876235535350530084) (lf 13221666949)) (node (lf 11068262641749675245580) (lf 8486340043499488362550) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14832738507) (lf 1130484879725854732) (lf 14832738507) (lf 14832738507)) (node (lf 16175177901) (lf 8781397853597086302220) (lf 16175177901) (lf 16175177901))) (node (node (lf 12147990677) (lf 112158642372619) (lf 8191327239711350259754) (lf 12147990677)) (node (lf 1482805) (lf 8412679170193105797178) (lf 1482805) (lf 1482805)) (node (lf 122610110881991) (lf 1130504672546062372) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781975) (lf 7305793440084505690132) (lf 16577781975) (lf 16577781975))) (node (node (lf 1279039888305635348) (lf 8855392004271011168284) (lf 8191327250706466537534) (lf 1279039888305635348)) (node (lf 105016045559979) (lf 125352782102592) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101305037) (lf 5460866824533992112136) (lf 15101305037) (lf 15101305037)) (node (lf 3293455) (lf 8781478923887937257494) (lf 3293455) (lf 3293455))) (node (node (lf 55528894341157) (lf 1035922480751755308) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295801989) (lf 1053959969005453398) (lf 14295801989) (lf 14295801989)) (node (lf 9003056068993060733092) (lf 8560181037701221892104) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473723) (lf 8781695098869074690074) (lf 3473723) (lf 3473723)))) (node (node (node (lf 80999653353768227677749252) (lf 810733698323546123) (lf 7231916401692590342182) (lf 80999653353768227677749252)) (node (lf 103915728511117) (lf 8265060179407863906358) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449862223) (lf 1130494775867523092) (lf 7449862223) (lf 7449862223)) (node (lf 131957436268774) (lf 8560181039900245147660) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 118209782145171) (lf 1053967664244621323) (lf 8560145030894435418160) (lf 118209782145171)) (node (lf 1499191) (lf 1035930177333149754) (lf 1499191) (lf 1499191)) (node (lf 12691900407449987498068) (lf 1130525563401519142) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2056411) (lf 7969687076654419230742) (lf 2056411) (lf 2056411))) (node (node (lf 121506572181645) (lf 8634112140179386712092) (lf 8560289158177139441734) (lf 121506572181645)) (node (lf 851282596235411612) (lf 9150593979034708475980) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 105785658228184424395685918) (lf 8560009900915381501960) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293467) (lf 8560181045397803286550) (lf 3293467) (lf 3293467))) (node (node (lf 6912663591) (lf 837768495193604148) (lf 6912663591) (lf 6912663591)) (node (lf 14430036163) (lf 1117012562812010586) (lf 14430036163) (lf 14430036163)) (node (lf 128108608413863) (lf 6789068428839538032652) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260743) (lf 8560081971703559094304) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548899) (lf 3342681) (lf 8781695102167609573408) (lf 548899)) (node (lf 7046897713) (lf 8634040095779488186420) (lf 7046897713) (lf 7046897713)) (node (lf 1777801) (lf 1080989263351119972) (lf 1777801) (lf 1777801)) (node (lf 136905372803303) (lf 6125012663782550487052) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3288473613) (lf 1080962874132037643) (lf 7453367402570055188518) (lf 3288473613)) (node (lf 1071961176731369638) (lf 8634112154473037873206) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 14430134467) (lf 1130493676758532122) (lf 14430134467) (lf 14430134467)) (node (lf 2056439) (lf 7969687075554907602964) (lf 2056439) (lf 2056439))) (node (node (lf 14564139145) (lf 8412526031313100505116) (lf 7453340390867895566392) (lf 14564139145)) (node (lf 9076653869361651925142) (lf 1053958868151468096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885013) (lf 1130531061630828592) (lf 16711885013) (lf 16711885013)) (node (lf 991329) (lf 6494001593950499291158) (lf 991329) (lf 991329))) (node (node (lf 53330676293661) (lf 918828887084367916) (lf 53330676293661) (lf 53330676293661)) (node (lf 1597507) (lf 8486511196778003169364) (lf 1597507) (lf 1597507)) (node (lf 15101272225) (lf 6494019600652427411464) (lf 15101272225) (lf 15101272225)) (node (lf 3195179) (lf 7453232287984164061210) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630618117) (lf 3457381) (lf 8560081973902582349860) (lf 4630618117)) (node (lf 102815948431523) (lf 9150639001836842729524) (lf 102815948431523) (lf 102815948431523)) (node (lf 129207314784459) (lf 1130491476527284232) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411765419) (lf 7010501415318493364236) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7748434236364146507923) (lf 123151745286155) (lf 7453277332776530870314) (lf 7748434236364146507923)) (node (lf 3557187619) (lf 1053944574500143162) (lf 3557187619) (lf 3557187619)) (node (lf 9003002018649834406036) (lf 1130500274231050272) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523817079) (lf 7453250299084138692628) (lf 8523817079) (lf 8523817079))) (node (node (lf 120409073885339) (lf 963856087936139292) (lf 8191237178713918963774) (lf 120409073885339)) (node (lf 12416639157) (lf 1117012562409111616) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066907) (lf 1130514570432561222) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 6789194535126662774806) (lf 3227913) (lf 3227913))) (node (node (lf 15235063971) (lf 8412679162496524402732) (lf 15235063971) (lf 15235063971)) (node (lf 55531042086981) (lf 8412697199984778100822) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 7969822176946659196936) (lf 1876069) (lf 1876069)) (node (lf 3473717) (lf 7453340374375221149722) (lf 3473717) (lf 3473717)))) (node (node (node (lf 319495) (lf 3482023) (lf 8191264186018032074788) (lf 319495)) (node (lf 1351106279510409228) (lf 837769594705231926) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 112713566560397) (lf 1130493675819008012) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855504637150434525356) (lf 7010555458514021908492) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14295670933) (lf 116556688949259) (lf 7231952435987167510576) (lf 14295670933)) (node (lf 1387137825643986964) (lf 8634058113476532584506) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135804653068439) (lf 1130514568150859812) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121032793) (lf 8781541973183208931348) (lf 8121032793) (lf 8121032793))) (node (node (lf 88521223397517) (lf 8265105201110486532124) (lf 8781695118660283990078) (lf 88521223397517)) (node (lf 7010609527555859234970) (lf 126452293746752) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14832738461) (lf 7969660047360073564168) (lf 14832738461) (lf 14832738461)) (node (lf 3227925) (lf 7969849206241004863510) (lf 3227925) (lf 3227925))) (node (node (lf 99517413499013) (lf 9150666019036560490540) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840311429) (lf 8412724223781565628506) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029942616135) (lf 8781559980984648679432) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244351) (lf 8191093047033168429088) (lf 3244351) (lf 3244351)))) (node (node (node (lf 112710479093893) (lf 1053928081825431563) (lf 8781442903887011250214) (lf 112710479093893)) (node (lf 6936768500368374268044) (lf 8855392018564662329398) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1974497) (lf 1130514567077117972) (lf 1974497) (lf 1974497)) (node (lf 16175194349) (lf 8191327223218675843084) (lf 16175194349) (lf 16175194349))) (node (node (lf 12416376981) (lf 126452293746699) (lf 7969876242132420296752) (lf 12416376981)) (node (lf 34638307680295) (lf 1080966173606936634) (lf 34638307680295) (lf 34638307680295)) (node (lf 1549304248956297302) (lf 1130504672948715562) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 2056381) (lf 6272613643467817746454) (lf 2056381) (lf 2056381))) (node (node (lf 8117414157133615939724) (lf 1080949680932519964) (lf 8560262138778398425162) (lf 8117414157133615939724)) (node (lf 69823350956087) (lf 1026932873683042380) (lf 69823350956087) (lf 69823350956087)) (node (lf 123160269373654) (lf 7010501413119470108680) (lf 123160269373654) (lf 123160269373654)) (node (lf 3490077) (lf 8191327228716233981974) (lf 3490077) (lf 3490077))) (node (node (lf 3825524773) (lf 981883680853590068) (lf 3825524773) (lf 3825524773)) (node (lf 126458200121538) (lf 1026943868799320160) (lf 126458200121538) (lf 126458200121538)) (node (lf 9076843046387410583718) (lf 7453151215494289850380) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3195211) (lf 8560118000500578123808) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 8191102056431446442020) (lf 1597573)) (node (lf 10920940896786848202788) (lf 8634058110177997701172) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 1663051) (lf 1053968765098475622) (lf 1663051) (lf 1663051)) (node (lf 16175145189) (lf 7305604284502109274124) (lf 16175145189) (lf 16175145189))) (node (node (lf 1204243) (lf 954863182198259723) (lf 8781541983078813581350) (lf 1204243)) (node (lf 7583703085) (lf 9150639002936354357302) (lf 7583703085) (lf 7583703085)) (node (lf 1744981) (lf 1130504671874973722) (lf 1744981) (lf 1744981)) (node (lf 2056419) (lf 7969714097152671875092) (lf 2056419) (lf 2056419))) (node (node (lf 972878684649324680) (lf 819740898383806492) (lf 8781505964177399201848) (lf 972878684649324680)) (node (lf 1515577) (lf 981902372551442496) (lf 1515577) (lf 1515577)) (node (lf 2040025) (lf 1130525564609478712) (lf 2040025) (lf 2040025)) (node (lf 794689) (lf 7305658333195195957270) (lf 794689) (lf 794689))) (node (node (lf 10625756967207516225552) (lf 1026915279751872556) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5033746499) (lf 8486529211176512684116) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 8560054936911655288840) (lf 7181475939) (lf 7181475939)) (node (lf 3326251) (lf 7453250302382673575962) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9463472261) (lf 3408231) (lf 7453313358275015016484) (lf 9463472261)) (node (lf 15772115115) (lf 1116991672091082804) (lf 15772115115) (lf 15772115115)) (node (lf 1053962173263995074) (lf 1130504670667014152) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 9224435015574619766954) (lf 8191093036038052151308) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 10182981046450943836164) (lf 131948912050187) (lf 7453340383171314171946) (lf 10182981046450943836164)) (node (lf 12148170915) (lf 8486421110491804434490) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 1130512368859136032) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 7969786154746709934100) (lf 8523800663) (lf 8523800663))) (node (node (lf 119859250954395) (lf 1053928081825726492) (lf 7969885257028256448574) (lf 119859250954395)) (node (lf 136351858475188) (lf 1053965465221333056) (lf 136351858475188) (lf 136351858475188)) (node (lf 9224371956933029609626) (lf 1130522267282505802) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195149) (lf 7453277321781414592534) (lf 3195149) (lf 3195149))) (node (node (lf 15235113123) (lf 9150566939844758159404) (lf 15235113123) (lf 15235113123)) (node (lf 11953940565910645915652) (lf 8634085150467459645526) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13134550210374361710628) (lf 7453340364479616499720) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3408183) (lf 7453376403172240179226) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122437) (lf 3539315) (lf 8560289139485441769508) (lf 1122437)) (node (lf 130304007577771) (lf 981884780365217846) (lf 130304007577771) (lf 130304007577771)) (node (lf 121509793800333) (lf 1130507969470382092) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574823) (lf 8781442889593360089100) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10256632915856606773254) (lf 117656200593419) (lf 8191183127821809025072) (lf 10256632915856606773254)) (node (lf 103916265447589) (lf 8634085135074296856634) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076770979996205891734) (lf 1103483074916057126) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775456441) (lf 8191327227616722354196) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 103914386186381) (lf 8265123215508996046876) (lf 8191327254005001420868) (lf 103914386186381)) (node (lf 9224218816401005428890) (lf 1117024657037197376) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690034767) (lf 7453160220494521352200) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227927) (lf 7305793441184017317910) (lf 3227927) (lf 3227927))) (node (node (lf 810742502000967812) (lf 7822239241346715402292) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 56630151012419) (lf 9150612001129799385178) (lf 56630151012419) (lf 56630151012419)) (node (lf 108203214782563847118798886) (lf 8781695088973470040072) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3547567) (lf 7453232291282698944544) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112160656171140) (lf 837764092583575559) (lf 7453313359374526644262) (lf 112160656171140)) (node (lf 8707709974640019669132) (lf 8486466144289054965814) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107603027) (lf 1130491477466808342) (lf 6107603027) (lf 6107603027)) (node (lf 132507057856689) (lf 5903633724897170210836) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14563942551) (lf 1117024657037197323) (lf 8191246178216592326704) (lf 14563942551)) (node (lf 93696104703966975552176150) (lf 1008918473160097856) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 136903762043093) (lf 1103492970789290026) (lf 136903762043093) (lf 136903762043093)) (node (lf 1941693) (lf 7231844335302459260950) (lf 1941693) (lf 1941693))) (node (node (lf 2214846487) (lf 8264952087519248678956) (lf 8781650096957661364312) (lf 2214846487)) (node (lf 11732417495893935570974) (lf 1053954471447314508) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1843297) (lf 8560027915313891016712) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 8781650060673777647638) (lf 3244321) (lf 3244321))) (node (node (lf 3288653833) (lf 1053941275965259828) (lf 3288653833) (lf 3288653833)) (node (lf 13356277897) (lf 1053965466563592288) (lf 13356277897) (lf 13356277897)) (node (lf 62129454243941) (lf 8781316788803793485836) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457357) (lf 8191210140623480274976) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 548869) (lf 3473749) (lf 8560181050895361425440) (lf 548869)) (node (lf 3825606693) (lf 7896161325630509187124) (lf 3825606693) (lf 3825606693)) (node (lf 15637995657) (lf 8855473108646722584676) (lf 15637995657) (lf 15637995657)) (node (lf 66528037642341) (lf 7010438364923710062604) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 253969) (lf 1080958476085461003) (lf 7231979452087373643814) (lf 253969)) (node (lf 1958065) (lf 9150566945342316298294) (lf 1958065) (lf 1958065)) (node (lf 6107586627) (lf 1130504671606538262) (lf 6107586627) (lf 6107586627)) (node (lf 811059) (lf 7305586274501646270484) (lf 811059) (lf 811059))) (node (node (lf 14563942549) (lf 774704902110019612) (lf 8560199074089963962416) (lf 14563942549)) (node (lf 135802102669479) (lf 1117004865827602496) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777879) (lf 1130534359763107882) (lf 1777879) (lf 1777879)) (node (lf 8523604031) (lf 8560009908611962896406) (lf 8523604031) (lf 8523604031))) (node (node (lf 6375596059) (lf 8264961094718503436332) (lf 6375596059) (lf 6375596059)) (node (lf 12819316918) (lf 8265105231896812109908) (lf 12819316918) (lf 12819316918)) (node (lf 15101321437) (lf 7010510420318724866056) (lf 15101321437) (lf 15101321437)) (node (lf 3227943) (lf 7453205266386399789082) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3277151) (lf 8560054952304818077732) (lf 1089541)) (node (lf 58827831877675) (lf 8855446060660679245876) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979607107) (lf 1080992561886003306) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076604459) (lf 8781343810401557757964) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10134659219) (lf 102258876825611) (lf 8191327237512327004198) (lf 10134659219)) (node (lf 7583703057) (lf 918836583665762362) (lf 7583703057) (lf 7583703057)) (node (lf 1531272257522515988) (lf 1130514567479771162) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1728691) (lf 7969732111551181389844) (lf 1728691) (lf 1728691))) (node (node (lf 50031738740763) (lf 7527109337371195686940) (lf 8781541992974418231352) (lf 50031738740763)) (node (lf 66524816023607) (lf 1080981565829988416) (lf 66524816023607) (lf 66524816023607)) (node (lf 1558297154224209946) (lf 1130514569895690302) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260675) (lf 7010528442413815775254) (lf 3260675) (lf 3260675))) (node (node (lf 2885984291) (lf 8265060173910305767468) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 9150621005030519259220) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 7969786148149640167432) (lf 15369789603) (lf 15369789603)) (node (lf 3522861) (lf 7969786158045244817434) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074117765) (lf 3457387) (lf 7969849213937586257956) (lf 11074117765)) (node (lf 26941055131661) (lf 8043618185729653817398) (lf 26941055131661) (lf 26941055131661)) (node (lf 182524098199564) (lf 1130525561388253192) (lf 182524098199564) (lf 182524098199564)) (node (lf 15906726061) (lf 7969741114352389636108) (lf 15906726061) (lf 15906726061))) (node (node (lf 14295408787) (lf 1053954470104891403) (lf 8560181056392919564330) (lf 14295408787)) (node (lf 12550824099) (lf 8855392020763685584954) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 1130494776941264932) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 7231979442191768993812) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143888236557) (lf 918820094346887196) (lf 8191264200311683235902) (lf 18143888236557)) (node (lf 1414164371814629402) (lf 1053967664244621376) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832853197) (lf 1130531064717836382) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 7010591492808599076886) (lf 3211535) (lf 3211535))) (node (node (lf 6778363941) (lf 1026915281496997932) (lf 6778363941) (lf 6778363941)) (node (lf 14295867589) (lf 1026938371241181270) (lf 14295867589) (lf 14295867589)) (node (lf 130307497435301) (lf 7969876220142187741192) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359035) (lf 8191327230915257237530) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1155085) (lf 3219847) (lf 8560054953404329705510) (lf 1155085)) (node (lf 103915728511141) (lf 1080963973643763766) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731147) (lf 1130485979774369812) (lf 7449731147) (lf 7449731147)) (node (lf 13503584177088541540430) (lf 7453340366678639755276) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 12282159251) (lf 1035951066443415563) (lf 7453340386469849055280) (lf 12282159251)) (node (lf 9002839869819446395028) (lf 1026922978078392378) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426882133) (lf 1103492970520854566) (lf 66526426882133) (lf 66526426882133)) (node (lf 9187586568371679461560) (lf 6272586621870053474326) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 103914654638221) (lf 9150593952646429409308) (lf 8191327255104513048646) (lf 103914654638221)) (node (lf 12685058221) (lf 963882478899740748) (lf 12685058221) (lf 12685058221)) (node (lf 69825364451407) (lf 6125039683181291503624) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195163) (lf 8781532967083465801750) (lf 3195163) (lf 3195163))) (node (node (lf 1026919682631049348) (lf 9150404814656219037748) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12027736550504384708614) (lf 9150639022727563657306) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131407277777063) (lf 6124985642184786214924) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162439) (lf 7010555469509138186272) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548875) (lf 3211609) (lf 8191327234213792120864) (lf 548875)) (node (lf 7046897701) (lf 8043744285419708792884) (lf 7046897701) (lf 7046897701)) (node (lf 14564237449) (lf 9150639028225121796196) (lf 14564237449) (lf 14564237449)) (node (lf 132506789404901) (lf 7969669056758351577100) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 9961593097067841011718) (lf 918833285130780683) (lf 8560145025396877279270) (lf 9961593097067841011718)) (node (lf 1564839) (lf 1008906380545622070) (lf 1564839) (lf 1564839)) (node (lf 14295916739) (lf 1130525562327777302) (lf 14295916739) (lf 14295916739)) (node (lf 2056437) (lf 8781325800401094754324) (lf 2056437) (lf 2056437))) (node (node (lf 12416458889) (lf 774704906270769180) (lf 8781623053369664536624) (lf 12416458889)) (node (lf 135801968320663) (lf 1008922871206674496) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272277) (lf 1130514568956166192) (lf 15101272277) (lf 15101272277)) (node (lf 1040481) (lf 6789140491931134230550) (lf 1040481) (lf 1040481))) (node (node (lf 1318945) (lf 8043618180232095678508) (lf 1318945) (lf 1318945)) (node (lf 4362592305) (lf 963886876946251860) (lf 4362592305) (lf 4362592305)) (node (lf 15101321377) (lf 8191102041038283653128) (lf 15101321377) (lf 15101321377)) (node (lf 3457321) (lf 7453223280784909303834) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630585349) (lf 3375461) (lf 7453277329477995986980) (lf 4630585349)) (node (lf 10994736881380117200906) (lf 1026919679543509044) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 99740291233317385788735498) (lf 1130484879457419272) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355938164155175485482) (lf 8560009903114404757516) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 12013723795) (lf 116553870213127) (lf 8781695105466144456742) (lf 12013723795)) (node (lf 1466419) (lf 1008908577555349562) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 1130534358689366042) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007253) (lf 7010510426915794632724) (lf 2007253) (lf 2007253))) (node (node (lf 85232590957989897410068490) (lf 837755301054070812) (lf 8781623057767711047736) (lf 85232590957989897410068490)) (node (lf 8120639541) (lf 1026940568519524416) (lf 8120639541) (lf 8120639541)) (node (lf 121510733439179) (lf 1130534361105285182) (lf 121510733439179) (lf 121510733439179)) (node (lf 3547567) (lf 8191120063133374562326) (lf 3547567) (lf 3547567))) (node (node (lf 11208532131) (lf 8855392013067104190508) (lf 11208532131) (lf 11208532131)) (node (lf 15235375299) (lf 9150666041026793046100) (lf 15235375299) (lf 15235375299)) (node (lf 15772442819) (lf 7231952413996934955016) (lf 15772442819) (lf 15772442819)) (node (lf 3375413) (lf 7969822186842263846938) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 8191237164420267802660) (lf 13221798021)) (node (lf 11068262641749675245580) (lf 8633913996089433210934) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 15906480331) (lf 1130485979237498892) (lf 15906480331) (lf 15906480331)) (node (lf 15906676941) (lf 7453250294686092181516) (lf 15906676941) (lf 15906676941))) (node (node (lf 14295474325) (lf 1026937269984591883) (lf 8781623050071129653290) (lf 14295474325)) (node (lf 1387139475112869924) (lf 963872583295090746) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 122610110881943) (lf 1130507971080994852) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781943) (lf 7969876226739257507860) (lf 16577781943) (lf 16577781943))) (node (node (lf 1279039888305635340) (lf 9150539909450900865052) (lf 8560262132181328658494) (lf 1279039888305635340)) (node (lf 105016045559963) (lf 1053968763756265536) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101304989) (lf 7453115184498247565320) (lf 15101304989) (lf 15101304989)) (node (lf 3326223) (lf 7231979443291280621590) (lf 3326223) (lf 3326223))) (node (node (lf 99517413499043) (lf 8855491092258906521644) (lf 99517413499043) (lf 99517413499043)) (node (lf 15369543813) (lf 9150666042126304673878) (lf 15369543813) (lf 15369543813)) (node (lf 9003074083391570215076) (lf 8781541966586139164680) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506491) (lf 6125057710773940551712) (lf 3506491) (lf 3506491)))) (node (node (node (lf 81000833945388945089052676) (lf 837755296490422283) (lf 7453277330577507614758) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 9150503894947532996662) (lf 130304007577741) (lf 130304007577741)) (node (lf 1843405) (lf 1130496974890811412) (lf 1843405) (lf 1843405)) (node (lf 1974385) (lf 8191264172823892541452) (lf 1974385) (lf 1974385))) (node (node (lf 117659959222418) (lf 1080989262411497483) (lf 8781505959779352690736) (lf 117659959222418)) (node (lf 34638441930791) (lf 8855491099955487916090) (lf 34638441930791) (lf 34638441930791)) (node (lf 1549291054346977364) (lf 1130531060959739942) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2056379) (lf 8191048005539336503318) (lf 2056379) (lf 2056379))) (node (node (lf 6936696433977169445004) (lf 1035913684658733084) (lf 8781650087062056714310) (lf 6936696433977169445004)) (node (lf 1564735) (lf 1008918475173527628) (lf 1564735) (lf 1564735)) (node (lf 105785658223678075989245982) (lf 6125057697579801018376) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3375389) (lf 8781541974282720559126) (lf 3375389) (lf 3375389))) (node (node (lf 10847144912192639614982) (lf 918833285130879028) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503777987) (lf 8486529217773582450784) (lf 15503777987) (lf 15503777987)) (node (lf 9076870068535266394310) (lf 7010429357724455305228) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293511) (lf 8781442900588476366880) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 6494001601647080685604) (lf 77978150488493595035746308)) (node (lf 7046832137) (lf 9150548929844295155764) (lf 7046832137) (lf 7046832137)) (node (lf 1908873) (lf 1117018060370149476) (lf 1908873) (lf 1908873)) (node (lf 16175145191) (lf 6272586616372495335436) (lf 16175145191) (lf 16175145191))) (node (node (lf 2214731785) (lf 98964502642699) (lf 7453376409769309945894) (lf 2214731785)) (node (lf 1450033) (lf 8855473083357955145782) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 1130494776270176282) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 8559982885914686996500) (lf 2023651) (lf 2023651))) (node (node (lf 828750302433935496) (lf 8633886960198017777692) (lf 7969849224932702535736) (lf 828750302433935496)) (node (lf 9076626847213796245654) (lf 1080980466318344256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950553) (lf 1130534360165761072) (lf 16711950553) (lf 16711950553)) (node (lf 991297) (lf 6789149499130388987926) (lf 991297) (lf 991297))) (node (node (lf 10625612834976808796176) (lf 954857684640202796) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4765294659) (lf 8855446078252865290324) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976714764448) (lf 6789167505832317108232) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244331) (lf 7969741122048971030554) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483200005) (lf 3506533) (lf 8781442902787499622436) (lf 2483200005)) (node (lf 129204227498147) (lf 1053941277307781172) (lf 129204227498147) (lf 129204227498147)) (node (lf 119860459299010) (lf 1130494775062216712) (lf 119860459299010) (lf 119860459299010)) (node (lf 9224444023324234498250) (lf 7305649320498383061004) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1220629) (lf 125351036977163) (lf 8560081977201117233194) (lf 1220629)) (node (lf 3959873587) (lf 1080966172667019322) (lf 3959873587) (lf 3959873587)) (node (lf 9002984002601856041108) (lf 1130504672277626912) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147495) (lf 7969759133148945661972) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073868947) (lf 981870486714056732) (lf 8560172060188781084734) (lf 120409073868947)) (node (lf 136901614297269) (lf 119855223881792) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610245001371) (lf 1130525565549002822) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260681) (lf 7010555464011580047382) (lf 3260681) (lf 3260681))) (node (node (lf 12013854883) (lf 8855401020266358947884) (lf 12013854883) (lf 12013854883)) (node (lf 55531042021381) (lf 9150566962934502342742) (lf 55531042021381) (lf 55531042021381)) (node (lf 57731139018789) (lf 8191183105831576469512) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506485) (lf 7969849208440028119066) (lf 3506485) (lf 3506485)))) (node (node (node (lf 581639) (lf 3359091) (lf 8560199067492894195748) (lf 581639)) (node (lf 97318390292645) (lf 918834384642506806) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758931085) (lf 1130494775330652172) (lf 13758931085) (lf 13758931085)) (node (lf 1957999) (lf 7453277316283856453644) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626117) (lf 1026938369496236043) (lf 7305739412282139934768) (lf 99516339626117)) (node (lf 1387139475112755220) (lf 9150566947541339553850) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9076798002144061571270) (lf 1130534359360454692) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66527500640313) (lf 7969903248337021779988) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 103914654638235) (lf 8412679153700431380508) (lf 8560181070686570725444) (lf 103914654638235)) (node (lf 9224227824150620029098) (lf 1080992560946430016) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8265136760400524181660) (lf 6124994647185017716744) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3277077) (lf 8191210135125922136086) (lf 3277077) (lf 3277077))) (node (node (lf 125906229502117) (lf 1080958477025542188) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182341) (lf 8486511200076538052698) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616103) (lf 8191327221019652587528) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277119) (lf 8560027928508030550048) (lf 3277119) (lf 3277119)))) (node (node (node (lf 112711552835717) (lf 1080949679992307723) (lf 7010591501604692099110) (lf 112711552835717)) (node (lf 8707709976289488486564) (lf 9150539923744552026166) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16107962572) (lf 1130525562193559572) (lf 16107962572) (lf 16107962572)) (node (lf 16175194345) (lf 8560262104693537964044) (lf 16175194345) (lf 16175194345))) (node (node (lf 14563860629) (lf 1080992560946429963) (lf 8781532981377116962864) (lf 14563860629)) (node (lf 34638307581975) (lf 1116994970625966138) (lf 34638307581975) (lf 34638307581975)) (node (lf 1549304248956297300) (lf 1130507971483648042) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 2007277) (lf 6493974572352735019030) (lf 2007277) (lf 2007277))) (node (node (lf 8117414155484147122316) (lf 1116978477951549468) (lf 8781623067663315697738) (lf 8117414155484147122316)) (node (lf 69823216705591) (lf 8855473095452583051340) (lf 69823216705591) (lf 69823216705591)) (node (lf 15034212570) (lf 7453223270889304653832) (lf 15034212570) (lf 15034212570)) (node (lf 3522845) (lf 8560262110191096102934) (lf 3522845) (lf 3522845))) (node (node (lf 2617548809) (lf 1008905279020466228) (lf 2617548809) (lf 2617548809)) (node (lf 1630405) (lf 8855473106447699329120) (lf 1630405) (lf 1630405)) (node (lf 9076870068535266164902) (lf 7969660049559096819724) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342667) (lf 8781478929385495396384) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335443) (lf 3539291) (lf 8560036937906308562980) (lf 1335443)) (node (lf 10920940896786177097736) (lf 9150566944242804670516) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 50033081294923) (lf 9150666050922397696102) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712016101) (lf 7453178237092054122508) (lf 16712016101) (lf 16712016101))) (node (node (lf 1543675923) (lf 1008906378532012043) (lf 7969903258232626429990) (lf 1543675923)) (node (lf 35737416605713) (lf 1053942376819408950) (lf 35737416605713) (lf 35737416605713)) (node (lf 48933972369477) (lf 1130507970409906202) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056403) (lf 8560009907512451268628) (lf 2056403) (lf 2056403))) (node (node (lf 972878685320429704) (lf 8264961085922410414108) (lf 7969876246530466807864) (lf 972878685320429704)) (node (lf 35737953558581) (lf 1008923970718318656) (lf 35737953558581) (lf 35737953558581)) (node (lf 1794139) (lf 1130534360702631992) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 7453232285785140805654) (lf 3187075) (lf 3187075))) (node (node (lf 15100813469) (lf 1053936877918748716) (lf 15100813469) (lf 15100813469)) (node (lf 13356277955) (lf 8855464092651374805076) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 6789194527430081380360) (lf 7181492323) (lf 7181492323)) (node (lf 3375405) (lf 7969759136447480545306) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000343173) (lf 3457383) (lf 7969822192339821985828) (lf 10000343173)) (node (lf 129205167022243) (lf 837769590544482358) (lf 129205167022243) (lf 129205167022243)) (node (lf 128657491845314) (lf 1130507969201946632) (lf 128657491845314) (lf 128657491845314)) (node (lf 9224444022773874507946) (lf 8560027917512914272268) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 10182981059645083369476) (lf 136347495432203) (lf 7969849217236121141290) (lf 10182981059645083369476)) (node (lf 12148170899) (lf 8633995063081749282874) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587207) (lf 1130514567882424352) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523800631) (lf 8560081965106489327636) (lf 8523800631) (lf 8523800631))) (node (node (lf 981886983818403986) (lf 1080949679992602652) (lf 8191246185913173721150) (lf 981886983818403986)) (node (lf 1531963) (lf 1080987063388209216) (lf 1531963) (lf 1531963)) (node (lf 9224362949183415074970) (lf 1130525565817438282) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244301) (lf 7969786155846221561878) (lf 3244301) (lf 3244301))) (node (node (lf 8338730055520019054755) (lf 981879285223211052) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14295802051) (lf 8855446079352376918102) (lf 14295802051) (lf 14295802051)) (node (lf 1603336999258325028) (lf 7969849198544423469064) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424567) (lf 8560181047596826542106) (lf 3424567) (lf 3424567)))) (node (node (node (lf 106507) (lf 3252619) (lf 8781695104366632828964) (lf 106507)) (node (lf 95119232770189) (lf 1008906378532094006) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 1130512367516958732) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438324327) (lf 7453313345080875483148) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10256777031044682629126) (lf 1053962166686400523) (lf 8560118009296671146032) (lf 10256777031044682629126)) (node (lf 101716973625493) (lf 9150593969139103825978) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061472918) (lf 1130504672680280102) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136904835801273) (lf 8560262109091584475156) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 121506572230797) (lf 981870489130188828) (lf 8560262135479863541828) (lf 121506572230797)) (node (lf 9224227823600260169882) (lf 131949851967552) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701915) (lf 7969669054559328321544) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277079) (lf 7453367393773962166294) (lf 3277079) (lf 3277079))) (node (node (lf 1026919682631049378) (lf 8043600170231632674868) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 56630687883331) (lf 1026940570264436826) (lf 56630687883331) (lf 56630687883331)) (node (lf 108203214755541699262988326) (lf 5534689831825006821388) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3178821) (lf 8560036935707285307424) (lf 3178821) (lf 3178821)))) (node (node (node (lf 112161729912964) (lf 94562295316491) (lf 7969822193439333613606) (lf 112161729912964)) (node (lf 8707709976289488437388) (lf 8634040096878999814198) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5704933443) (lf 1103473178237517846) (lf 5704933443) (lf 5704933443)) (node (lf 16175177905) (lf 6124994653782087483412) (lf 16175177905) (lf 16175177905))) (node (node (lf 12416376969) (lf 131949851967499) (lf 8560181059691454447664) (lf 12416376969)) (node (lf 101717107957927) (lf 1026932871938015296) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384981) (lf 1130514568553513002) (lf 14564384981) (lf 14564384981)) (node (lf 1810621) (lf 7305631311597431685142) (lf 1810621) (lf 1810621))) (node (node (lf 4228128799) (lf 8855247897879028072492) (lf 8781695132953935151192) (lf 4228128799)) (node (lf 11732696719620923932702) (lf 9150666036628746534988) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 6510338137) (lf 8781388844198808289288) (lf 6510338137) (lf 6510338137)) (node (lf 3277089) (lf 8781695096670051434518) (lf 3277089) (lf 3277089))) (node (node (lf 7046832167) (lf 1080962874132135988) (lf 7046832167) (lf 7046832167)) (node (lf 1777863) (lf 9150666047623862812768) (lf 1777863) (lf 1777863)) (node (lf 66527500755045) (lf 5903633720499123699724) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490125) (lf 8560145022098342395936) (lf 3490125) (lf 3490125)))))))
set_option maxRecDepth 524288 in
private def p35470 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1543a58789011e198c0f74cc9811e488c3ca479390ca1e4a62accc918aa316294fc58b09b94a7623592830806497294dc6ed0dd633fc5bb8cfaa5331bb4375843b25061104014806ea52306a42ed81eea51b217c3c35285813202546164cc98496091c664473590be1cd2392c6ef24020a3c94291f30dda3204392817d03164a44658528580c64a628f9c09b251a32c2392c28f19024a14029871f252a1bbc04787490e4a1d748f952998516336294bc143032d4a5637686eb08ce11ac949cce916ee3392948d19919d94a3e029808f24660392946c099021e30da942c09d01464a12945c6ed097a132c2bd8ceca5130b3c8eb8346a50f21ac3e34d398bae176c69c5285a3e2325a941c6ed0dd62ddc21d845118bd4a062ea8c18a4ff026c04c8c34a4fb2d643858b5aa4f7043c61c527982fa060c6494c55848a31523d8c7b1059d49de67485db1a6949d6433873ca4e7492c62b52718dda1bac64b8ca70bb62ddc6514be78e162f9a937c5bb24131a2c904882ea4db1c0c5f4526b808e01ea930d26124c949a64338794a4cf1d14432873aa4cb00f403d52638dde1bac576865b15d1498637a86f301f2486a92fc6f50de600f401f81769397196c4e5525d88ce11ac69a472d8fe2023c396874ea4b71c9492cc749011d495e04783e50e92495642f87eaa4a71e2c41487eea4a3015402b8ce4a49f490402a86ed2496343c2bd9243097a493668685db073a0faa925c6ed0dd6481a924c6ef0d421a5418b8386a4871bb49215247851633ca922c9bd1969490e269857aa4831bb4375846708d648fe6878b771a1948f65bb8d368e53014c39447ad8f5a023a91dc6ed233148e602980dca46f48cc04747298e52023a91ac85f0eb948ce3ae885f0e911ca6394874a8f5b1d34154872b8e561eb2918cc9d042630ca916c06100c63262910c16123ed47fe4328758a3f3023c8fc8730a3e747cc1c349cf909e1daa4e4c9cf0cba27224d4d2250ef11c7e38f92208e531ca43af80dc8e3f1c7c4d486f50de20a5c1458276a3e70bb406e471f8e3e050c9088caf245a26a41348d17051e33c40fe81fb1892347c0878109198a051463c471fa45a26a41348d170e3e312490781fd042647cc67851fd830603724dec15524211c7e37783870e3e3314087828f0d421a5407c83168e3f48b44d482691a2e1bb48fe809b051e33c402a92311892483c17681fb1a3e0c0c08a8c911a8a26f406e87590e3e1de40cc857d0b0247fa918d22d13520a3c6788269245f07f468b522d935248ae1429226a453219c3b352278dea1bc4145827aa44b21943f3522390ce1d1a90cc779033126a64d4920f24320c2c6788d1f03f648861428d16a43f065c90ec08f23f21de290dc0f302e548664d4920f0d421a5490ac28f062d484637786ed027926a61458d0713520a1468b824519ae091c632804700f60a3c6789211008e077400f91f1242a07f40848c48a42f1d7c4278788a42b1bd43798173021e07f462452138eb221943985211866a483e3778386a41b1dec905c8670ea526a6377838713520a3c1428cf11a2e07ec0f98d1f19ae0cd40ef520990d6215a903c451087526f604e80a313794816395878aa4071bbc37691fa83cf067c2bb41df83be006c0f3520186060e1a8fec6ef0dda05ec0be91fca3ff15dc6a451fd992232bc8fdc0ad028147e64328744a3ef011403d51f58dda1bac234846523df34ec5bb8d4293530a3c1428cf11a2e07fc0fe81fb1a96312468f811523de26a28f9c3011a3d274600e802303b926f68f88cae935326a430f861d23e627624d4c6f10dda1bac34e86950d1e172437083c9078227444de89a9087a108c6a151f38e1a27528f8c6ef0dda05028f7c70b0c3a1c4c4eb47c38d5e0f1c2a884b28e5f1cbc3e151d7a3ae1f1a8f6c6af09fa1b920dcc1b703721aa28f5c6ab0a22186437051e981d60c5a8f3c1250299218643091e590d21ec28f1c6b105720b928f0d1b10049477e15289c4a3bb0d9406691da8f7721ac3dd51db8d560aec19d82e4a3b31abc24584ff0aa6033c25a51d790d61eba8eac47d094d474e15881ed05f5216e42d868aa3a31dc4402c8631009205e40b886b0edd47168e289c70e1a11d44e251cf903a20b43e751cd9006472e4358816a3931aac30a86e0a38f1aac31086e0a38b270438789c6a3871dc43d9c8630f65470600f80210b651a4634b86910a1a1b828dfc6ad0b921bec25951bd8d7e0dd417d51bb836606c48dc4b7f86b20a2c8dc44d189a6134405a4b79874e10da5bbc3a7087d181e5bb85fd0c0e2de25bbcb7f0bfe2dda1aec6ef06c60d728dcc6ef06b946de2698572a36b1fb42f4c84f0ebd17862f085e90d5146ce1b082bb05c546c60d981b50d5146be375843ea35b1b8436386c907e946ae34b86a309b546a636386e69043219441051a793460d8c55c46e98a2e1ba28d2c6ab0dd1468e37586ef15e5137e06281cf0049136626f869909b146862c98700a33f161c380519d988a1484623519b87ee13628cbc3a1232d46662c78576a32f112c21b519583b6074c01251938aaa0dac38051918aaa1c02418c8691061463e2a68700a31b108c294518b816604ea5cbc6a30d3217d414885ee971b2e345cb84e7177d2e3627484eb1719462624784910049461e15b8371068946162ad84830a45460e0f683250439) (ReplayFast.packedGroup 6 0x33623f8c7db0fe14bb61be81290fb220a43b6486190c24b2a933d267011d4bae3a3808ea5d300ac0288097028a016c3a980baa5cf33cc1a08d0aa5cb0f048ca52c58dd61bbc12b8240a57b06bc0ee52a380a20244036805b24631cd439f522b81460372667c34104513336241855b0a4932762ad8bf498d3018c11449d3993a1f1c08089d3199a31a2512ca25011d333690186f50d421a5437889bd24564b9a634c70b18d132764e9870b19391ec643487b0995b47c40548178993b3274951810124061f1c3508695195a0c5466682850426332a656c9d324621f1a64ec9d302021f1c37a868f0dda1a8437586ef193a4b140ee8ccf18d204f40a982e5066e32b2667c70b13a5327637686ef0032050251bc299053a2d5a4e9c1010f8e1bd434786ed0d421bac3778c9d027a054c4e98a3705ca0cdc95e49d3820232744de86eb0dde2bcc95192030f8e1a8434a82cd25ca274c96b92e9199e0c52974c6f50d421a54378831d254a0dbc973c31b05120a0c13d52e5a3e2006400f89bd24061a8434a8243258e077462a8ccb050a0a0c18d52a382021bd434786ed0d421bac37781c12546327409e89bd02a60ba496b8a37038a274a951c70b0382040437a868f0dda1a8437586ef18d204f44de815305d24a8c0e292d7133f274c388899ea5af1bd437892d584fe4ac6140827ca5471bac4feca370e2227f2634cc9d0f8e040402c8c6924630ce43758cad8e222d6264ec7c70202016463483390dd64af2634d203255a045a3e4c8690f912856028809702fa065c06e8917a46a1df23d4c84f0f31040650a8c9b020231a43d48105020648c23d4ca151936040463487c70dd6324c48b92a31866042408580f3193a31ec10a8393195a1ea459252a38f8e04046348a15122e324c64d86eb0426085c0fe8c9d195a325c08680f5060231ec64f87a9071a2c9248bcc9b05da12f40758c7b24f2014c071875910ca1cc49518c330426082410b81fd193a32546568c97066a012c0d781e3122e17140178ca0a54703ac64d86a10d2a0424958828f062932a65de840309b92ef6376857a946b1bcc34a86eb0d3e2ef250ac285020231a43e386a10d2a0a0c18980f525a925c63cd88290e851ea665484c70802328a080c7c705da02dc50a810101f6043c63d8c3300a600ac3d48c9f25aa0624951875910ca1cc448b82831935245e04c805a8f530c0414292c08203040464d86f50de602dc0b98a150f8e0ce43d48c6b25c6325448b8283142a325c96a81f701fe30ca48bc10114691ea6375893d0e2e25c2080c6f50de602dc0b98c930f8e285419a831d0dd61bbc0808917127a24b41c692a5193e07cc1808c968203324c37980b70f8e285419a868f0dd61a7c08084b50f520e3464f83010606325c08c8b1583fe105c65647a9962a27f2080c0b718d6324c04d87c7142a0cd417686eb0202045463d92791866014c951820903fa1d6464a8c9710ca011c18081af0f52327c0ee838d04860aa450ec70d16b5285605b87c70dea1bcc3758c9d142a0cac1978a1d25ae05cc5ac893d0a2a2c5605c8b14a5c709a493552d7993a1a8434a811101fa30cc18a8213146b0a1464d4a1d8d1e1a5437586e516b1285605b86a10dea1a3c17286eb142a28d43858a36942b1bb43758a1d146e1a3c34a86e50a12146c50a85750aca32aa968c37325494b0664b81fd19354afe1e485c8a5131ed43c7c8550f1d48769608c28a3471a5434f84e101fa135a54ec019007a05e409f4a7fa43a066a512c84f0e951f1e3e392cd25ad1f1e37586ef0f8e468c3888ab48f8f1bac3e38a650f8e1bac37782b714fe2a740e08387144a0c7495f928913f94afe51286eb06764afa512cc9f0dea1a3c37686a10dde3464512814101520b92667c2850dea1a3c35092ad23e226f4172801f0032489c0ee4bbd8b0213142ac84db0b2e2ef2392c72519b52a7637a868f0d422a7417486ed0dde0e1c64f80c5019a04fa54eca7f0f8e1a3c34e86f10dd61bbc512838713fa3464667833d03962d1c2e5861b0e1a2d5a512c68f0d2a1bac18e8329064228d4372851b0e1e289253fc7c70dd62d6a3e3c68f0d3a1bc437586ef070e29fc68c8a9d056e0d1c3e3886b0f5e1c5c968833b0e2228dc16781c1039630442e5861b259d4b46375871118512ff638e8bfc953b1bac9684a7f8dde0e1c34786ed0d2a1bac18e8331064a2a7454f8a850dca142428d8a7f0aea159469552e18e9a023a96fcc9f2406322a96ec2b305a14b6e1598346a5b31bb437586ef23462b545788add15c62ba42af85ff1a8d4b3637586ef25a64b348d152d78dd61bbc9698ab4a5ab325c64f86a10d2a1bac3778c7b06360bdc52792d38dd64b4c1b8837716b54b4e3758a9f06e62992968c711153d4b3e38d8c26a59b0dd452752cb85660b3a964cd2708ce34ba963c6eb0dde0904962c01f23e14b0e0548140a5831c545fe52bf8e162d6295ecb5b25771c5c61452b98dda1bbc0548159027d4ade15b8377068d4ad622b807e8ea71d4c4338732a56732643138ca6a563325c0fd8c9ca33b4674619529388d2119494952af8412331a956c0a923e131ae63592ad189a051462852ad8296051c6344c6b98d6324c0a48c52a5571bbc19c8386a5530b7c0ee52a7997e05f464652a585664a2293cd27918f605ec63e52a381ba028c04f8c68a543)) (q (ReplayFast.packedGroup 6 0xf921c7c0731a060a241c7474da70601cc6a48d3f0e9a026468982851a560a04681862706820a0c37586ef15e602646898d4919da4cac996865d0bae351c577532d8d3a1a5437586ef15d210042f8532b99da352434e86950dd61bbc69b85f9245f176c574474d80e634fc3a68d2b245e49ce1478ceca45f01cc1bfc28506fd1d369c180731a921d3414493451a0533e6117801102511d369c180731a92119c030818500a2023c3a388670f2a33b43a68d030c4e0d040d4822e8e9b01cc1c7cced05020dfe0fe8d1280e74e0c1c7807319f20dfc3a68091051e4cf23a6c07327060e3c67c837f23ea061c03080510dda1bac047874510ca1cec3a6828f1a16496c99e474d850633e21bfc18700c20d04141922f0dda1bac21f839500460a0c1118b7723ea014437a86f10dde023c93987490e961d34384885f109e20a43f587d710a20e0c1bf924b04f6264c996866726560a84686532d85da174c0f8532b80a20f92939d1f500a2023c3a288650e76345c37686eb266a496e123934f26a933e6039838f270633e492d8091267a0a14917525ba7060e3c0398cf91a5e1bb4375843f072a2ddc8fa818700c20144047874910be1fac93982852702496c2ed8cdb0e4a084c66f5273a70634bc0289357265a338a67cc6ed0dd610fc1ca869516ee1a742fc822323ea061c03080510dde0dbc1a0829519f2023c0489283266a1c2457685db24e533e634a869d0bf2061c37586ef0e96213c3eb8cf90e120e0c5768af30cb22bd40f68ce50baa1a046774cf98e96213c3eb874910be1fac34a869d0bf247d40288cf11a7633e42b283e299f31bbc57681ed070501ce0398cf905120a3c67b4cf980e633e4145828119c64a660fe8d0a9a5f1c7c6974cf980e633dc142937c80e70e3c9c191f5030e018402886f50dda1bc4375843b087e1104011801d072a0e840398289050633e4679802f01324c5404780670e8a09ec432873b0fbe01c41dd8c550b6a0782039c38f0dda1bac21f80230dde4cac140824100e648be925937e80e7090c9c186950dd61bb41c78b770d3a17e421d91f5030e048c37a86f30dde1a7c9178709249601cc5798aed0cb22bd42398ae10ab62b3c27084d701fa03dc0ba8c6b125d01ce0308051011e1d14432873b0dd61bb421d8441024a01cc94c8c5718b6176c9c5522fa45e33c2995d3831a0e4cac0489314a6ab00a4038532b8e124e0c8fa8061030e0144047874510ca1cec34a86eb0dda0e3c5bb869d0bf21bbc9aa8cd90bb62bb4092931500524d3c037438f8a420e3c693828f050a4dda1c7c521271a33fc9c18d4323ea061c030805106821c2499582831a1e0264047874b109e1f5c1c7837ea6574e0c2908d430e124e3467f834123ea061c030805119d24cac0478097197e4e3c17b82ef270d4e3e1b786a10d2a1bbc52a831b01f60c4a995c52119d21c241a081870e96213c3eb932b07054e369c191f500c2061c02885210502343c04c828919d2350c1458d270e124e2c2eb9277080235029c5c08f0e9a20a442886730ccd4dce04c9372a713350c34e86950dde17e493b8aeca6574cac17b82ef197e4e1e9ae80fb1a354e0e9c182870522344c9c2c1fd19d94e0e14882870a42061c03086ed0dd64de45bb843b249610fc1ca937f08e21bac33685d324b64e06672933383fa343292dc05108d2496c999537f8132024462d533380a24cca9beccf326f707f466c537985220a1c9bbcd0f26eb07f46745373850a343a9b8c24726754dbe25e80dea6db35242658c9097731a7c34a83db09c21bb467b8c831a06341c265870917714dae9258c62a67b34ac62e852126794c566818c590a424c529b4d26d1a4d4d9e6458c8d26cb4d0c217536380a24d86003805aa6631d2c427882719ee33ec6598d031a0e1c242b5858126614c463849310a6bf1d3c047534586821bac3779344a6bb323c2908c8ca6b732442338c8ca6b34a6c2338d06a3df1bb437591eea6af1bb43758d231a562ddc2908d26a6ab4a6c2908d02a6a7000c02d53518996037a9a7c44108754d3602880dea697274c959d2b3195d10be313842ea61b4c346505349897a4d1e05180dea68b189c3828af2a6870d040098015025e109c117534196ee34fa92ed25d1a76118c6a1533f8e8a023a99ed24b1a4d4cee1c6834113194ce668a85e51a194cde5bb8d22a66b492c632523da47a34fa999c7eb07c94cc61ff8d00a65f1bb467b8cff0e1214845f2532d8bb60f92995c70906820e441bf53058c4e2b52936c62724d94c0e37686eb08ce11ac9824869a606023a42cc86910b21a2a994c85f0eba48aa993c4db07fe1382983c6ed0dde4c1c1b8837515b14c9637686ef14ba2cdc1bb8aaca6470d041be5321897a4c7e2be8574a63b341c9628cd6a637014402d531980c6017c032931798b24c569258cfea6271c740cc53118c4e34fa636c0290056315c95c8c6ca61f0144986c02f00b54a4e37686eb25254c2e67b82f119e94c2669382f11a3547d623691f4a60f1bb43778a8906e6291a6a3c6811a8d4c1665f8b7719794c0e3a59301909e1f5a97fcd0b05ee321297ec68105594bee051818300c60d0417b812924564be691a8768a5ef4b3455a5223802e023c9118720a5eb1d3411492f390521e6a962c1b125894bb60c2806125d91f8e42f87e2a5e306c413d52ef8502) (q (ReplayFast.packedGroup 6 0x15ac6768cf10e122b641a092ee8ad706140308051050e023c3a5884f104e1d1c43387f50e8a219439880730dda1bac377939707b62ddc8f7856b06822b549888ad88ad70f6c9cc856b05024a6a2b5c18500e61c242b7856b050215f403980610dda1a549b1842908820ffc23b8d01238e13a45f651ef830a0184028808f0e8e219c3fa87950ece01cc93991ef068206a49a18429025a08a4220806b0286090c0408c64a72f01cc376869d0d2a1bbc2fc9249272e176c5698be506824e6e38493998502340a675c7090ade2f9426185d519d6104c677539780e61bb43778d4924e64e4e1a0870715b14d4e3f4927990ce1fd2936d353025d492637686ef1a6e34ec3848ad906820a0467d523ba4da33da2b7c7090add483e1ed83e307d20e541ce91af24ee350a20fc28119ed01ce039841f241e025c04c938b050a4d22907d20f051e483c91d841f0dda1bac6918b7705224b249c9520f8dda01cc2bb857b097a048c9cb865727324e6c8cc858b241e490c93c92490e4a4e7c0fe9240a7431de40ce539f80c20144047874910be1d740fe8c85273b028c9a6520f8d2a1a7c26e80eb241d4e6e1429399a72e195c91d841f0dda1bac691939316ee4b229cbc41f1a5e4e5c1498d2ea72f01cc20f86ed0af615dc91d857d097a01843758ce31a464e2c5bb9243051a05ec6938c8b19ee4e4c21280a303524d343ac875f10ca213c3bc87990332049411753958a0613729c9d23b00e61bb42bd84bd083e01840288d232486322c05181832467023c91980dea47701cc376857b097a107c030805124760a44697828f08d64e2c0bd9391811e1d143a4886510be1cc43f5805b000e0f8a91dd23b083e01cc03080510dda4e44697846b266a1fac42f8749011e05ec9a4919903fa32c29c5c6ed27154e469c8846300e61bb42bb841f0dd60a4c9968d26a72348ec03986ed0af612f403080512722023c3a4885f0fd60f8c1ca839d235e4dda9c8c41f00e61bb40bd82932717466465c523b8506107c039806100a20a1c697846b266a1fac42f8749011e05ec91d828519714cd623583db0dda15ec25e8051266a0e541ce91af24ee0fa28d7c6ed235d4cd62359334a4c7498c579865d15dd498e377926315d5107e03986ed0d421a5437586ef06de107c04b809901224d2455f834127160a0c9419199197e32f46589243050e0c6c63e8cc505ee189c527538b80e6107c04b8091272202649a48abf06820a0c925938aa7231bb48cc8c52a7170f6c376869d0d2a1bac37782870bf2466465f8cc51962189c91753498dda466465a4abf8dda46641408cb2942b0a04683441f883e1bb4375933300e5107e50a8341030a01cc03080510dda4d242bd8577097a15f49ab841f1a6a490c64680a301be1d643af8865109e1de43cc8abf233232fc0ce838d0506343a55fcc8d06de1a8434a86ef19d20c6c0d482f7045e295433081fd1a860a1c687441f80e628549a493570dda15dc2be8341030a018437586ef08ce107c2128abf27160a449c687590ebe46642398865109e331457787790f320a0c0ce822d0542345a9c5c6eb0dde0dbc350869527160a1c92e938119e2490c17b831b149d4e2e1b786a10d2a1bac377938b271f490c18d92f6a7171bb437586ef1a1a466465e9379871a2ad29abc3db08c64de492e5349942a0614039806100a21bb4047874910be1d749ab938b268a34d4921934919194e2e9ab8061030a0144047874910be1d74039938d05224e2a9c6c6ed0af612f4028934727014e2e37680730aee15ec25e8061030a0144047874910be1d74375936b06fe4e041439383270f11d4336538383fa4ce61029338a70334ec9218c9086ff0614030837ea6af2854030818500a2023c3a4885f0fd601cc3769357268a15ec25e83e307d20e5c2ea8d31081635029abd38126ae0a446a15381a7024d5c9bb5381a6ae0a1c6a15357942a01840c28051011e1d2442f87eb0e8e219c3ca876700e64d0c99a4a1580e6285499ec6ed0dd64cce2bb932d88de10ea50ac74d142a4cb4235846726b20a2494a81fd0502343a996c18500e6018402886ed011e1d2442f87eb0eba4cb41448cff267a33ec921934919054cb650a807326ae0a049968073030a0184028808f0e92217c3ae933326d701443768ce5248632049a4d3490af54cce028808f0e92217c3ae836f0dda15ec25e9333248607f49b0c05125fe038c642532d830a4ddc0308051011e1d2442f87eb0dda0e74996535780c20614028808f0e92217c3f586ed19fe33649b08cfb24864d5c641536180a21bb41ce85db259b4c741f54a1580e61d341b786ed0d421a5437586ef1a0e350c1448cf126c249742129243063632448cc92cd01460bdc6628a4f024a28529b0cd07051233c40c2806100a21bb4047874910be1fac99e8d3b248632449abc57b01460bdc9a7c4bd251d4cf61ce933580a21bb4996c3e3263b12f42bd52739a0e0a2467881f726391d361488287051a4df21c7c74d08c60e3a3a6c28d19f50e3e1468cfe86ff028c17b928e80e74e0c039874d071e351c695837f24e5351e9968061030a351a996c09126d5351e6a486eb0dda2ddc69b846b00a2023c3a288650e76351c689924b24b6318a6a3c6eb0dda2ddc6a48d3708d60144047874510ca1cc43a4885f0fd60a0c6a48d3708d6014467685db26c2) (ReplayFast.packedGroup 6 0x49cc313920f233232fa565c6ed085a1bbc039856b0682025c2178ad9198a46643838d48957f1bbc37680730ad60d04217869d0d2a17e4569842f0dda01cc37586ef15aa2b6432f8cf1085a025c66286a10d2a08040f68d1f148e285607d831a8ad701cc2168099085e025c50a934919e60a2466d93370ad5285620f8283085a4bbc04b8abf085e2854039874d24920a0410284011a091d36376869d0d2a0f6c2ed85f927362f92217c42d01320a1c1488cdb085e15ae686842d013208142008d14885f0a1c2168099085e342c1a0829119b60f6c2168099012e32d49a480730dda1bbc1008d09234603ec9968aca885b15ac216874d198e1c7c147856f03fa4a52663c2930e992ee668784651a251d36216856b00e61bb437586ef0e9a2ee48fa856f198e0d0456a8ad90cc235248cc8cc519a30e345564cc7885a2ee48fa86ed0dd64b246958b7719a12ee61488bb9248e331c5dc874d00e61bb435086950dde0d0466b919924da2ab418d838d248632f266bccd7270a2ee266bc42d177207f49494cc797721d3421686ed0dd6118c2348cc71a564ccc6934cc7885a11a4231856b00e60d04663933d26ad331e11186f50dda1bc43778d3f249609ec6318be9848e263a5dcc2910ad6342c21680730d421a545dc8d0d247e11946899243063649b25dcc42d0ad6118c2348d0f267a344a3a6c42d0ad601cc37686a10d2a1bac3a691f50ade1c94235846726b20a243fa919919a24c0c5bb92430636349c4ddc38d26491fd637686eb24791c96683828903fa33c22b7d2411a2d10be1468cf2885b15ac4dd842d085e0a3c392442f852610b64dd807300c2014437686eb198e2fa4144808f0e8e219c3b387950fea33ac2b78cd7177234bc6918b771a4e189c217842d00260054220812b0456050c1218247010231725dcccc700c21bb437586ef06822b54097812d0022028405181430452090c123824525062ee49b392730c4e483c9218d3499af15bc6758cc700c201444dd808f0e8e219c3fa874510ca1cec03986ed0dd6335c6978d011a4e492c92d8c5c99af15bc6758cc700c201444dd8be90512023c3a4885f0fd61d1c43387f50f2a1d9c03986ed0dd61bbc1a08ad515b204bc0968013002202840a182290486091c1228bb924e6197c9668d46977331e46328cd7009601ea2b7cceb198e018402889bb0ad62fa4144808f0e96213c413874910be1d7403986ed0de2341c67b9307177233ec2b7857b241e1c2420086831a0a19c45f5456f9a0e01cc25e923b0ade483a983c21319e92ee65f4828919ee33ac6638073177249b6983932497730a2403086ed05da0c145dc8c830af6028c9a74ceb85222fa64dd924719d6331c030805117d2023c3a4885f0eba15ac03986f124da33c4672936b26c233b299ac07b18c933ae4dd924700e62fa434a869d07b617e4663806100a2023c3a5884f104e1d2442f87eb0dda49b4678933519d633b2936c1fd13752fa66638be8a48f07f46714cc7830a05ec9c58c5e97d32fa44dd807300c20144047874710ce1d9c3ca81fd19c60d04097812d0022050c1148243048e091462b926b198d2fa64dd828d26f526ee2b580730dda1bac93693411a2e0a3c66d89bb247e2f9e1458cf30c4e2fa41008d0925562f9a4ddc28f19b6345c37a86ed0d3a1a5437886eb0dde0f6c2ed85f917c22b4c92382230c4e089c68789bb249609ea9a0c29324db15ac039806100a2342c0c293471a2e023c3a3874910ce217c3b387950fea1d749368d0d247e4d04144936519e54d066858d17030a01cc3788cdb2682344c9b0c70926c2100434153618dda1bac5f4869d0d2a2fac32c84010be22f92936c56b1a1606140308051268e023c3a4885f0fd601cc9368d17266a4cda936c28924d94d1e2b58d0b030a0a34936d26d19e54d0e1a082f7148d48fe37686eb247d1c9610981fd0e4a337a9a0c6ed0af6134c25e9360a66f0f6c34a869d0bf21bb46858cdb1a2e344c38485db17c949b603080510ad6023c3a388670ece1d144328731044601cc973926ca65b344c2658c84a6231fc41f153059a1649cc68b456b850615aa939c6ed0dde0d043848ad8a47712f40288cfb09a64d1c641520f8dda1bac3778d371a0635245bb8341260a34fa6a3c07300c235246818d471a0234fa8f7c917033934061ce842e98bf06140c38d2a8ad70a1403986ed0dd615ac62f828725922f8c99b4c5f8ad601cc03080510dda317c695938b02f60a1c2bd8be3097a023c69187492486217c645875d2739317e2b580730dda1bac1438d2f17c6348c5bb8d27050248ea5f1cd2f19c61bb434e86950dd61bbc1ed85db0bf22f845698be50cb60a045f18cf70556089c4dd456b80e61bb435086950dd606142b58c5f0aee0a1c2be8d0119a22ddc921831b26b64c1c8f7929505ee2a243308a84a3df1bb49c691990eb2331443293a099a31bb42bb86eb19a1340637685770dd60f6c668d32d24b9317e37686eb050e47d46a4846b08ce4d04924456b830a0184028856b050e023c3a4885f0fd61d74680933526d615ac0c2806100a201cc143808f0e92217c3f5875d1a024cd43a288650ef21bb42bb857d0af612f4350869506fe466462f9243063631f4983819c98bf32f40cc81f70286051c66892e318bd3406376857b097a0144907938c8ad701cc37686ef050e)))) (q (q (ReplayFast.packedGroup 6 0x163c64945e58dd61bb45bb80730dde1e2437586ed0dde1794266807300a21bb464d8c7b245a32bc04c846b011e1d2442f87eb235e0e541f184bd099615ec65545e580e601449018c9b245a32bc04c846b011e1d144328731235e0e8498641e785ea079c02d44cd82820be6010843e83cf01cc8d7802123e24b0202dc07313a617940f3828919ae480c62e85e503ce0a2466b86ed0dde050405482f5191e480c3fa805100b2016c69a8c7519fe00ac03184cd011e47d417c8d3e899b0144682405b8bca079c1448cd70dda1bbc0a080a905ea323c901805100b2019402d808f24ba11942338d4905f315ec8cc84cd0231016e03989d3051201443a288650e620be4313805b18dd0be63a288650e62014463c805b8056016a0f3c2f500e61bb420f920324220be40c4817f085a079c63e42f985ea1fd417c9375247d0be62f282f50fea107c17c82230fce15bc23387248fcf4b1c12180650dda1bbc0a0809d2422050c647920300a2023c3a2874910ca217c39d875d0fce07f4636806d18ae097c95747e780a232145f08cda85f31bb4377814101520274908814324061f9c56c82f88feb179417a807313a61fd41448cd72406323c62e8cd70dda1bbc0a080a907b649740288bb919d633fc63a80630056023c682c74510ca1cc402d4ceb8dda1bbc0a0809d240601cc4e9805100ca2f9c047874910be1d74638d36f0af531961c681969773335c37686ef0282027490183db24ba01cc4e9805117720194047874910be1d745f38c650c4e4db406f4c6580a24d446814be797ce32425dcc05119fe323469f8063099648ca46ccd0f19e6189c68b47f587b60bd420f9203192a0bd420f86ed0d2a480c1ed869f18a2179417a841f2406323c37686ef028202741ed925d00a22364047874910be1d7463885e505ea107c90186ed0dde050404e8c8f07b649740fe87f491b31a7c34a83db09c21a742fc80651a86323469f9277099623623facd0f25fe32149968065251d179614882f500e61bb420f92030bca06240bf842d233231f22f2c2f5083e480c64786ed0dde0504146809d00a217942bd84bd0fea33646408ce900c6037c3af884f0e96319404747f58dda17942bb86eb270e1fd40fe8bb899430bdc0724c658d421a5418d807313a610949364bb985ea4ce22f2c2f50fea107c90186ed0dde05040108bb919b6339463285e5042e33ba5dcc2f50fea107c9018c8f0dda1bbc0a0809d004207f45dc4c658d2a1a7c1fa83ff09b52ee617a8d0f1a1a4bfc6428bb900ca4a3c9c184bd07e91fd614883db0fea480c64a82f5191e0a346329376992b01cc37686950d3e06240bf842d18fa15ec2bb858d09b9323e04b8099248a4dfa632c39d08c6019437686ef028202749018051011e1d1c3a4886710be1c843ae937d18ca31c6640928b01bd319637686ef028202a404e80510352005c01581fd18e131462bd93950aed1fd614882f5083f01cc96042f580e6274c37686eb0dde0a1c17a8c9f1a5e0504010841f0c4e1d6621f8d26883f107c17ac28300e61bb437586ef05ea1d645bb8789887e328c01081408eb30bd4143807313a6014437686a10d2a1bbc67592032422050418d8143013a02a414087f50af612f456c8c510c4e33a469a8c8d18ea06a426682f7005634f407087590ebe219442787510f1202f40f784a30bae34c41fd8d4098a3480c67f8c8303121f9a56cc6ed0af6324463c8cf11a76062401584cd18ca35143ac88650ea202f425182051a660fec6a547f585021bb43778141013a480c03989d300a210b417c87e725361fd46748c8d03521c2417b8a5501ba089c3af898b109e0aac3c48aa30cb207ba3f3c6ed0dde050404e920300e6274c028806508ce189c66c8c8305ee03743af884f0e96023c04b8091196626f462c42f980e610b437686ef0282027490180511a0e3524632806323ea1d7c427874b15b2023a17ac28700e6014437686eb18a215ec25e8c8f083a10ec21f844100420e541d091f1194232bc64b9271005e11ac1f587e70fd21fbc432886710521f7c390878b07760ee4140807313a61674028922d193206a49488017040a07dc17c82f5090249ba647c6ed18a215ec2bb83db050e1a5434f8c8f24064e52647c073192e335c96281f71929314634a82870d3a0f6c2fc807300a21bb4375842d191e107421f8021072a47c46578cab24e211ac38483e511ea1fac42f8749011e02449258c50991f1a54143869d07b617e403989d30d421a7c92e8ceb24060c6c27082810ad6018c682862724ee34fc6468709191d341637686ef028202749018073085a32449b68cf105ee4a3c56cc09701222b62675c28119af01cc9a54cc780c64a3a647c4cb179515ae34a869d07b617e46818abf0ad531960288c9117c233c262ec189192232345f3c62719052f8617b80dc95b333144de8c64957f341c2ed8cd88ad7341c66c8c830e120bdc54c442fa44a1cc2216c189031a323c9018caa80e71bb43758073085a0264217856b26fe492c9b982930e3e0a3c5f38cda8ad70a14217c42d0132025c039842f0ad62afc9a493051a252afe141856b00e610b4048842f012e1bb43758abf271631746978d2b24964da2565cce31a5e1bb434e86950dd617e469185db17c12afe2b5822300e610b421780970dda1bac377834115aa2afc1ed8b771596) (ReplayFast.packedGroup 6 0x1bcc69f85650abe2aac55785030b2d066e03486ed033646642f2891b10fa1c7c3c5891b06821bb48cc81850a42079c43387d3084e0e240878d1c884f1bb48cc8185264603e421341e780c21d9c3ca896d03cd1c7e376919900b61c7c623487d868201a40c280610dea1bb437886eb0dde09ec5128899048e02544c7887d132214842128ced011e06a497a4a2580b61bb4377919d17d230b248dc6ed2332229602d8c3b0fea344a2f2c6ed2332340c2908789071f016c93d419b80d2061403086ed0dd61bbc0cd8cd919b632c41a0838d0136229455a8aad084a14840478ced04531d142bb88650afa4e820cdc0690dda01542f285770af615f425e891b03360d0455f8a25071e2a54565822905462b4a565c6a10d2a1bac3778463084a4e3c65e422983520d0402a818500c2023c1bf8747045231f254ac6eb0dde0e3454a4a2580b61bb437586ef186a0e3455a8a2515592afe03480550bca1bb42bd85770afa246c0cd8341097a016c61d8cb5071e2b2c55f8ad30716064c68492fb01fe3212569c6eb0dde2a52565c6a10d2a1bac3778463084a4e3c6864abf80b630ec0d4834100aa0614030808f06fe1d1c642822990ce1e54114824324c1066e37685770afa15ec37586ef19e632cc1c6809b071e066c54acab5144b108c2378aa6871f1a8434a926d01d60c6a0cdc18500c21a8434a812503361dfc427874b011e10941c792d324860c6a48dc4bd00aa061403086f50de61bc437586ef04f605d451283410352246c5658a9518a6091c04a8991045210946644a95952a0d0456586f50de605d437586ef071a026c99d8ab5124a091c2128c6b06fe03cc6274a9580b61bbc61a93711859246e1a084bd0dda1bac3778cb518b6024c0a3892d125e24a4492842506ea0dfc48d80eb190928960c280610dda1bac6798c591966051c04a838d033624f449b877f084a28923ebc74b011d179602a8069030a018437586ef152a2af4569834115b22afc2908cc3071a026c55a8425011e1d2c42787d726460bbc2f28426957f1a8434a8abe95b31a8434a8d1315ab148455fc789157e49b2569c0670d421a546798cb3262a26ee4dd8789157f03fc18d4abd8dea1bcc37886ef04f605d455e8341157e2b2c2908cc326e2318a565c6ed0dde2ab44c7838d048e314a55fc6ed0dde32d462d8d13028e14844944abd8dda33cc62c8cb31a06051c1c68521126d2a5602d86ed0dde30e461d8c35233a0d0466849d38bea19b24b6c24324ca48840a18c77014204a244ccc630feb14843c5c10f0f131a8434a831324d91d3631392f68e4b015497d442d8dda1bac3778a4f148e108c5204069850201a2093d26700e101a634e86950dd61bbc0348287020206140c18c5f1a4e338c67b8d2f1916490c31385f91a462b2c2ed812715d101a6916805b085a0a1c08087890e4a01a42018c3e80d31a8434a831b0dda1bac377834100d233a46468d4300aa06a405182f714aa293c384865f1a7e07bc2bd878b097a20a43b080e480d31a8434a831b00d21d3417b93451921109e290935d05ee33b2034c3410dda1bac3778899148e293c212852117ce189c21380a319e235240d4857b097a0dfc072875f0eba213c42f87270f321da400b82290252009c034824302864cd2392c789050e04043508695085a0c6c02d869d0dd61a7c2fc8725187e349c6718d231a5e322c2ed862715962a5429082f31a56346408a84dd17791c9634a82870d3a17e43c481010d4210b418d86ef06821c946748c8d1a8649dc17b8a4c8e4b1e241438101085a1c9437686950d3e31423f3c91b06ea24923a6d34519e11c963a687248f130a1c3508695085a0c6c02d8c3919ee336464182f70806341c34e869519f617e455f870515311d6664082ef190d1c9635086950636016c37686ef186e30c461f919d268510b6216828702021d6420187248eb31c9407c86950d3a17e439286f50de61bac37787591a4e338c6918d2f17c6176c3138ae9024a486c4b647598d2a1a742fc86ed0dde0d043ac8ce91a6a350c9c485db0e1234fc2bd8ab306ea03ac526475986821a5434e85f90dda1bac377874d0aee105c3ac862715d234e467285d519dd1d6634a869d0bf21bb437586ef19e234ec6a585d915a62ba4211846f15791d361a086eb0dde1d343138af30e124caa3a6c6950d3a17e469d8d490a42105c3a64101a56604023abc62724c51d3637686ef068249cc5698cf10bb2352a392c05b0dda1a7434a86eb0dde30dc61f8c4518920d043138ad5233a490c2fc922f18811c7e290805b0dda1bbc9c98c3e8bcb03fc68e442d80b630e407c8cff050e341c2338cd900aa016c61c8c99245a1bd437986ed0d3a1a54659842d011e024c62c803d082e100c2f88d39265e340c2bb846f243601f2216cd0708ce336402a86ed0e92217c3f5842d248615ec67d84bd073a2afc1f5442d9a0e119c66c8cf71a0614843a69330883f33a41778d1a83cf08a400881a9025e33a42908cec80e7213c3ab405b80b60a3c03986ed0dd61bbc26681e7083d01ce02d828f00e6274c0f3805b05160a4c46c871f26fa189c9ba41e7850a016e03986ed0dd61bbc02d8c9f028200843ac807300b6274c0f38ce305eb0a2467b8627052234ba0f3c2f52532016e17a80730dda1bac02d8b7703ce0a2414885e502fe10b42bb8c952406)) (q (ReplayFast.packedGroup 6 0x26c1c6808f0e8a21943bc8197028648422b5d26d02461f1c21280652406079c02d86ed0dde30dc61d927f186230d417b8189071a023c3a2874910ca217c3bc875d084e30bc0549297027d109e04f80dc83370a0c0cd441fa572105408d419b850204040cd812324061a8434a831b0f8e109c20f8d26884f1bb437781410032007c9088153137a048c3e392030dea1bcc34786a10d3a1a54378887d05ca1c7c21682872332103420b84030b9211842f8856b03c6109c96b8cd51a86318493b824913111986330926c885b10b43ac487d821e1c7e02d8c451872189c1438c48833704040cd8d270502048c90186a10d2a0c6c3e3841f99ee189c1438d2e871f0e3c936419b8502040490186a10d2a0c6c0cd8757050e1a7434f871f083e06fc2068403082a046c1d8874d8152009220fc19b02461f1c901869d0d2a1d343408471080617c420f4757807e1d5a20fc427197e350c68d841f24ee0e2c531474d8dda1bbc961874c8e3f066c37a868f0d421a5408481150e3e0ba420b86e106791d5e37a86f30dda1bbc54e456b8ad633ea38fc19b022a042409187c724061bb434e86950d3e105c20185f109ba1d3423884750aea109c6748d43191a49dc69a8d3f05ee132c53e4427a4da2f9c211871f084d1d3637a86f3055a09a40bc92108e3f0bdc66c862719e10e3e211838f085a109a330c423084d10b617882f719bd109e2168a56871f320463e8c8707160bbc52b41e780a60154640419b82461f1c02d8c45050e31243138281187104060cd828903ce0a4408041e783ce066c14182890cc1079e1c7834110fa079c0cd82890d421a543778757021e03e418a82910e3e22643a68427191922663778d1f19220e241788a3e884f346c98484268fd710142f7475783ce066c144829100b61bb462491990fd50e3e0f3805b03360a2461c887d19e61bd434786a10d2a0e3c67a838901f2320c18a811102064c2c37282e514d20cbc4ed41e783360a2443e81e70cc3349c67b82911a5e189c6978d0b00b630fc34e86950de21bac20b84030d0634b42f78d230ce24a02114cbdb0e222cb20f3c87d03360a2437886eb0dde079c6878cbf19fe0e341a08abb156a0a446a1865b0cbe2adc55986170d05079e43e819b03ce100c0cd887d03ce246c1148341114a1d5c0f38341114a0a2437a86f30d1e1bb434e86950de21a7c20683b1082e10542f785c90cc2226413b807f24ca11bc0b9857501e6137244cc6a10d3e06bc0f1856f03e2009426f80e70169198634a868f0dc20d0437986610b2e4b6446c8627071a33123abc289157a1bd414486f104f60d04347869d0d2a1bac377840d1132105c2f785c90ade1d5c37a86f104f61bbc68b8cc518aa4cea2b7c1af03c108a61448d0708060a246798cb3071a15bc681809b08ce061491686ed19f6015c114456f8dda14842b7491b8522066a452c6f30dda1bc437586ef007e00f492f804318d61184494892d0846249a44cc6ed08ea15da0f3c28900b630ec14881e690fb0a0c0cd47f587e213720d2ccc9045d066e034819b192e326c02d8b151865066e0cd806919c6016c61f8d0b03fe105c696419b8dda06948cc819a8f172adc5af837714cd1e265288373154510b6216837314e11d3637586ef06821d320cdc1a5033601a402d86a10d2a1e246228d0f1a8634fc384810f0626346c20f838914d51e260d2819b00d2016c35086950f1622943c48c4719da043c1898d1d07120bbc48d47898d421a542908789142a49b23f5c05b187246749398c468f17016c62487f51a911c7e37586ef11b24b9c97b46618dda1bac3778aad156a14843138d48834b01a40cd818500c2016c37681a5188a33a46878d43197e01541c6809b0e3e34fc33080670aee1fac3bf884f0e964a7404746619a1e32fc04d80610dea1bcc37686eb18c205d40a38943127a15dc330857d14fd1c7e65f8d43030a018437686ef23ea1c240478b3715761d1409288650ef2065a0d2c0690336016c376871f034a1e2c43e8c3511320e2465b85770af6100c02d8c350a061a5434f80ff09b922666628cb10d421a5444c9243063631f417b891b8e0a29aa44cccc519621a7434a85f9113232f243ec18500c21bb41c6809b10fa33c494a85770fd61dfc427874b011e014c9289243190121f604d838d030a0184376805510fa119c114c229011d21f602a809b071a061403086ed0aee15ec25e87eb0efa1dfc42f884f0eba1d2c04784632702028c65047eb8afa06723c5c19b0fd6246c43e878b19d9246e350869515aa330a43ec87d0f160e34201869d0d2a17e469b88998bb61c145aa487d8d421a546a4852113751fae02d86ed189230d48ce8c47071a15be3848b36834b016c3768c3b19b632d42b78d170f16344c3f585770af6140c0d284030d2a1a7c68684dd0bb6493c929887c834b1bac37781a3034a090412f8cca90fb016c61d805503de0bbc07f8d088fd701540c280610dda316c049808f0e92217c3f5857b097a0dfc642924324991e2e350869515a91c7e034819b05291796387894283cf016c37586ef189230e461a862706824de20cdc28d00d2016c35086950dde066c6228d0f19fe0d040f3810f0626346c20f8427871228fa0f3ccff0682016c6228d0f0dda32fc1c681e70aee1a7434a86eb0806105c23a89d283cf1bb43778aad1576) (q (ReplayFast.packedGroup 6 0x1d5c12187970f2a217c433875d0ef61eac91582f5021e3f741c682a90e3206723a3cf1f0146014c0c2834100c604a43b4876710be219c3ae877b24560bd40878c651fb9023e047874a87bb0414764408f811e0f7483790651b163e5478f806306820614051869f05ea1d7c097874702511d96990819c8e8f050c28f805100c61d5c3cb885f0eba1d1c63890a08e8f026402887468eaf018c117822d034e090c935901a8e8f1e5c3ca885f10ce1d743a3875701bd1d7e051818501320d0403187690ece1dac42f8867109e1d543bd8799045e08b40d18005034e090c80d80470ebe3f741c68197028a4aa4758475f808e488403d8eb1028602ec39ec2cd03b91a7e0c280510682018c915875f0eba213c42f87990faa08b414c93228ad715942b1886907050f762b583dc8d1f028474443dd8d3e0154030818507ba0d040d4822f0f2e1e543cd885f10ce20a43ae87d30eda4c8c1c186610d1e48ac79e468f8a3e061402a87648cc30614030812f0cc2028c79e43dd8eb242d2047c74b011e0bd42b5906f20ca362c7ca8e4500c60d0404c8029048e08b43cd88290e8601b40a381491fba0414758408f8e7a1d2c3478061030a023c83790651b163c7c722834100a2091c11693290f2d023e0c2806100aa1ea46d290b51e7a395c1a081a901460244014822f0f2e1e5442f88670e461d743c38747002e03940f7808f072a0f7425e85d307ea43e23d4c055030a018428f8759068206a411787970f2a217c433875d0fa64c8c1c1876583fa0a8c6ae80a301ca1d3e3a784bd0af6374a3acc1fd1b311d5e2b1808e8e9f159c2b2837e8e97422c873874983fa36f2347c68f0e7b3e5434fcd6103fa3e92347c69f00c20614347818500c21cf485a8f3d068206a4051812f0e8b17c4117473d8cc207f46cc8d4f0682091c51f898506c60d6a38fc5770af2124c29f4661830a01840fe82991b3235741a080a30cc11a7e34f8f9505ee3baa34fc061030a15ac347d06f20ca3c7c72283410146091c330c12f045a17c63d4876a8ad70bdc79e81fd1ab910b641487d8884b07ec1008da4883f43641c7c1fd1b650de61c4838b1fd10d5617a835506f214f452e8a8906e6291c1ad835f0dfa1a9431e43798df61bfc31e835b0d4615045238a5d06e62a2217ac2f51e3e0bc483e4355950a2a7c53285410a7a0dcc35386ff06aa293a17ac2f705de3d220f3c28501b9066e02d8c31187a0bcc61b41278fb61fda080c8650ec9037602d86f50d1e1a8434a86f10dde040409192030336037418a87c7024e31146938d0f1a3632349848389147e0bd41448cff044e079c13d8277257200f40d782e503e2078c10a86131a810bd606e819b024e343c68d81fb19d1049e08081230d421a5490180dd062a1f1c09382f5024e338c06e81271a32066c0fd8d0a83cf1bbc4c2898306e6262a093c1012406066c06e81e7137a48440a981230d421a5418a87c724da1094211838f0512049c2f8871f0cc20a44178930b0c4e347a093c6f50de20a2413d80650dde321c6428c67189e320c1c48031012a091c2b589a5131a0de4093438f8202048c35086952406037418a87c70336079c2f889bd0de61bc4216869f0cc1079e080819b01ba0e3c0f386a10d2a480c18a8d191a1607ec39e8ce2871f04040cd80dd03ce107c09186a10d2a480c18a87c7071e1cf68f892030d3a1a5400f80a903e2046c14884190fd5107e08080dd2406107c38fc6f30de21a7e206846083cf016c0f38c3e81bb066c080805b01ba043c6228c3f0be301949088153028626f4901805b0dda30ec6189285185a30bc0298189006217c4036873d10ce1d1c04784652332311a2f8c05b0486091c9638c3881bb016c06e85f1187e0454694810102464b7c65c819b1a16026c693806500b630fc0be8053081a100c38f8d211a46023c1cc84c726221d3a2f8c19b0202016c2f88c451a1e32fc084809b071a045469e9203191a31d404f8053197e4a9c9088143032e1df442f875d01be12f42628bbd1a7d17c60cd80dd0202079c08a81010336079c2f8818900a61bb43778141013a1c7c34f874501be1d7c42787ed081a100c65d8cbd07320f8a3a2ccc1097a13145de8cc28e3f0a44201925c8d3f040490881430336079c2f8818900a6019434f809b071a487a34fc10103360a2490186950d3e344414888d9146a32a468945f180ca066c080920318fa32141c6856b0be20a449ad456b85121bac45c829117cd079e901805b187649fc6188c3503120e349568c2f013e016c9018c3100a6019437692110286065c3be877f10be213c3ae874b01be023c25e84650af6311a06ec1012406048c02d80dd25be30fc08481150d1e1bcc34f84b51a5231cc671805b187e1a7434a840d082e100c6908d2d1a4617d426e84a30bb2131c5c540dd8202480c35086950636066c02d86f30d1e1a7c06e8c4519d2343c65f8c8d02120bdc1c68c75022a12d469e8a590946103469840dd8202066c90186a10d2a0c6c34786f50ad6042435081150d2a49b409187c7084a105c370833d05d21bc434e8757081a172490181e700ca17c40c486f30dda1bbc908814101ba05e400f808f03c201e433082f723e6336a06ed20303ce1bb437792110282050c04e81890e8a1d24432885f0ef21d7406e82f719b632c48f98c648be3480c63e8c8502fe) (ReplayFast.packedGroup 6 0x8bc008875725d91a7e7ca869f13a63c7a3aec79926020df214fcf9521164194837829f0eba03e47ee456b831a15aa26fc0d109bd21960318cce90c70194680485f80ae4a4242ec0a125d1216e02f92a290af1aac8d648558dde2dfa213c17d084d214e0be934c90a3017c9aa484f80964aa2374c6ab0dd104a6030812880e3017c038422b80c608aa095c061025504be030812e87cf015c1f343e580ae0f92036c05f00d910ae032842a87c7015c1f143eb80ae0faa1f4c05707d104b6030812c83df01540f740e580a6039206fc05301bd038602980e081c7014c071442980ca10a2037c05f00dd08be031822e845b018c116484d8d5626ea423c86310b51efe43187be9067218c419472390be1c8a408c85f10211d5642f8754905b219499f47f390ca21323eec8650fe51f463ee87d08f731f743dc47a78fba1e9a3c8c7dd0f211dde3ee8776903b20b440e4809905a20223ffc82d0ffd1dd6416877490872154423483f90aa20fa3fec8550ff920d642a88348e4f21ac39341ad90d606b241dc86b108520ae435883a8fb71f6c42948298fb620aa40ac7db10291f963ed87e4904f20a442847c590521f12409c84f104d1f8642788128eff213c3bf472190ce1c823c1c8670fc11a2e42e868a8e4f215c34541ad8f0606b200bc727002d1c8e39180168e431c8400b4b15868206141be4af38146014c8fe4a7f82f629fa574c6c723d52b6636491ec95ab0d848ed4ad38d5646a22e5c6ad0b950b9e35882e685d31ac417446398dd618e21acc6ef06b11b8635586e0896b1abc25a453b8dda14ea31ec6eb0c7914f6376853c8a7f1bb429f45398dda14e22e4c6ad0b91174635685d08b9b1ab42e645cf8d5a173a25dc6af097512de35784b689671abc25944b98d5e12e231dc6eb0c7518fe375863e8c6f1bac31b42e58d620b92175c6b105d50b8e35882e28dc71aac37146e78d561b9a372c6ab0dc90d7e377835e86b71bbc1ad43578dde0d5a2a0c6ed0a812b2e36391c8957f1ac48d94abd80b6311a54fc05b18892a7602d8c3c952b116c380492d84e21c020b8c293214a11ac43e408f811e05c484590e70e92439c07f892c932335a44c88d4e950b090c39e479b9aa605246a7438f80c6391475882470142052411685f1025105c60b8808f071e3e9483790b500c206141a081a9045e1e6c414876d084a436407d8fe914fe03d475d4a7f80c202840a28128871f05c41c78a7d8eb24192532c5af0049291e3228700942b094c4b6c7b50f4721543d1438f82e2023c1c7896d146a291c2128a1501ea107a50ac1fd1aa525b66c58f951fba02640c28341071a285475880f512d9291e0d480a10e8a05140fe8d68942b05143b5438f82e2023c50a80fb071d28d60fe8d60871f10941c74a2588b6468250ac171011e362c4e9c0fb12d91d5e0a1875692db084c83e491b8c9e1c023cac65304e2463a0b8c08f02e23e9483790b500c206a41a0822f0f2a219c3e9818501f203fc86c82ef06f24c8a0b8c08f123625b44de416f82e21bfc0b749bd81fe1faa4ddc5050d921b824b6c0f912d9264604a8247028e26224c7c98f028e05146fa498f9c56052474d498980c60d04117879b10521d0c3a2800300d925b64b687d981fe1f624b6c1a912da1d1405080ff03f603cc761496d81fe07ec0798ff1028a3b0a3a2c063030a0d043a28128923741947ca8063030a0d0407c8fdd01361d747228247028e08b43cd88290e861db448d475d871a026c1a081850eba090c93281430ed7065c3b3c0630efe1dec42788670f321d9c67c475d8682026c1c6818500c608b43ca88670ef603cc0cb81451d61023e047876b2116439c7da90bd1ea601840d487f71ff2026c3ae8e67048e051c115879b10521d0c03680311d920424496475d8eba24b60fd91148ebb3ed43fb81a90146060c0308055125a08ac3cb885f0eba07fc8a48115080e037c8a284c7227524b601e8d2504860914932807f208a155408481730dfa0da419e81dd03be169c30f92be91b3100c89d489982063b223fbc1fb021e44523b5c76b1f4a41bc85a88d91e791dae3c388990ed63e747958e4f012a1fdc7f0838d028e249e0c287470f8f245c0cb476b80c606a43e38eeb1c1a06141a08095048e08bc3cd88290e861db43b5810f1e02051c48dc06d000604a23e3c1a900c6062417b88d91c3e091c11587c70f2d1ea63d488d9835222e60318341045e22963cb885f0eba1d1a44cd0651f2a3c7c7228063030a0d040518247045a1e6c414876d0252051c0a48fdd02063ac243ec403212d1e1e14f878703fe21a620b90ca8fef043c3f5c1fb21711e1e3c38eeb0f521fac04d8f868fd70bdc0c481a90f523e1c1c687d50f8f217c3e387d983f63eb23eac0630efa1e5c0cb822b0286090c93247c780aa1d7421387ab82123a4a3d4c1fb021e3eb23c3c1a900c606141a0822f0f2e1e5442f88670eba1dec3e9878701361ea417b82a326451ea63b5810f1e011e1e0c287470ed6043c780838d032e05140848e888ed707ec7a44747830a015417b922a853f41947ca8f1f00c60d040c2874701363f74088909f0ed6026c7ee8f1f01460d04031822d0eae0a7c0a192ed021e0bd23b5c0a300a61e5c3cd885f10521d743b680df025e12f4262851f21421d7e2c785728e8f3c7c029818520ca0d043a3814324ca))))) (q (q (q (ReplayFast.packedGroup 6 0x16042628199122e037a1c1c40d0806430c86280390946131c05e80df23fe1d4213cc7eb035209e40878f870212045407f8e9307063f04775809f045605f43cb923501be131c2018fbc84f31fac0d4805500c606ac0ff840d0212045420b84031db245d48ad9163028a09e23fbc4a3007201ca3f5c0091f291f6e26580e48f3b20b490c4383807a090c122807b00fe0e0c7c7439b87361faa3a1c4a30179117e8dd81dc883f090c03d807f02d605b454a429b81be4be409542798072128c0508073872e02f40398016835700240d4808f03f607f40d5829b1c5635a47f88247012a08ac9798743021209e214dc1ff03fa07ec0d4829b0206041420f429f873e0fd214dc29b1cbe3b0c1238095029200c4151429b853608ac9798743053e0254181cd4f054f105c738429f821e117a14dc247021e353a0d5c1ff03fa06ac6b48417201906ae0d581ff03f605c420f41ab83fa06a40d58105060506ae0438089054e0a6c11587970f3a48d43ed810f053e174c33281aa860707f40f981a900aa043c07d8113153e310c6bb8d5d008e0b7c3ca819f153e310c16f80470f2a05a40a18d530142018c1498dd50fee08ac121829d060601fa3fbc1830f2e1e649349235139e4bac06f812b08da12f428f85731ba517c609485f1045d1fae05d80bd259611fc3ecc7270f5d1e5603e8a2503410a7e0828d53014203ec0898d5d1ba2037c25e84c5098e374c6e4858f0ebe06841fa8549053d170e22d807e84f338ac4c782791d35117e6a7879b1aa609e6018806c84eb09e437e8274870715540dac1730dfa0da40ee81df036a0f2420b85c886071c046e88d5308be19143258dc50976128c5d542df808e09c40b3807a83570a4c6ea4171882e44aa004c08f07063f740b88d8b042641f404d836f05be39140048247028e00a407a806d1e3e1cec0d5879485bf05c46c582172146084c83e82092036026c6748ce7008e0c0c12182990fb23ac416f81df0b8601ec0b5816d0e011f660bd81450056065c3e9c77d06f31cd498d4303a0fa0dbc1818eb101ea3c7c1bc8795821a427a1bcc1ab0e624c6c017840b21290c0e80d837920fa1e5484f86df00564c6c42e8731059a47fc181833c8f2b011c3ca87930456068c01580a12636217439982cd2416078c05e85c5094642523cac02b071f1cc498d437982860de20d5d1ff03562bca1bcc04719d2339c03d807d04e609c422c870082e305c41bc40098136391412381470f2a05ec0318eb1071e0284018806d0e7e1cec3a0875502021e4c3bf80bd017604ac115819908fa4b2c00487af105a472c2ae85228357028c8ff879310a608b411586c509820d0c0d582fb0e5e1a2a3d4c64704f51e5601981a7054701b44b8822a82e3026c0bd806301fe045478f909f00a6028c0b89259246a0a8a1c1c3831c8a091c04a87951b1600a4109907d020a3ac40a4885a86070bb41818af31e3d1e560818eb102920284018806d0e7e1d5491a810f20fa03e478f8af3064202ea3abc5e90e6e4c6a1d2c16702d21c021d1c3a507461aa222fc04704e6117c03f474f84e624b21c1cce919ce0e0c6c582090426406c83e810502261d3c0b381690e02427c758804704e601fc22f864b0c8a425425d8a37094626b23a7c04700f601f43ca81a08e931eec3d74383821e0de683e8215082e428a151c0df098e21f214fc4990a7d023e06e808f05da0a7c15190e71f4a42d41a08185035208bc3cc930106fa1c441c1431982921e1a151c319053e0a8c1bc90bd0fd61d647278fe11f3a1d243a5c0ff1e551d260a38095071a249a1bcc29f03fa07fc1bc8d610cc3105c7e14379853e037404782ed03520c641bc81fd03f61e6498082a30e921d2c07f8ff10cc244523a5c9911b791d2614f80dd011e0bb40d4831906f21e5c0fe8799260248d415183110e9226443a547498e921d3c5798f528e9f025412389890212263a3a4ce2b1cce19861c68b1486f308ac1bc82471c3d0a8e14f82a303f607f485c810f1b310a8e14f831901ba023c1768661054607ec0fe8fad021e3582151c1a906f21e6498081fd054603e46de42a383fa07ec0d48b1505320a8c07c8d4f083e2624082879a8cc30a7c18c80dd011e0bb418886611f6a3bac3d48a348cc306a41bc87970f3248d44e7930103fa19843fb8dbc8cc307f41a08185162a0e0c151810f1aba198405180e50a3e1d3a1bcc22f04560d041238e6686330a7c06e808f05da0c641bc90e71f4a42d41a081a9045e1e5c3cc9235139e109486c87491fd229fc75d8af301ea3cf23a4c2ed21ce3e9421290d901f642d41a081a9045e1e5c91a8af31e790de618c829f0eb20a7c18c80dd011e0de43a481a905da07f46b48d61071a0d0458a822f24d21f4a1bcc74905da0de421280fb083d0de60d481fd1ac235741a0822f0f2e48d45794319853e037404782ed06321d5c8738fe91f4a42d41a08185035208bc3cc89cf260229fc1be8ebb06f2042486c475786320a7c3ab89bd0fb206a40fd80f301fe3b0c7f89115028a1e1e05087448eaf0a7c3c381ff0d3f105c8a4431981ba023c08780f906230c4434d8318853f037404782ed1f2a422c832906f0682061414f8e45071e091c116879926022c541c683891fba041483e429f9f2a422c0c29065068241bc06e808f05da0a7c6c5869f1fba0e341be87d324d2) (ReplayFast.packedGroup 6 0x217653e8f530352217454ad11504064524542c4190235236606f84c711b121767fc80a306fe04548a2885d228e00f45428a258456090c5124a8581461e5c3cc9235139e1dfc06f812b033212f428f931e94fb06a43a287250142293e53e80ff01e63a6c5278ec294fb3c047448a4f02123d220d2c35500e606a40d28dbd0e8a1c940508a379aba03c46a941a586aa01cc0d481a513a7399c3a28725014238340798df4834b043c1aa8073034a0584452c8a50d3f4454101869e914b06a43a28725014203e474442a79ea60a9c88a456b830a060c7a94355828601cc0d48009034a0d546de8d4f1ad20d049718145045e35dc6a98797246a1d1c0fa8d5d01ea36ca1aac1a900aa15ac1aa8e668ad70dfc143814300c64b8c932875d048609b413782ab080608ac1ad863b081a105c93485d125d615ac1a0914b08d644ea2b5caef156a2b7457181950c1240321bfc18502f63fe21aac98f068203cc11788a51c190c460a1926500f635a402281451aa5069600482870352018c02a81a10b1e0c446de8dd51ba60d040c2846d03490c4600482870342163c034806300aa03e408783110eba399c7398e6f1c1a0d0417a835508da15ac1bf475d807a11bc03e473d9cbe0d040c282ef0eba08ba1c7cd7703ea36ca039c009050a01ca1bcc67f0e0101ce39e8d8b00e63914048802920ca3e54845838f1f2a419439e8d8b00e63914048802900124c6c0a38fdd211606141a0809100a2018439881010f2620b41178011025e147c1bc487d8b1e06821bcc287214a11b48cc90a080e70024142837920ca3e548458a7d1f2a41940398fdd21160de439e8d8b012e0e3e51b838e80e70de4004873d1b1641947ca887d02c23ac401589d3014201ca1bcc009050a00240a18f9510fa3f740a28eb1008a01ec121873d1b16025c971901b005a41940d3908b10ca0de43cb487d8e7a362c00492e3203608448518ce919ce164e34081a1055a164c43e4a7d800600143a24a37868204043c989bd002208ba039c745137a068c0d3876920361d540238072937b0d040c2812890fb09b44de473da0ca3e54004873d1c8a28dc7ee8147012621f483e89d3149f0d041c5876a90fb391483289d310fa04247584a379c8a41940818eb113a621f60a4803101420d040c283190252068c0d387690eda406c3aa92f3008202ec542822c8e7b00247ca906510fa3f7439e907d007a105c851820f203628d61348a2580fe11c4156473d8e7a274a43ec009007a3e540309065021e040c07c811120fa3ac478f909f0142060c43e901b05be09a4142807f21160c441ad82ad0c960d0417a82870c76293a43ec053034e083c01b90a3080e104484b887d2129274e142908a937b09bc38049bb89f6122c3e1476b82f61daa4d6c39707c51eae32587008e7b0d040bd803d02123ac4050814514fe17c43b481a3000a069c3aa901b00e702ec134873c80130024837807321b21eac2124917814e03ba435c0eb070d1eae004906f00e643641018417220d1d2e0cc806f068749d43bd42a785e62bca00ac01507c50a8e2d1863c811f01b405d87550e7d00260048073011e07f40fd8db282e345dc2369172811f002403981fb03fe05c2039c073011e41bc7d28e5705463fa40bd814701260a9c6d280290685158e080812a86874c6c04989bd0e6d0a9e0848e571f4a3fa40a380931d7641bc0bd80a100c201544c891ff020220b409582a701be03fc79e42a78a3e12f42b1857b22090a8e85a8fa51cae043c6d282a3020a3aea151c1a9014200a40308055040a441c07d8f3d0306245a0d5c02901220a8a047c073011e00240d582a7146a3e7470f81a90f56026c0a5803106850a9e0fe82a686070acc1a242a7854e36643a582a71c9e051c6cc8109022a3ad486480a302f60e0a153c1a903fe0c0c15389bb135a00c408484171db10a9e0d481ff02f6026c43582a7048e051c1158799137b1dfc4c447598e3a065a181c759060526ee6a78d5d006203d46a949ad81fe3832496ce6b0bb239c2435c0a302f6353c1238147045617c419f886a8eb3026c0a38343848e0a8a0d5c00903563e1c0878a34835700240d58fe1021e1d62004cf9500124192039c08f00e60d0c8378fa5216a369402a81a900c224b47f4817b012e081488389bb135a3cf407a8ebb028a26444168293221211ac20090f8937700bc20590f2935b028c0bd8061122d26463bc8989a626065a496cfa500c242d40d4805501f6041479e8ebb0306028c0158205122e441a493c0df242e07ba48bc4010826102c87c910321e621f626383970fd7037c33dc5e9002d116633d8700868701cc1a18a7c883f05ac380434380e62a7c04787eb00aa06a40f981fd1aee310c6b0804703560d0c1cd841f08b208aa20fc047083d11666b080f51aba011c6218a9f0e9e01ec427816b237621aa1cdc16d08b201f21a1cd611aa605140bd80a10be20cfc18e8343240235721a1c14502f602842f88343067e026c6bb804700c621ac1158243053201fc0cb84570efa37143aa92350072037c57987230d8a0e6a435c797070e48d41768af290cf1aac3804279a54a02ea039c27920de3e9485a8055035201840878fe90212045475d9103028a028420690f3080600e4251807321f109e613c8f9d021e3f840bd8109022a03fc75a90c91e560514050838290bb)) (q (ReplayFast.packedGroup 6 0x6967f08f9d1d6a22e40508145204a06940fa90b8834b03fc7958115070643220b6c073006e21a408790b8806f04b40398009006e02440b6856b1c3d05b609680370122025c039800902da38ac0d281050402397a0d2c1a5050a399a0d2c1a9068208bc3cb92350e8e0c6407d82010f3505b60968037012e01cc004816d00b607dc10281a5244205841348cd30b26415a0b6c009050a05b20d2cfd1113240320b6c12d006e025c03981a9010e00240b68ff91d360d0405085f102864b8c0fb8fd082db00dc03981a9025a021c00481f7040a08040b691151d8640f41a080a125c6050c2f8416d82da02844c881a9068208bc3cb92350e8e1d140a192e301f63c420b6cea511323b62034c193074900de0968073001201a46b08037050a3ed201bc03702da387c04981031f0d05b601b876b1f0e21740b681ab194a329c01f81930e0100de01b8e1f01261dac7c340379d261dac7c3885d028622e47c781a505ee00da034c009050a01a20d5c26d02d649920c9c26f0b85021640c852280d3064c034808500e606a40d58dbd1ad20d041178799260206d43fb8db2836b03d451b41ab82121a7c0d483410e4a08bc3cc930101e63c0417a8f4907162c520c9c08500e6040c0788a3680d3021405b8073035204b400481ab0ece01a46a78e2b1cce04240c9873c80d300240398085016e06ac0a1806925c60a9c1c780b703561d9c0a180f303690a9e188826d04de01140848c430f0106ae0a1855d06aa29f46a782a7146d021603981a9025a00240d587570f0e1a3c04288a5222a22e40fa9044917300f451a48a583520d043a2822f01421e6474d8ec326021fde1c582ef16291a3e34780a10e8a399c0498ff88d1f3a6c0498df4810b06a4042805501fe04543478ec9228a0284206840322661fdc89d468f83521c9434787448f0f01cc0d4800903561d5c4528073035200240d5810f0eaf36f43c38d52835706a40a188b9131e06ac9718341045e1e5c91a87470eae289407f8a95028a3f440fa8ff0952b3a940fa8ec29173050c2ae8a7d036a0a9c07c8d4e854f4b8c07c838e836b06a451b88b903524b8c932824304561e5c91a82a70e8e06d253ec0fb021e28da45cce671172383251bc1a91b7a22e46ae4a259aa605146b447579e02051474441ab9d9205147fc412d80120a140d5812d00e61d5c10090b88eaf04b47ce90bd00e606ac00481f7040a409486588991c9e28943ab874701ea3caa512cf9d204a22647278eb50292289446c49d3888a1ffc3db48d98052216a3abc0290ead06ae0048285025a366403990bd035642e4434c20310d106ae7ce81091d6a02840c280ff021e3cac08a8fe1219205141c1412d80120a1409681ab001201cc2b582051f86387c01481a926361cc43c98a25045515ae0fb82051f1e22647e143dda6360dfe918806e835704b40398201035606141bf856b01f644520d5c12d00e6080410281f70352002446c89d322924454733802903563fe40a387d3131106ae1ee81490356289612192fc93a70024039812d03ee081410088d903520d0411787970f321cd491a89cf0e8e289451b8a7d13a603d472f81471fe129f67068a4f80524c6a51bc98f13a5289603981a9068208bc3cb92350e8e002409681f7040a080446c8a2501e208040828f48944b0c6407d879b8f36397a18cce0d06323a2246cc8d91323411444c91488f574b8c16fc04704d201fc2aa82df0f560ab246cc1a9068208bc3cb87990e6a48d44e7874711b226444e9814325c640f47e8814501ea3a924c8c9910286274e4de80032635264697180fb207923667888f73113309a497e47d58c8a18f23cdc3191d8504b6004828502591e061cd87008cc3168c2e441b59e9207d4788412d80e606a40318009025a3ed46b0876b1f0e05fc0da8e1f0cc23bac3cd80ff1f5a0e2c17781970f021dfc216838125420a1c7e2479b829603cc7494661836a387c3b58f8702fe015417b86611d26052c21391ff0ef20e440cb4661821219820dac1b51dd603fc33041b58ed63e1c42e814302fe06a4031805505ee1e6c7c781b51f5a0e2c3ea8197246a4a343bc80e303de20b41f082031f7a101c7e141b5807a09a403f8555021206d23cdc2f710ba050c3cd8037835201542138037013e1d6c905926901760714115485d83524b8c9328f8f048608ac3cb923510ba069677580ff0349217602a82f7084e1e6e74981f502123eb23b5c10f0cc33eb41018660834b07d47d6412d80e604b40d287670f3636f46b4834107221daa3cdc79b10ba03fc34f485d953e3d4c0518ff906fe2a5408a8991228a47fc46c479b83520c643928a4e8ecf019c0d48147131e35a47fc8341045e1e5c91a874701e63c020d2c1a90aba06946de83190e4a28da0d2c1a5021e1a7a0d2c1a906321c940d2455d80ce06a40a483551b7a1e6c1a0822f0f2e48d43a380f11ab90d5644c81a9068208bc3cb92350e8e069607c81031d1104b603981a900c601540048355034a0dfc42e8dbd1ad20d043928767045e35740cc879924d215f44e792eb025a147c2ae8dd3236e3724143846b1ba9217603981a913a601cc004885d01e629f45128287229528961bf8a7d1d92028442e8ff9007a06a40318055144a1e6493489cf0efe4bac095819908da11ac28f857d228e46dc89d485d94fa217454fc1090d3d) (q (ReplayFast.packedGroup 6 0x3a9635285f49d37168c32185ca98af315c31c4e898d4e0c5a739c041257939c615d836106b10f9e1cb83e69cd7245c0904e5f835207ba72ac04b01b1351e1da8c5898ef351c63b8f889c57152c25a46b98d821ae435e8c22825302cc09443198146051c04983189c5306c40f04e0d891a14ea2d6c5ad00491f1e2db83ba863305f41c587c706312b7629b8576922b0d9c56e490986761b8a481c9151206072c4844915838a071c48a4d378a9e0dac69b430f8be617bc18786cd01dd375611c82769ba7055403e4dc988fa12923a5c0310e9537162c58dbd8a3e15ca6b4c537027535762c585789aa705f404d8c489a9f07742e741978126065a6a5d1b507d5352602f80651c89351e0a581451c413516228807c9a87062c26580de9a83052c049806e8e97052c3a54d3f888601ba69ec6cd09c134ee2b488290ec534e61b2813a9a6f19343804d3582fa0672699c7ed24aa17a492c800b01bd34c63da878f043d34be2d085ca9a5b1a8c34b84dc9a0f341c6c84d2ba4f21e122fbd1e505ad17ce2fb86970be534a60fe90d49a4f14e409d4d259a4a3e140a48e289a4b052c0a28e1c9a4712f42bc4d21873a10a2635c18318d5347e0e592ca9a3b192c32084389a0b0d946824d1b8c92172268cc02f26360eec3c187329a2f166c2dc4d158ca21c02689c3390dc915761cb855c95c72b8c6194d118562072c2cd8c330d864822687c6cb0dc9343685384c71e45342e68590ab213617548564d0b9a1645b42eb916e9a1717642ed91809a131b2c3714d0783e636a2682c549026a05ca681c3610e0134060fe81f72051216e017885a95bb19440eb8add05c533fe32885d099fb16842fa4cfb83fa435a4e7c553096525c622a8535874210da094c535028100161a08247000a04a4001801112e100163b689cf25e61d04432800500d933e61b2919099ef14840974cf58306028c0724cf38312027c18c4cf18a6e2de2319c633075e10e2677c8431035205e40b814e99db122c36886a899d70fd420d47c38a221f0a674c59d0b71339e19a8c3a99cb1bf437d817502e6011403f4cbd8b4232f2222c44519b71ffc41b4cd98b4608cc31c4cd787820f3c0124cd5838e0a6412a4cd38a1e2a7a668c0490105333e831907d0c4e4212665c59d0b762b8e5718838999314748d24cc58d8e18643714cc38ca2075c13e4cc18a2a1b9265fc62720e932f630985c8997714743724cb98a0231e265bc51b0dc932d632487009967063c0a64cb18a1612ca655c5bb195320d43da4ca585620b42650c6cd0fe9327e2a584f91449326e2338667104e4b8264ac249048a3952649ce35048e40aa648c1c7191f16742dd4c8d884618a2645c6090b75321e3dc880a990b186c3704c838c9a09ea640c1c7186531f63e487bc90a300a498d923110a131ee0cf817498f31b243724c77829238b263ac6c90a121b92639cec51f5e052473041bd809201fa0ddc1bb037a1aa2638c06325c131be03f836b00f931b62c6857898d7028c6244c6780ca11944164c6381a20baa12dc25b00fd317e62f8da9040241ca62fc21503f6084c6c84c5d98ba317c386871116b9317e615871b16c13176389870b0e2e2d7a62dc49310b931662ce85be8a5b14b41f14c578c7e191421b4c55902a1ce2629cf6d1ede175c78e4971848e01b44b88c6898a3189c215474380721d0a627cb7716f2191431c475389464c6c3a980bc88b7116c03f864d08ed31260299232988f060c09492f901bd31160d3824918d1310e0d382450455310623585d507c930fe05680ee987b05f491b80e298770ae41b482e498731b2c19b86e484df09bc03f4227844e196c8604c3786760b9261ad07f05e23c82619c59b0b7530c623d84e5094d30be415882e985b166c9374be98a36153c2cb4be78a9612ca5f1c6cb0c361b8a47ac4930a7523ce054813891cf23d4386870f11e611d44734be1891a1f0a5dec48d09652ee62868a9e971719043804b7f90662112596c6e10d2e172a571c7b9059d2b7635285ce956b0cec37247fd8ffa111a54fc545091a12d21a4c37306912a560eb82e894fb18742e44a658da20c5251bc3cb146b122c25b4a25891612d24c8c83b0f3d263e1e885ce9173475c96e48a584720d7244cc65b0c5521a62a4885d826a14ea3fbc3cb237d1eae2d380248f37169c2d280248f0f0d8c3804781817205423b5c7a704a51d9e11c86388eaf08e41ab434b85660d2a3a3c511238d1d16032805f088d1cf603280630d3d1c96030805f032a053a34fc59d0c591a3e23e85288be30194233882c868700640ee4197832e0d0c03645c3809201f22c9c5c30306164a2e1c5c31dd2062c7dc45c3831206140c68eee8b27061c0c28f56884f00c402980930b26109c8ff873a8b27052c036437d871a4b84216837c8ad7153c0bc455d805e0f94296c42f26350eae01e807c875302b409c438f8ca611821c1c53523150d5629685870aed0c661789238862301b41a1819885eb062417b9238854f02a40a981388547190c15141b582fa027c26380df09e620543b141ab8df6165a0d2c5b114c905b62d986a8825b154c380407387560ea4354403786d20b8a004c00900e604b401b816d1b32025c0488fe11c9e33fc67e81f70f5640920b6c037025a021c039800902da3f840498e4f034a024c72781ab19fa00f40c98cff0f01) (ReplayFast.packedGroup 6 0x2e162af85611709336632d865f146132c601282c9195f125c3544ca788fa1a3c8e684a499471c2c4a1468d8d1a1c0264cce6b023d325e64b87110e3a2fd264bcb4d0e1e2ce2469c7110e2e2bda464c8c911a61c44515434b8696475c9654c95992a2c6c3868b16992b1c4438d8bb0992719645d44c9199222e6e388871d17353246587870f163518be2cf865f0c5d23e6648871b0e3a23e2648cc910e1e1c3459f4c9196be1c645a14c5b9656311e3878b1e987b234c515871113ed289e38d871d144d2ff64fb871913fd2d6e50e8711259d287650e8b56967b2cf43888bfc967b2d6c59e46938a761a4c376878698030c7c6524b5b8e1e2d6a5f4c3d5142f07642e748fd91fa1c3438d8a0291fb28ec38889fe91f72b843888aae91f330043888b3e91ef014c61e48ed817212ac8e8814c91c306540a648df8e162c62469c71d0e1e280a468c28d0d05233620983ff0be5232e27584e5142d232650088c58e16280a443c5fd15c50c460498310910300e475a474b81261d2a43dcc951925218e04b819890bb191c6ea4849840234023ffc18719ed1fe63578cec8e8b067c5f446f78146311a33ec46310c519ce2a58cb085ff06dc17f464580623502316c64719b118ae2fe8c328bf3152462d452780c21bac3768065194e2ddc651806319320a2464b828d195e1a7434a85f8888f0aec761439b819a339a1a9c045073509be13786410ce6190c477887b0c8a017c03280630c8e2204443426f8ce621ec030806500be018c13785270cfa111c7378e4f1c3e18b431588870e8a1f3428588ab06a6399c38388fe8c57017c03286450ca218aa316c67d088e017c032864d0c9221ec31681df1c7118b6324864d1091111e43d867304de191422086fb0ffe111c44387450ee61f3428588ab0c5a21dc22c8883087518b6030805f02a202e405b88d3087610e424683a10971116621d843900460eb442e8240888f111c33e805f00c621ec33987ff0c92077c4248e30888f21ec33985270c8a110437e86fb0dee1bc4032805f00c60a2433a8459088e10e43fc83a70be620ec473859f0c5919f643d867304de2314293867d0c8a110437d806100ca06f4040807f008a232c44387450f9a206c28588ab11922384294868f08f212e446948cb8c8a1924220807f008e019403188cb10924092465c44100fe011c01e828905022124032902f1aee07f480d48c9826a14f2462c87b0ce6191422087ff113301fc442c01d0871220e37e86fb109704d429d86a7237121260e581c511051ffe293867d8c8a019402f86510c9a18ae477884b0e79149e322806500be018c47b88850c922204476450b80c2018c1a5426f8ce621ec32286fb00c2019402f80630ab209bc47b88850c9223b40e682530f3e1e948e587ff0a4e112446f83b3076a2344246889884df21ec33985590c8a142c3158649109223140ef806500c6017c727864508824094464867d04de432c01e82111b3123260318065204a19142ac850b088242d402f806300ca393c03f803d04123662462c87b0c8a19cc2ac850b051221243158649118a0a040ef805f00ca38e46a481f31cad23161448645088201fc01e80470502019446288c91aee07f481748c983e607dc6d248c5a03641bc1048d8a909321ec33986450ab2142c22086fd00c2017c03184390876008c00e83af074e14dc424807f1c2d2126030805f05120904145828d00fe0d647138e1d1c2a1a6c2fcc5db0bf2239a315c6450ab2142c22088870c5619523a2c05f00c61e8c0e282528c57019402f8063109223f43a287f9100220ec3d3862b0c5a094c32b85990b3e070447386c70c221b842e683f90bdd212638588fe8a171bec030806500be194432688ef0e7a21243ff881d0892149c1d983b511c2234c24684b30a161444474871511f9221647b864d110919ce43d88c50ce61c3447d48c58c86191c43d88c910021e9c38688c4919321ec3a28644918f1c3438d88c0918b017c031888911e207341294881839a220412948998a2612ca339c6450ce6019403188c50e7a2264444865111e123163228673108a20cc38688890ca223c42ce8c8a8ce7019402f80630ce618ac425c84b109119ce02f8063118a19cc12848c580ca017c440c7a510971ffc223464580ca018c32286430ca2192432788c71192220442588991199212e02f806310961e9c64846459196017c03188c50ca6192c322888311de23b447c8c91853a094247cc06500c61e7c41d889911e1232e02f8063119623e4648864b0c8a23dc443873d039a1dae3b5884a992323e402f80631192220432081cd118e094c4c8873c91f3193432988c89197232c77786470ca63b6446348cb80be018c0e682530f421e7c3d9883b0e7a23e4343859b059e239c389831d198a232a47cc06300be07341298c910f41232e47c864511953bbe4408645110a3b6639e859d108a32464198c8b8396322a43dc87b1db22252449c59701e2466a447c4fb096521ee32088930c92224439e88490ffe019402f864b111e1124326887b00c6212c3d38c910b6e094a648c64d10f61924448864111261cf4422883319213bae34c86e09db31c3444b4ec98a0e1362761c36106ad32063008c809d7718040e3821f186620c43c64eb5894602fa296c01f0032078a000d3910002003c29642ff85fe07c2758c1af03e1)))) (q (q (ReplayFast.packedGroup 6 0x11160f284450ed520ce28d8aca888b20cc48983b5083a111447649138c9619344d5870f08ea269a419c6490c9a271c387847513811dae0f2864d0c96220c3b589190e1e11d4489476b883a0794324876b1e2220cc32589ee8ed7079432684750ed5220e37d84591105251e15887d918011eae15886c30e4d0f562e885cb07aa1eaa49ec2b1059d24ce65482d692630d942a381350bea14ec353828b06b1243e352885491330ce45f148858d9232122f2c5e51271212e388871d12d1200604f8d528ffb1dd465944a78f66201425382d48e0f1b4407584da83cb11c40f246938c2a1b8a255c615094b0ce4371444985620c7c16742af876a01ac22441e5895617d415781e512a21c4449941e58d26221415787fd094a1c4425585f50d261bbc7778c91132e2be45888543087201ac0e68867004600741d6808303ca14ec71e834f0e0e38d2252c2af0d2612ac25287fd0bea2d8c5d989b1174201ac0e68800907714748e348019f6a324421c8023003a0eb404181e51baa38f471b8b8f0986145c71d47fd941a1c444f844a58da63bba157c4ab0bea0abc25286d592e61c4449e44a58d26221434984ab0bea0abc36a87fd094a200241bc1cd076a11146a344a5883a212c2528711127616740e683b51a8e10e44178023003a0e8441d81e5209e1c0c31444a590963ed44bb896b128607341da871d0872351c4b48023003a0eb41d0883703ca3754825904f1012256c23d84c30949212e4a38711126120064878711120d1ff62fa8ca28dab246438889108beb15241b2884a855f1a4c4428693055e27f405c8143083a17d436a899f00d61ff43888b3d168e150c1da84488ffb30441da84490a862cf23fdc54310cd1b563498b6b201a2dc45be85430da917d63698ed8855f1a4c44282ae8a5f07b472642af940a02e42558fb50d2610747fc87fb0ffa1c3c40086ff0a8614bc298835b23720dbc157869b0d4a0b0444c806b19b62fcc54586bf06420b443da87af10861eec7f882fb17de07a430a85f491331c3c5b6889914da2dfc2ce86bf0f5e1c9c23d8d0116c920063498a050ffa1fec20e8ff90172050c4e9871115fe1b560e68fbd0d261bbc36a88670872008c00e83ad01b2079429d8ea9069e1c1c75047fd8ff6107434984ab140a3fe405c8fb510021bfc2a1852f0a6246e415782c113b201ac66d8a9306420b443fe87b493b32e0c5ba8b6f14e21edc4048c311a022d9a400c7fb083a1a4c5028ff90172050c7de880113a701ac66d898788ea325a400cfb517062dd40e68b090e3a10e45b78023003a0eb46ea80d903ca2d9c7518ea90986145c75347fb883a1a4c2558a05017240343fd86ff0a8614c48dc82af0582200438789c1130e0c8416887b5106a23b60e58d469003271c4c583b511d91fee3498a05083a3fe480680b902861fec388899d076a2002476c32113a60b42400c7111f7a1a4c37789a310ce10e400e83ad0742036429d8ed1069e1c1c76347fb9f7a1a4c80680b902863ed437789d9138e219c1da89a50e3a270c21c801d075a0e8406c853b1baa3b347688123069e26e42618ec7072223b2224c0b908921fec40088050eee12a43c08479024614ea806c9ab0e2226527fcc7170e163fe4584806b169a336e0e683b519b53fe6385871713493fa6011801d1fd13fc62cf865f0c5120ce1da806b08921fec41981c71a8d281623a8c3c93df281438889ee9e2327e43888a2e895712ac7888eee96d72dac3878b7c98f71ee416a4b7f94e21c3c5368b7f134d29c64d58a7116ff07345b4c2b105a922665b4870f16e91dae4c0870f12f912ae34988991e221dac2558b7f128215241b2813502ea067c75a4b7f9d6a1c442a18b7f12ed12ae3498f11110a2264111841d1db23ad4255854316ff0d9409a8c7a8ed71a4c7888885044610747f8876b160e2d645008b4b134616741da869f039a2dfc2df476b8d263fc478888850446107436a8ed9118a1c444ec8c17039a01ac3b5869e9fe3050c34988850446107436984ab1db12216442843900463fa61d783a11a9d3eb630e85ca8d270d8c7d6869304623fa23a4c2fb0e923292422c84519471c5c6514fe9855610e413d8fe1803a01f27eec27704f63f16023807c99b7351c66d8448908b25dc38889408dab2c1c3888b8289571c2c38b88c51612250c5a683b50172167434f8845106620142dc86d509553f0e1d084389f7b126c09b853a9f731b342f74fb5874e10e2349c549026a1a4a7d6c3630dde151c4338f1e9f4b2cdc8c28b2a9f2b139c4aa4f8f8e3a1c3c4604f858aa2112c259848f091a10fa3c3c6ef0f0d1d3625984b507421d325dac56117693d4e1d08f498a2a12ca791cf230e221c2c59a4f23966e1c5c5f64f1f88e63ad2788c6211aed3bbe777871111bd3bbe58d871717652ffe777871b0e2e1c745ff4eef9dde1c543898b3e9ddf2d7438c8b409db349f438892ba9d6b3ad4761c7150e2e1c2c5a14eb59d6a1c4438e8c029d6b2d843878b40918b3ad438b88c49d6b28f43888a009cdf00740f14e6b82461a3a733c3af087d38c62a688669bab140436484d69b4b12a46ccc809106d35de14088d09a93125c0124d41879232f267bc0ad0275129e34484a6975718442d08cf697472e8c5d54d018d92141426b4cf78d8e17ba5d1c65d174533b6195832114cd339e32d865f1749) (ReplayFast.packedGroup 6 0x2763d1190a423eaa754caa906ee2962529c37506e6294a751cb350abe2d0262fcc5f043208541018d829d43153c4334e6b8a3a1b82726c6470dd61c0267cccf920d208146cf4e3d82ea041c0bb4bc1978228f21c7c555071d129636584a49c6f0acc1588a4899cb33944338549086d38d60f691bc9bab2a8c1b88af49b93186c75a4d9986560cbc5a04d5394520cc44fb4d13893614ea35bc6b7179533e60ff82171b092fc64ed837713d5279e5f889e691db0dac2d18647047218e4476813505260d6a476c8ed0b46191c11c863d086e0e8453e88f90d5a33be323836b0dd633524f3cb7f13ce0c945004cd58a9e1c02642c7930ef12fc61978bf0982f305c369832313b92fae2278700977f2efc3888bdb8e1a26825dfc9d70e3626925b3c69909652cf621c853e95171c4451e4a878a361b82536c6c70a2e26ce30c86e090d321a4499c7110e362faa434cb370e1a2cca3d3cc810f4e3352315d2090c55211e36686a90b5b16ac2d647d98aca26ca344c6890a491c7e59a831f150d1a4e27d8a2480eb01d475a45f9a396328a2dfc6c70d25076e0ed8bc28b3b321c25442af99f21eba0edc70d177d01d60ed8c9700ea021628288f880eb47743ec85bf0d56076c1b286ef055e154c380865500ea2cf457e8229084602143658746810b08a42fc80850e22120c58f42afa3ba1f642df836500ea2cf46488afd045211f4211808505821b2c15784e31a2502162ce8c3d045217e43888b1f14be159404245f98bf22d0a2dfc6ab03b60d94377870f0e3a16fc2a987010e3e195403a8b3716122cf44d2842323ba280c0e6884715b20c7449948478e1e1c744d28a03039a2cdc62d85750ab607940ef90548e3f16fc2a983650dde1c7a2dfc71d0e1e1f64648807523ba2cdc5848a03167a23e44d283b5084616740e685bf0a0a29b441747d986ca1bbc2aa871f96ce23e203ac07510d11b163eb88130ad1021642380848bf32f6c4e1859d151e2f0c51581cd0562120c36287d9089101d62fc81350a921bbc38f8365092604d436488550a92142403a8fb50872137400e8c8500fe2a2a03ac549026a0d9421880751705211e15886c5108d33a630c884c9303072c4c04ce58aaa2d9a255c6c70955329e36583370d2514163648505238d24ce27e8b4b144a0ecc05b893296df14143734b6d819e145425a4b1d8abe2c725b3c64b10cd272e32f89ca90d304d41b288690d4e2152545c0f102e926c612987a78f4e20e203ac0cb00ea05da434c57910d1206e2248ca9191d17760f685dc8c5333bc314480789523664674476b839a24f2157c423076a372465388070246210c15791b888bf01cc1fa41db83b63ad222cc57709b5076e59e84590dde0d9447c8b670a9208a44768afd08461dac5b68c9108fa076c61e845f0246463440c881b0a3a1ecc4218acb151626c45474afd95fa1c445b7476b913223e222ccb6d1922339447684591d6a1c743878b3d11f225cc584876b0846336c62d857509ca156c28e91729a9f172402781dc99cb1c6438a870f23ba076c615490f819a0ba222cceb506ca04d4487854908b22154353869b058e14fc7da84390af200741d08c850a1213740788ce51a9d336e30f884c976b12541f683b083b718741b282bb03b62ed43248cdb14fa172c09892e49a8f12543544d41883a39aa680d20b0fd133e68e5852483b7035c0ed82e892270ac40e2891296c7335c2e449b1856226c4489445f921e192430d8b6308be172a29ec29d054a266a22cc1350a92116429e4a7d8c9229f266dc61d0c9221545b182c70592335a65ac5a10b9932ce32485d088bf013c22f4ca388fa1492642c07f02ed2ed62d385a5176931661e185ce982f0cb452c4bf186520cc44ed4a77864229da5bfc32116fd277650589f1064e277250ccb8306ad08ee11d81be941f283c510855b1431283e2b0855f141d2f061988a0297772e0c1ac4bb586ca2e0c012813110a92e0e16382c900492dfe1958a6896fb10fc23040bd817a48340cc4b718d5a32d25b6c55306ca1ab437787010c9223e25b5c553019e144c25d4b1d8ac22c725b3c64910cd12b634c84ad0dc12d960e282ce96c7243c2e44b4b891613f42594aff8c9e3502476c6ad0c9e23b2498d1b103b917d61d785c888b315242fa893108b110f61d0843c95f319343c346d5995230ca0f2c6d503ca2be457f843a9623157c5da4aff8aa210fc1d68f5295f3079424685450daa2be47a9843895f3079436a844b0a8a12347a44a8b8e223fc459d474d85061a0a36ac74d0daa3ad2538c5650abe2f02536d1cb1f4928362b28bba93df1a941ab49d9816e05424e9c71d12cd26c60e289c28c1f19242d0860f0b9124ce4998c588e9b3c7c0f2848d0a8a14ec75a843900460074287874c93570b041c28356934f144c25a499f8c923fa23b5c6490ed5261e41387ee92e72f6c38e8b3692270c8416748ed8dde33e2441cc170e222d2a41bc62123491dae7f4843e83cb11c40f2843a8dab11cc21d41e583ca111234fc31d1991111623a8c90855f088c34f41e583ca192c326841d1106111436a864b0df627f43b58837055e2df43888b02906f1924608870f08ea2fc23b5c64d133d111620e876b088a23b441b891292a31884664491383ca19244c348ed83ca23b438787110c9611d457e48ed8c9611d45b7871d1611)) (q (ReplayFast.packedGroup 6 0x4dc21b43d78ca20f5c50b4ce180fa09f24c7c5a703a2263a644c713164d31fe63f8ce105e6322263fc2f105de31fa5c7c70b171d4a6e04c931aa53314dc2b94a23839625aa4beca23038e25f24e0c1cb038a2702343c687059d4a5e0e592a48f631ec43de5295812e4c6a949c0eb13cd4a46912880c85531c34154528b930e0fa2217c42f23d5482690485b8a51315f423b52858fc24a0e277871509e54a0622b85c2982f166c3d54a77831240f24eecc1714ee277293fc6ab1d69476e01c91daa4fb191c5f1c5a90c71177636185dc8e9b0a443a64337866e2f8a93dd2891f4949de0548d68825b1abc1b5812c9997072c19082b1199549ce15e82e29a5f19440eb8d2ea4e319442e543d18aa20f442594f539ea60092839c1ed056e0bea683d0731a0e35f2839d07303fa07dc81a5073a03e08248394bdb97b626923ebc05101321f5a937c02300360d9450c526d89161b4407584dc817b027c0be80bca4cf150c2a7813aa4c71bec37f827aa2df00f403f4a2581ea28928b2c04d09650d161bb82b70689458e32785d0911f122c44750a596aa2acc1bb8a62a1471b0c0f6916ea12f428c852909721be07cc84150a5a14a082c0fc9068a14b40a40ff9018a147428c10a820f0406405a851d09703ea081c8395097a06a407c0fd90409d3f14343704e999d32428c8b185db22f13a6674c90970baa429274cc5d90bae4592748ce911be53a5e6fb8e95028e3a72748ce99028e3a42609ce9f1bf6051c74b4c0998263022930c14b02923e2a609c6050c1618346034931808224c2604d2611826180c60452618c02182460f4a3995420c8451c402d805a4c6a92fc02900d9497605180dea4b7028c09552518a3e04ea927c5e30d513ba60bf8ee8a49b131c277524b816203ba924c2b7068d0e8e03180611c2d0b2e011802105960e8a8f7c17d23de48e2923d24720f60bdc889524785e60bc484452458082078c0ee92438ca21722920c36b0c8e3a824fbc325064227da91fc5a10c22172a5cecbef173a13ac604523d874e0fd24c3c9870cc9473632191cc8cf70bf490f80530cf5121691a8723090a40f291dc0b9194948de075811ea46713f43704b6f8d922dba918cf1f004a0314172522f86c20ba2684c3371a1148b617186fd0b9548ae15c920ca443035428984b6a43f0bec17e818901bd486e376854910cd4866353869b09b5208e2b4812b2452208a863d14121fe39b41458247218d483e24b84dca41b0cd47de51cfa39e1492901c5db0bae4492900d20106420cac535520194060c944f451fd847a08c403a4017873200ec00b51f582b204ea8f9c1b903e1431601580a1028a025c09590c526350c1e17f83f508be008c18381f0a3db11a44d640bf8eb6482c05f51eb88c60e741f143dd88860f728f4c5810302218a8eec0ad1ad11d4e01587528fb7062c3ed51db872e128c1dc51d188a201f400e8436a39b168c31c4e0d8a8a38328e4c2f7222d46fe3188438986332946438c30a367072c44351ad8b521d9a8d4c37125b5468e88e85db222546761b28358a323144c83f518d879629f2001c00301bd46166c285db1b6145be15b837105f51d5e1b18756a2b71d9c11c89ee8ecf191c3b3514b83c607841b382b9066a0b92899c6c922650e3e03c838e96db154c5b64be98ca62fa24c7c64f131d21761b1885c91eb150c47a4cad8a9232b2860c6512181413e1b0904e977b15145de51478d960ce465b4c9b80ca326a1bec17f06f934ce0298d32a27705f481e4c6b80c231aa899c5010dc144ae05c92dca2330d9c38051098a1e38aa86acd631f2207dc7cb431781da0c5a7a9cf111ea5277e86a8a6b0646280a193c32713be27d2883c0eb0e0e1a9c53249df86462972193c32d064e277a882c6990d3602d251ecaa516c20c7c51e50f98b4a0f142e44389871243a41c98ffaa1e7025400250d5864e0cb44f44c17982e2772865c6a50d2e0c52862d2290e65430e3138c1c892312342488140a183169c0e885ca970f04cc061817694e329c45c38bd895ef2bdc5b050bda0ee07dc6d650b98876037285ac4950761351e6da903f03ee41fa35cc6d11a8d1ade35c86b6a15b416c6ec81f7215142862b888f502ae165a47ac57111e93356377836519a942560678cd2a11707249654caf8d9a32ba7d6c6491f59260e1ba83731305344e1b889e8995b04cc68941758e0232b40ba506585020a1c31c5057850218e282ac04f0b9109060d8824083671a940d98d4ea09f0aec1724343803e0d0a825d09f1ba207f4881503d813e037a817c627045540968d780dca0370eb421b500d808e01fa7fcc50f09753fc66da90db03fa41fa7f4c47b10b13ef60758ed1051e29927d5cfa7071a3e2257bcaf706e22a9259ec549093604cc59e480180ca119c4004bb78d9e3c443544a5394a62eda6cfc02b263521266cf8d73109240627d2c1c504393d4e3688cae9e9303240124f1f857a0afc0124f1185863c7a4e1c049256926fe4e189bf0ab626e26cfcf111b3d3c7e16280249b3343b46e181fd211d2ede55c837714d12e1e2b08bb6970b2e145c34d539b32354a788c20903e636125e0cbc1065e0cac5b04eef9b72437c0fe90829db305040bb4ed18da247a2522c37306ea2912766d11721b60e347f9438987120e2c7f54b87970e15945c84d9fa0d221246cf400180ae) (q (ReplayFast.packedGroup 6 0x37bc0c482891bd2018c04e801f045d00360978de7051e04bc6f385e31bde0bd46f9809d00aa377c00687db246a04bc6f3818b00a64b94946400d825e379c1418deb25de0bb402a8ddf03160bd46f984cb0ab202c46f080b3003e07c469e800c825f4b346f582f51be604bc6fe85db05ea37cc02a8ddf013a0a041428de91bde0bdc2f087da825f4b341438dea816304bc0588dea825f06a41be40b1a5de06a46fe81ef1bce015409191051bbe060c17a8df3013a0a4c1468def1bd20bdc1a080b10ffe04bc234851f1bf215ec2bb8497253d06a60f78de724a60bd46f981ef1bce176c02a8ddf0306027414082851bd237bc0d492e906820bdc67a84bd098e217c6fc8df70f0a48a46e2812e83df178c1f585e7003e07bc3ff45ed8b1615ca2f3c2f525ae37ca1f5c28f07d5178e97785ec87d7174c6f78a991bf6178c2f383ea8fff01546ef8061030610fe04e872887d70bd46f98dfd08d601546ef818300c2014c04e8021050637ac977828925d64d7c6f492290fe20d04097851f18ae10fc6fa839d0ffe0fac98e8df89533048c17a80550bf60a4488292ad0bde1a8c05a476d80aa1db46ef45eb850608146f342f585ea01546ef85eb1bd61db61428def05060bdc6f345eb8806353420082171bf50bd62f585e90e6e100c6a682f51bd64bbc1fb930f1be117ae02a8ddf0bd637bc3b6817d05ea378c6f586671a9a0a3c97d476d80aa377c04e92388bd701546ef809d031248e217ac0551bbe02741438283050a0a046fe8de71bde37a42008dfb0bae397c902876105e9178690b8e5e89a30a0c6f3437d850e37f2117d28f03df0bb40f840b18eda10b497981a905ee219414c8b1480ab01546fe82871bd60a446f381fd03f62a646a64055a5fe02b46f08061016202bc6268c4b06fa37ac1418de7045e13445738d4d040a37ec02a85e11be501566f3805508d64bac04b8de303de4b7a268c22f0f0a0df46f582831bce01540568de1050a37bc1408de925fe018494d92eb09a237cc42f82ef15ce37b48528d4c89a30df46f582831bce02b46f082851bde0a046f48341015e0d7c01083f509a210046fc8dfb0e12175c576422f815a37841be8deb050a37bc1408de906820a0c6f381a925fe02740109269245208bc09786250c4e147c21f8df486fb4b346f3837d1a9a007c05780b1189a312c10b82131bf637b418281f10bd6493a1bec0ad1bc24b346f3828f1bde0a246f48341015e0d7c9778061003e199c6f1838d260237cc07380ff00ae11ac0f88ded06fa0ca410a8ab90c3237ea980c4071bf603fc10a8deca5ff02b46f0817b030a378c6f78667050a0a3c6a68deb25f707f46f3529b815e02b4236846b08ce37e46f98df509a248f267ac4cb0bb633d2526c39708d6174c1f287f10e7200bc94a8de3149a379c0f79253a59a37aa526c02f072e11ac2e983e50fe21ce4141929b1bd507be2e983db0cae199c6a68de70be608040fb8ded1bca0a1497e82571bde37a40d480fb0816377c6f882f7098e07bc9298a4ca5f30a146f74d339a660f8a97bd2051cbd4bd62008df2a5df026c04c8de30cce3532976c4c323da15b440987eca51b0a246f44d4b880637ca638c3990855209e6a580e28ccf199c20b8dfb021e37b410a85ec8ccf379c20b8dfb021e080c6f645ed850637aa006c5d3051237a403182831bd60a446fe805318e24b94416882724aa1de400686670ce237ec2f6892787d237ca006c7091bf215e42be858f1bc60e340ce400b8312014c17b800b24b24a3c946801103dd002e005800d124d4ba614182851bce37bc0d482f719eb07bc90b8cf4861705f40bf8ddf061637ba973c17f10594b960319258a5c30d942b552df81fa37da96ccde5041637aa96bc46b259d4b4e3f889aca59f0a446fe52cd83fe07f46fd84171a994b262258fc2a14b025c07d8de295cf105c6fd8203153303fc6f64a4d8bb60e5c23583ea949709a44e14993a14a2bb41b88a98931b2a4c5a6837115cd262e4c58a6106ee2ac24c5c37506e6292a4c2d0a506ea0dcc5264983930626144c683771349260e4c1898b06e2264a57bca5315ed4b1652f8377155d4b0e58d8b4309d62d82700ce01049209147024e019c02091c78652c19632250405c8a00a57f3c445324ecd80fa09d2291c4830a450e261c48ecca57b0e5c62052bb8d5a1ac40d781e2a573131c07152b58eb649a4432527f88ea49fa820c04f07b1214604888509f9f011406c4eef989234cc6dcc01307c535ce67c9041210607dc6dc4cf999f208140fc8d7299f340641088d84843333e480f82191add33e6106820f1b21317e62f8cf91ddd359e0fc82051afd35966b38fcf040a35926b3c21103f2359a748c37306ea2922683cd0725723a4495a8d0725723a446b84ac994f22b241b88b1a959f2b3c540837116554ae6683820b042207e46c152b583fe35ba74bc64120ca19ac341453588a614ac29a4c8d8b3e323263bcc771d2d18a61e5888e8a47108c3148522a5671474957c6c70dc1464e3299192a55b1a6c35285ee9d23081410b8211202d34966928e90a0eb41d42ec91009d4b1a6c7524d819b02189c6c952a9828e0662002c14700090f5632783d49a6334c4169522d8d2e1a6c91652a78c9e1722951c64d10cd4a761b1929d254308d450c529d804a04dc5dd4a17804208e416482a306ba) (ReplayFast.packedGroup 6 0x1b341f54deb808215ba6f4c6eb2481293e0488a4e9bcf13fc9364de5898647b251bc4fb146d1ad636986b49a3b05843ea4ce582a61f6a330c6430cc10e8e02f83a2943f152c7fc423b858e08ea35bcd1d19c91ad635a86b68e3f077c0f181b124c50c9e193871f143d378e02591e09bc3024c9544ddf83064972394c1f105da1ca26e2c24724bd364e34c8e889afb17342e4827320192a5654a827e9af714547758b6c9ae71b24919412d8c9a04b23e1c7c30d321d1a67ec6c320e52eae3638bab052233f26b3c36b2545353606983cd096d352e8a380ee9a83492c48b84b49a7b0efc25948938a1e224a69cc6530f0d30a62cd85dc9127327c245889317cd309651284dc983702e40a642d58b7632a416a4b4f97da04944bb49cb9392196c32e82a1169d27264e589c8947b28f460f865f184928f632d865d1835277e4ef8a3c88c3308c6158659185110c62a3864f08620f0c2304d2b963602e44a14a2d838a071c5164d15879229f231bc63d051a18da67ac5510965217e42f8e011c05331e1a18e5498af0a241478356989b186c62642d585660b5236ac6d505ad314690a8314989b19242e54c4ba0c60d0483b4b8b85c61a6c3724b158b361342576c3db09b92b9e0e6883123ca1a1c2dd4ae3867231d254cc0570c952a560ef81e30c9a4bc233ec84d0679080e101867c949b05f40cc468b8b361b04345496d8792458a2ffc5ff15c5039623380e4924f0da4750485f80ce3804785824b1e492046277880d102248943be83e3011a02240cc482788d2160426183e3252213ba403c7e90e660f8c044931a8183128c060400d801a47a23ffc0a10ea51fd61da88068fdf0a3414983568fb702a409d47d5808a01f23c2cbc30e3a2caa3b6c6b11e3e409435447658a0e1fd2396ca4514b508665388c02840735cc10182188cfb35cc10c820103ea35f2333c1cb07e60b5a325d2bd08d61cb22f9c01f003207822f5c79b0b99179e325918e8bc7178c857905f03ee37722f1cd671b26084481045e1a03a08146bd45b98dd62e2a2d5c6692359163630f922d0dcd162e1b38f1f05d113461da85b8887f0dac0b943f3995216f21f5c5ab07e617ba1f2c3f119f90df61b38a94848b34e41ab4127824e396c71f82451ca50c3e34c86a706290afe3568d1481930d9c15f80c915290b3e126896d059d0c2e3589118860b0f2c25b86a314f90a6e051829a85ef1a5c34d823905ea35048dc42f58c8e08e431e422f886a1f520f7c0a923e904be04d9258824f049c85b82492069049e1258247204d03961cc8c5081670aec91740b18b1a4a6202ac4e909d62c2a005c0b100aa0a446fe80b1001635341048de5042e084c6fd8ded0802104c2058df31bee37c452680e4816337ac0938dfb080213446f981271bf6102c6f88397016237f4235812f0016353402883e524aa0a140f78def1bc60a0404b80b283df37cc09380b11bfa11ac6fd812f0016353410082851bda37bc209840b01f637dc6f88ddf098e0e5c17b8189104d04be1418de7024e37ec0588dfd0bb64bd2093c00b0bd63532005c4171bf6049c6f3800b03fe37aa005c00b06f9049e967800b882e37ec00585d51a95002e2018df308d610346f8839707ca1fbc902800b1bce049c9668deb15ce377c17b92f8824f105c6fd8e5f03fe37a41408dea8017002c47384031be611ac2068df1072e0f943f880570cce378c093830b0bc64d7a093c4171bf60a0c75892d88017100c6f9846b082e10346f8839707ca495402b86570cce378c00585f3024e01040d780250b560c3c6ef8283051205f46f58de925de4b92093c657082e100c2f984171bf60a0c96c40e588d64bbc0728de900c601546fb828f1d6237bc1828ddf098e062477740e585120152059cde902fe4b92058c2871bd60a4402ad2cd1bcd00363be87352529002e01082f51be602c46f0800b08d2118c6fc8df50a6e10dc2378adc801700340598de705ea37cc02a8ddf01ca049c6fe85db001607ba072c00d0166379c17a8df300aa377c04e808725de37ac3b68287050203946fe8de90ec2176c97b4127801a02cc6f380551bbe0274149828d1bde37a40c482f7198d00360598de7001a37e417a8df300aa377c25e84c71bee049c9778deb0b161db414382810ae637f46f485db1cbe34ac097412785ea37cc02a8ddf098e37dc25e800d1bf2049c0be8c6d1bc5049e0598de7024e07be6f7828524a5049e02a8ddf097a02cc6f382f7001a37e40588de1024e01946fa81a98a6e15ea093c055087e377a059c00d1bf20bd46f980551bbe014c144828f05060a446f48def1bd637f4031818925de4d7c093812f0352378c05984bd098e15cc2c68df6816702cc2e980551bbe014c1418deb25de0a246f48063051e37bc0c4925924aa0bd449341a9801a37e41448de9052237f403182831bd64bbc02a8ddf00a60a3c6f7818926be049c097882d0ef202741c681a9189102ce0068df9051237a41488dfd00c60a0c6f592ef00aa377c029828f1bde06249af8127025e20b43bc809d003e02cc6f1838d045e06a60c48764825f02c46f082f51be6147c29b867d1be902ce1448de900c60a0c6f592ef00aa377c029828f1bde06249af8127052237f40068df90162378417a8df3016612f42638df70b1a4a642b98df50a3e19f2059c2831bd64bbc02a8ddf051e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x61c6ef90c90ec21d8c9028829070e0bb41478293213e00240b891771cbe197c2b64567810a12f41b392190516098c2b38f75030e119414b88130fae357c0878c790df20a3c7684567897a136414582630306377c3b185e910520a5c2b387d70806375a2b3c467052645f2131d0cd1e5a06760c3885a804f140c37f80170b2e15f404284bd06d60d9c121802723a2098c138819d030a159c2b48893104a433442d8f2c91274164789885b8a42119469d8dde904b12f40d388650f2e48d41048ddf1abe3dd4087852118f2441c1938f4a8ad343248298f71034e4ad46ef4567897a03ac07d80f918f2159c0c2885b00a202642b4912d040e41622b4c0610a421194362419da29a451485f81870a4211942b48825102648d43eb8ddf1b7e03e47aa40278a061bfc00b85970afa021425e8027229a061c0ce8f5509b2377c3ae8763228a20a414bc52108ca15a20cec0fb01f2445c1098dbe804f140c37f80170b2e048c04284bd06d60d9c1b18027012a067463c9107052e224c37c80f101f2216c109912d18e614843bd8928912731ac23289e722591be67a586f91ee9216e6eb8db50df3148419342978a06067463c80950dfe005c2cb8123010a0d9c121829701e203e42b3919713ce36d488f8c7310b5159e89482131ba10a5e2818c79002e021425e836709b21d748948f7113be0c9c635856722e5067604a8185052e140c37f80170b2e15f404284bd020a03ec08784d92356067437c84d520961d762378b788df3375c0fe90a6833b02540c282890522313c0ce84d51dba43340a48dec89ab018429084650d8a31ac0288d5e833b3dc40b88c6a804f12f473a802701f6043c7078d51013231ac23681fd1cf20a44723402798f2441c4f38e60802f140c2be84bd06ce163c013801718f21be40bd84d51cc21d7472c8393013606743be92351bbe4a4c707475d86ce0d8c12182591ca20a14734838b068227ac19791a689ab140c165858f002e0dac1b3875d09a91be67168ff304e209b47e982071fd5135608f812101d23f3a00bc0270b1e140c00b84d51c5a09c41368fd304123faa26ac57d0a06163c013801709aa12f40bd80970df2224c7078ddf246a1df40ce89bd1cb2099c71d81f7218926f61c68e69051e07f472348938b1e005c02c8503004e15f426a86f902320dac23787d490c748d46ef46f981ea002c138826d1d4e082475e44d580b202141b180b7014200ac08c80eb09a60e1c37c80970fa613523bdce011a26250a37cc061200a3fec0c28e2d00a20dac8e8826304e209b4940900b1fc63f4c7f590010732118c0d38099244513560bd814510c5005e013858f0a0615f425e80170ef61be42f48ddf09a91dee2be85030b1e009c00b80a1097a0d8c3be877b246a48a46ef8799028a224c07580ff070e35446df8263137a366a449c36b1abe1d7470746f98afa140c2c78027002e1be426ac79902f605140cc809b09aa03fc707826d1e7d1e666b580ff1e051be63cc80b7004e163c281857d06d6036c0c181190df21d7409182431c5a31dc0cc809b1cb209647288865050a39a237cc183016e048c2be86f91c5a31dc0cc809b1cb209641338e51034e38ea37cc0b701b604641b5875c802f021425e86f91bbe48d42f4877d002e224c0848d5104c609c46cd81a71af1224e005826304e23adc0d38ea6802f224c37c81830146014c030801702123a74512809b0331005e1b58d5123a209c49408dd11af2005c6e34a2580c2048c1b58c7723a209c49408ed71d4e005c767489389aa0424005826d1d7913566a8826d1b4d009e2c782cb0a0615f425e836b06ce090c01384d5028e05ec6f083110efa00c401492351bbe1be637c80f50212357a37cce8b01fe355226ac0670b1e048c28184bd09aa44cc37c8c77112603fc46c8d6a9127163c20b81188df303d40848f031ad6377c2f48737149d135625e8503067a03ac7818ddf0bd21cdc26a8109149e35aa26ac067024631dc4224027897a0dac1b3836318f2009c08d811f007e036401080ab09aa3f2c6ef92350efa1be46f08ff28df30d9c4f344d58da2485495f402786ce31e41b1836b048603ac0748387004e277c26a90a51ff513560a38844804f3fcc0a3817b0622009c01880d91d890b2e281836706c61bfc37c86f50916327c4498689018e30940758a2501e613541658ad91bea378c0dc8d4793ce351a612c5030d12224c2c7840d184943161418e46a14b1c2c5294fcb870e3d547a58f0313be0e2c0a389251a270ddc48e4c25823e1bfc1fb848b184a379c19e48019f123bb47e08fa710023f2a344c48b17cd05360a687710ede1ecc8e5868905a102166898085214711d462e4d13810a3ad24f6cd1313d9428605a85ac94034b0496e8a00a04f024c0384c2b94a630aa80ec371249138061b98371124523d637e8f0a810b0dac1b180850d92124c47a85710a0238027fcc31d18e9212e1fd8c248bcb212c2f24f0b85561a0a744c38d1e9d394e18e8c789c030ea426d4dfd8e3a2d12612c6c9184a2b624c6c69b09b9262e4c5898c9bf70dcc96d4df9815e03ba6fbc1390a7d2fb65388bec9beb031c06980249bc305ec6f048938a96224a6bed2a71af91d9636687649be705ec862400d805e00326f8c32521451f5e03187d69bdf153c8504ded830a43ca690c4631a4135362898d4c87d7) (ReplayFast.packedGroup 6 0x24dc5988aad0a062c3405c80ab165e098e2cd81cb0c020b52055c027010a05c459a884d0c360ada013c39f004e1bfc28180091921009e0a6817100120dac1b38363048602ac2f286ff01724754401880b23961ddc1318027234d098e09291e70b06328a055c719029a0dac1b184e301561b2463c86e1063a12241318621156d1226310893e84c7049414b912b0b0217e43d740ab893a05340b88009010a0dac1b38243234e25040928263092e328c40c881f0f661ddc5008c1b063a063c055426382e2090c8d3814d06d62504092849d06ce4b0424492db00120d8c52992c2804f2b8c2848e53124a009c1318c8723a905360048367029a2ff41b3814d0012289a281cd730a12122c4258b4a89e3407426acc7d1be10536282814c892f3a8c5b044898f961f3c4028775103a475460d8581194510b6674839f80123ad21a3cc0123ae4072193cdfb11c2300a18dc69317310ade38c8b32833b1c6c4b240ab8a0e03ac08d831b01563ef20b8c0091d85053600483671191038e9308e2f028a3892013c0b7124a27ac05c8693155100261b58367004e00240718717016e327c4628711176602e44bb40e381c6009c0a68371056e0024042836b06ce0674545831f05a21ebc94381712491067638b8026829b0d8c004832681c7009c07180090e221c5c552400981c6009c00484e3010a0dac1b383630dfe0e7c2168a5519720c74544892313d204940ce92dd029a1edc3fe8596833b02dc64f819c829b15644f482b312462a240928cb9063a4b740a687af250e0e441a3442d873e009c00484e3010a0dac1b3842d06e2122448c8a21024a49243e587bf1be228cc56588fc89130dc465c831d092e2b2c44284890f7a37c44b78be51816049494b448986e247942448a230891125e24b871b12e9125e1b882b719720c7489984890f7a37c4499812523524a943e581cb0f660b4489580b7193e2e843088ba889130adc8f287c905a2492405b8125193e1222216c39f2266009c1b18621085912265c980b91441121e1d58274855f0abc2e4442d8e362bd21cfc711004d0e06010801d01b10c9e4698026863703ac08d9237007e0362013c0270012138c37f831b21450c8e1cf8de686371a24245884b226507260e48a02861f2d34180c70d16910b2e07d8596852f049489591c31835009e0048027052d0abe3cd81d90ba10aa68608b62852f138c37f85972146138c8998cb901f6100426c41c98e1a27fa013c02701c72b8c8514027810a0d8c2ac800909c612f41b5836704860aa401380e303921c3423a8ab6839315f416581c913b6297452c80b9024a11f415792dc83931b4c271837706022c3445889f1115e13c4092880f052e4a9424484870392070c39043018d7e0ddc18089f501724b743d787bb20e61c345988acb16650c06092847d052d0b2e3868475127d038e1b582cb108a237c0718f228597090c38591a68067218c3be4027863a31e419389dd004e00cc071c47d024a149440f87d1256e038a154ca6b12862aec5018b37163634ac23e81250a4a20643d98ca5063a31e44ef4297a39e4922131ca3f247627aa12cc30f051e364a0cec9e9124602e453c41718e222d3a071c70b14d100ce48e891106462502013ca3f13d60c8c8d340178ef61f9a004c363010a0dac09e850306ce0b2c0048017006631e47d789e70a0603ac013811f02360a1401f8a65058a0362019c01706c602141b5813d04da00241338243033a03ac019828501c500ce2818eed1c423e44019857d1f1205f40b8419d86c602141b5813d0012140c00b826d1c42099c7c880330afa090c1c38fb701c63e240bf8171862231dc084828321a9038e004850306c602141b5813d002e09647db826d0746388425e887d020a03ec0878fc71d2a3bb426c85931ac629dc029875d012248d40b88fc0804f21f41429106802f00241658363010a0dac09e85031f4e005c013831d06d60d9c0718d63042a105c7e440e381d601641049237023a3e4443e8e55092e1c1a013c363010a0dac09e85030012005c0758eed05da3e9c2be84bd04863ebc01382631ac602640ce818901c61d84216872b05520e020cec19d1f5d098e08781091f123a5404d809f23dd009e1b1808506d604f42818009002e03ac77682ed097a090c0138d63021e04247c48fab1d2a109c7db8e2123a20a4c400402786c602141b5813d0a06002400b8fa70132009c0cecfb7060207f47cb402786c602141b5813d0a06002400b80eb1dda014c36882ed097a0dbc0c48fab01c621f491a8fc709b2486418d875d05123f047cf846525c9005e2818363010a0dac09e80091f4e005c0138fae82e3119492c402786ce19f401384171ac5009e1b3833d041207f47c88f970c323ac200bc31d18f20d9c1b1808506d604f44f38fae8013140c1b386ff002e165c004802701d603ec63c817113ce436a0b8c5030dfe005c2cb802701f631e407c80eb04ce0d9c1418d46804f05c40048503002e15f404284bd048613643ae802704b209b4133826308060672131c56922890676091859304c6224c0d3819d1bbe3dd47078d5f012213520cec75b0ec649a44148865052e45320b8c0090a06005c2be8085097a0d8c43584d90eba0a14013d10b2206067479f40098a061bfc00b8597024615f404284bd06c6009c43584d90ace1d748b98f710516)) (q (ReplayFast.packedGroup 6 0x9424485ef072a0ec434a877b08de1f543f3801702e63c2200bc3a3002e023c3e58f3a802f3d347798e11028e0cc2003c1af081a105c3ae828f062a100c202828300821d8424d8289088e0a4416685d3055e016408d833b05ba005c1aa8007035603040478f791ece3dfc7ad8e8f09460e3458b860d163103067a18f3b1e7e3ce47408707072e128c01c87e90f06482c1dc80c10882050c1d5408f8136023c1c6843f0ce23d947b68f31072e018c3e5443f917a30ac5938b1709ce10fa047cf591ea23d3c0478f26835705fc7aa8f4f1d06128c64a40078356001a1aac11b1e0e3bec3cc8ef71cfa3c2477e8671094629d458b8371158d06ae0bf87d11eb23d547ad8f4f1e6e3a0c70383550ce2128c0a581791299001e0038f091e6638447ad8f451d1e00c40a58247071a065a003c1ab0fce05cc0038f5d1ea23cec7948e871c160e3401c814b0acd001e00387cb072e3ce20d5c06300be380a003c46b00ae1f2c097800700260e5c3aa8e091d0a052c05d41739e0e3bd477f8efd011f018c54c4017835e103420b875d080a046c16e828f062a100c5cb8291255a0a0c1448447059a174c15780410e56122405a85ef004a1a541ca83b10ef611bc0d5858702e60eac1d18017011e1f2c3f3c7e71dee02546ff408f811e3d123f3c09b0126381200bcf511a4a005a3e5c05708d6495a21fcf771ed22a647b041ab881a10fc6f581ab197910fe21f927d075610ec931853a8ef711dc57f844d089e0c2c2b74405835e103420b875d0082101408581150ef61792157c415055d1dee14892ac855f105c20681af0082100c1578d2d248a1d849158eb0855f0a0c14882ae862b1b3c18a42af881a0abc3078417008215bc32686828c5b128c41342af881a105c201847508e206bc02082831d620a241478291055e0cd41cd90cb0756346c2b7836719050abe2bc84a50cde01040ee81e3248a18b432882af11ea09ec35185a521960eac3e28439021e0424656877b1e0e3bec77a8eff1e123c1478085d50e12430a3bdc7cb0fa21dec7988f251e4e3ca47978f2b0baa026c02b870919351f460bf81811ead1f2e7b78f791e8a3d6c7be84c30b020e3458f477b8ef63da479d8f511ed616041c6870916851dee03180570ef648743e58f7b1e823d8c325c09b0c951f2e3848b851eaa3d3c2518e828ef7015c031877b0c4e026c7b9864b1ebd1f166fa84b6862b0ae419a83148f7f2cac3868b268727128c01c83bc87170e4c1c5838d1e690e4e7a383931e6d1dee7928f450c4e3cf224dd1892441023e7478e111de6023c7994499893612623b0c765092a352221fc19f0a9e10fa24cc49900490cc6198891d06522502198c325066224823aec04103c61684922472b8d4642822f2c5e505ca1bf465e47079e8a3cec95e8f388a4b06bc14782890082111c29281dc8df30e347aa46d980c60194864468ba1ae131c79a45f98e222f422f2c1af0ade078c2dec36705c9164e5ae870d16c115b656984a51d6115a61c991ee8667028c7e44271851e09c40818333202909c68aa8e731dc609c40879015066a05fc6f5828905063ac4868911115fe0e348b78e7b029600c42b3c247032d0cce8aa840322e20ccc0798f7e866706bc4279131071605fc17885671ce60b346f585b500820e5c08580cd22fe01ec95c8e7b0eb61d8491a80930f061f143be83331a6a13ac01a83bc84e34554739828921a23b8c2b49015226237ac2069161007215b473d916f04e22bfc758456d871605fc0a58197048e0a0c8884569a26239cc16680f902063dfc0888ee322fe027c679875b241622042b3c40d22c115668f186fd0b9114960d7804106c6111c50c81e300421694154c6510551136e80a90070bb63f7a165c543092632e436485710596136a284c1cb18f61a2a26ac3390d96330222ec45d0b85125e32385b1046e18e2244c489030605f40c48f82891312240bd81851df512267748ee488cb0d8c11c87a8848b09141af4461826e126c05a442d898a377a00bc0170ef624ba042c59b039602121cfca2b0aca28421c8ca0d17e90c9e2d785b11be90c6e43086d885ab071c4c0404380860f6215bc38717062152047c031012a091c0508149011d0a5e26391ea84e3478c61d827124c9098e8da8dde832328f423041719a424d4c8f5414d8ca2187415790c119ad049626184c51ea102ae03c865316f9021630085bc804f0cac68f400986d600240b880270156274c0048171010a02ac013814d06ce0d8c0c88adf1aa604920cec4e30235049637f819d024a02dc18d412597b2049496e87af0f6e4a1c3ba92db0722479a0cecbd9024a02e489587af0f6e4a1c3ba832683231c7401340ab804e1c74042800906d61bfc1b1842d0a06009c0a6824301562f5c568895d17220cac89587af0f7637c45718a8281571bfc28180ab12562b1456d80b915c638dc5248ff905a21ebc3dd8e3515c102ae055894b12c611f41598ae3123e1b0c6f887bd23ca216422485990b3607044b08c4d033902ae09280ab172a2b8c53984d5235102ae09284bd08fa02e47fc8297225606443d787b723964a1c3ba88090d1e14946fd8781095211942218035204e15b4410873a804f0534216817100120dac1b186ff004e2abc49c8b411676140c58780b904c6336c59c4027810a0dac0a6842d02e20d8c37f8027166a) (q (ReplayFast.packedGroup 6 0xe361c6903a87d707ec6b8439f8d8e1b921c6c5db20850e26326830a866b491c7a882ef1e390cce2658f78865b023c7aa431b86c2179a18cc23f23710c1e246918a860b0f2495342ff8c3e0b7628886e085b718048c142718c3e096637086970b99091634b86990a221fda0eec513060906ae4e0897c832f25744aa856512d1046e5e08a71016a0cb458e40c18c4e436205aca0f073e286a002c4170009003e777800f1a65015602f80651c3d005e299901a800f09140a04005835e046c0208017081a3ac4084800701b60a3c8659245018a0094170825905120a0c20183b1000a4a9c227845104f615ba002c403032e06bc08d828f000e036c00b8103081a3ac408490cb248a031429280cd027212240208025072a0b6c90680d505060bb41488289018215b41d58477074615f40ee8deb0cc2015405a81ab000a08547fb40058136085488e8e65217600147d941aba1de3ea48708fef0632397205ac0db0912064405a827103563fac36b8fe4816b064405a867105ba0c6c273838884e3435c36b90fa8357014c2358c410baa1fb492a87cb0bd204bc0498af31c3101562068007002e040c06081090ada046c0d78283051e0a4475882ed01b6432c92280c50a4a033409c819705120e8c0ee8deb0cc212240208025072a0b6c906827100aa0c1c17f846b035602d469980931cb506ae0d5809b06650bfe89290c705fe39b2199c46b098e0ccc39443079fda401c80884c70169077612181d71812077402ac0551fda401c7c58e2f2022025423584c718d5015602a90ed22360c1c7dd4055866a01541c690de866b0bfc7128e5b060f028c04d856885ff0c640498fc91f7e11ac26388f683bb455489890151f9a0c6473d4197802e06bc206811b1d62042400380db051e432c92282e1019a0a2414180411a3615bc238864d03b9046e02081970ade046c3268017035e10343ae82e1019a11c4144828303bb0eac13d40559f6244847fa8e63030601520cbc40d0c1e046e0608017021215b462e40e193ae0a645af40c18216005a02ac035028e065a00bc00701b610340d78041002e3ac4147914b00aa106408a80c0816b0abc4e589c905322c9a04ec36306ad015602a8405035e005c14882891d6201048a591cd051e0a0c00380db081a070420b8525094a030418e82ff066a077492286510d461e6c25b80b502461a0c08d4055882e10141f581af002e0a441448eb10082452c8e685b505da0a3c141800701b6103495d84a50182043c17f8335248a1a8c34e879b096e0c1c04e80b500aa3b047f790f72202128c2638b8f036901560708ed52286456480484a3071a026c02a8b1881c3131c070875b0ec61e0c3f891eb087e44e4801838d01362ca402ac05523dd10fe1cb8de507263b6c77085371ccd0fae1f58405880606bc00b828305123ac4020914b24560774328800904f6001c06d840d1a5a105c6be43eb835e005c14882891d6201048a591cd05da0a3c141800701b6103495d81c107d6149425280c1063a043c17f8335248a1a8c34e85a50f3612dc183809d016a048c202910f22a2433c8b590130312018c04d838d0e5247bc234857d0af245f2202c28f0512014c08d847108ea10e42bc86d9080a10fc8b3910b229a457480781890c9510fe0c5846d0e5248e43b187f1087e026c87d92bd21e910fe80292bd20011016886917b202245a4265846d013623da1f5c1af002e3ac4020914b077b187c30e8c5c87370a6415289d48717018c02f80651c9d0d562a584ba8663462425c4017802e06bc20684170eba0cec198834188ea3ad2198c1af081a105c3ae80170676317218ac377156d0b6687484c721c90abe5e882a5165506ae88684c721fd05ce35c8f5281cf131c26290fc802f005c662861718b9023e04784cb098a44f2047d13f098e453200bc40d035e01043ae85e50522005a003c40d035e010420b800701e603fc047875d0bca02bc15c82d924620a441f580ee811f03fc07981af00823ac4073914b0f36023a003c417081a06bc157800705063ac4144828f0522149425281730206042408590cb248a0e6c47981ab1efe3d3410a8f44835706ac7ac8f311de20cc41a08ab3156e197455d41ab981219840c881ab05ba3cfc36b8f3483570e2c1c486d71df105ce20b80071d6212940d78291051e0a0c157840d0082452c33080c1021e0cd408a92450d4612dc0b981ab06620c547408e83071a39f2198cf071eb20e347a1431580b2103420b82af000e06bc1418eb1094a01048a58661051e030408a8335248a1a8c25b8291021e05cc0d585b5062a19c418d833109463a2477e43318df21e6218dcba50c0a2eba18acf3f1e72128c01c84031e761c1c1cb87e90f060ef20d5c31505ba3ce40d58e80862b3d940d58e8c85bb19c45a8860516b906ae0d58b1316a62d44251860d1eed06ae0d58b5d0cb22d620d5c6050e263ddc2518b1682e73de47b38f7f1e123d6c7a28e8f071a128c58986051631046e0c886b502361c4c0b9865f13fa2d5c9688aee82e728ec5d88bd115ea1814273831a82371c4c5a88c2115d64b4451840c1a196023e2ac9244800f105c20681af00821d741488007021e040c2f28017a55a0fbc78f4007808206bc20684170eba0a3c18a876109360a242238283052210142e982af08062e5c0038109018a0334479856d0b5a) (ReplayFast.packedGroup 6 0x3c443e280248e5719442d381d10b9d0f5e35183d72311193e6f383ed1be90c5e368831683bb168c74b41738c9218748c681dd21f21caa027c5c90b96013c0b941758aaa193c0ba491b8aaa246a504c65d1821280650090a31411281e3368a069413280475a4a0783224442500c31d0d9632ea4bfc70f165523a60e3897e87d71c644d041f583ea23a41f58d6e83eb081c0fa820d1b050c5e1628316919728a44658a0a93eb33644fe49f193de378a346c6950d1927be0118e6e93d7102c20984b293bf392c2ed8e6c93bb45042ed908e900711c440149538ac2254a4edc3cd097527563ea92d48a47159429149d38a3e2de24e5c1cd00d638fa442c60118510bfe190888485d30d9c1744245848a0bfa0f3c6ed0dd62ddc0f3411b8236354a052c05301491ec615987b119f927263418353082612da4bfc1cb12fd270620689bd821212ea4dbc28f1a0d1f160768c508e53122c27f87c4897312e454f8bbd07421ca22cec0b90b3a48ea309c6131969264e81f8db50412436a4c7c6ff04fd261611a8ce08b730da435285a50b4e16e22f0d0bd207107e62f0821103f2363a1a0c34118b9179e37585e6930318746594967840a41c2211cac108462b5a2a3c54712350e6e1cd8b5d0736259a4becb7317ba108c6074979833e05e2068c0c501a200924bbc1a102310af65838b5908462cd20b6d1b102d9074e1b482bd03a521160238844923324646ce4969876648224b3c29d134525960f88eb124e5202e3cd880a92b3259c4a784e512b110962f984248157155405549638e3630524b0ccb911f125765e48ba709ca2fe24aac3b30ce50dc61b88e91258925361b9837514a113461da8da509a1252e87184a31d7125063888b3a927324e41bb8375154d24e6520837314ad24be4978ce7174524de2eb85d521110ec634c869707610dc65708b4306e22a3a396cacf0e5a0ddc5228aaa925f2ec46498bac8c6f0e9c31b48838da6220a3e8c70d0fa124ae5648ea906e60dd452145918b220c2a494ca6b124b1c3453349218dd6291a48fcc9d17bd196e32c865a843329c410c8bed0ab62f4a470c07309b9237e21982a2818303044708ccf0426237a270c4e101ee135a48cd0b703fa419a05fc09f017e40f2488c43d01ba3f1491344e989d2175c2ec912689d341ec2ea9084884b38a40d2863884934064720824920c5030606081fb03fa13a2060c42521620304870442584021092487cff1121e07ec1008da6921f3634109907091ef23dc48791c91e95243e17982ef1ea923de61a908c91eb376482d90ad04120a0c88648e9842608341009016884b10946d586271b29002e0158029001523868308cbf20dd237e6c08d8a91a711ec5e84653a24e42142ec91308b5b16b45db42538382094a174c1d70ca60ba446986a518b1234e0eb82e90b161a945f448c989fe122c67a45dd8b3e197c2ee48af870e0372314c5450c5113a66d98dbb0c4e365a273c4e7140e13a450443d3931e0f4c1e848938fb646e2442c1cb1279220678f82e290fb23a43928876908f32bc423486b853226da0e9c1d3121d122614e899884fb1224140827c90cb0a3c144844690c71bb42a1838890c307f486947178396071c4bc45018e2e1c4c53343dd81220f72165c5010595216e0488dc487ab12141ea43e58c260f922f7c3630bdd091630f82448f97008459e44858b4a1f2a02ac06100a90c261848df8814b0294242484f8dde32c21eec03507b9208e0c38822909718445d542f786c60bda3b0c46925d91ade8d786b689d71d8427584e912911ca621c8728908b09a403f4829977a2f8425c83bf087120963058b9e89cf13ac2738a10900711bc5ff465b8cb6302a1f8c3f10b420f941488fb88da71b4c4018c5c825b1bbc096482189f628d240ed1891033144c25a85131a7a37d21c8cb110721205e1b18021003208c450c4813930a264a405ccd714f9118616484608c0b182c3698604900b2c241b88ac2900711d4761403786d200dc17580d71e3d16e62dc82e89003144c5de47fd876a2c221f2c6cd07c912e63948a9e821b4a0403e84b9021a33d23fbcdf50d251f9e3d787bb23791c563858715151d1f463888b48857f0dac15f47cb87864a9a3ccc289050609da3c8c60d17191dee8c48df522111b6615586d88ec33e544a541b38d4a06cc2e5475d8ab62fea395c5a71be90c6e377831a893312642a046058c0a2e720f0c023003a07821c8c39117a91ca624685451bee02a429f46a98d5e1aa437984b48e0f1bf43414313870a0c4a1e9c551091e46246fa83d309751be68b284b48db31bec341468986c6456a27cc4f90d11192e2a6864a8adf09ec8d8804703c504b609686af0aa615ba36bc8170a5115be1b2856e8d733cd478782091ab51ad6077811c84fb0dac13e462b88f618aa042cca901090b6e0e38c81053220e43c882da8d0f1854484431b8d620c6a325c653061518ae2cd86c10c55185e1098d8884fb194c03c827c8bdf08e44f782f48bcf069435445e589fe2a7a2dcc0d71e9115be2dc80748adb191c31c425580d609522b4c6011a21159e74f850d0d3238aa2accd651fae35b40fb8fde8a67147c21b4525a2aa42442ec91428a230dac13b449b906247943438c8a811f023c7ab448986d601e4329827e889f0dac3288ea0887f021c98d4419a426377a202c0cd209d)))) (q (q (ReplayFast.packedGroup 6 0x5840ac8fd91f26025c94a817b23f1051e83e840120f6118c000907901be03cc6c2802f073203c43ea8fd908824a5439892250fba37944d6842914e6420206fd07d1e2e051c2098401082e41fc83d8d85098e037c1ea91eb1c821fb43ea85e90882377c0b88f930a3e07ba0a3cf1720fa051c1e3907e828f042c1ff8d8520f612bc1ea91eb1c821fb462f82030bd2051c97144af87fe41ec25e84cb1aba420220cc28720d10f1e78b83c7097a13142dc43c79e2e41f40009079078e100c83d91eb0fd21fb493a85e91bbe3e4c20c814302a605647ec8e41006a024c69f4419880641ec8f587ed0bd2377c7c9800120f2106422084430756390220cc1710a3e1f6a1e3c4e31e2e41f46c280df0342047a1d7cd85149e317c10192e31c81037e0009079005e050c1ee8e4102c205647ec8f9308324a52000c219009a102420683f7081641fc6c2907b00023c5c26380df20fa0f548f58e410fda4a042f4814782b210c206fcd8520f641fc78b84c7095e037a000c40b009a0864000844b01bf0e8423b81dd07b100060788fd907ee41ec2068d85081241fc83e8001028e050c0ac80df1c82420469183d4828f4a0472083c707a9000683e8219081603c47ec83f720f610346c2840920fe3e4c00092811c820f540a384bd09d6129464c400181e23f647c9817b07ee41ec83e8463081a361404b840920fe050c06f90811a46000206fc4c3075e47a2009d22523fe0f8c00980de8fcb040c6c245cf80b2047a2e2c2b10fce3002257c457089639041ea907c875f26a48f543ad81e6361214bc0f11fb108661d69079075e41f41cc8219093a144c83f80cf0faa390401a844307721f7c3f292250e72293c6c2840301e641ec14b8f168787100c6c243afa322086423b83ad093a138c5de8437203610ec5bc8395075e12cc83d84af097a131c1e18f16895f0d4c720907b20f23a5c20b86771b0a4214527846b0e6248944d643ad843212bc1fb907f20f6102c84183ad259211dc1e384e18cde189483d866b210a13a4235928a878f12f426185b8875b102c841840d1b0a08641fb907b095e41fc258804d093a41f41d6908108ee348c66e8cdf07aa3904637821706f241a21d6c39d0986209c1ea8fd91a3a39021c7d29109e5098e3698a828433144c131907b078e41e467a8bbd0d32122c37284031b0a0e3c8db8218871f1a64372848b1e2e0e3c1d68fd8871f1d7c10cd0810da60862131c51320fe12741318fd909c241e467a8bbd072e122c1c744e184c63f64289907f093a115c2258e4120fa0e7427080f31b0a0f5441384bd0b7315e484044e1889641f41318fd90a2641fc220849d1e2e131c1ce882702e2420428f85768863377c7c942638a2641fc13184570896390483e810301e2361478b842f898e0f562178a4e84c741fc83c8cf5177a122c3af8ce501e242047c98f17098a098c6f243c381e23f641c7c827071d0eb683f8441093a00bc94a87310e6647fc3c183b90026214c262838f8aea4202174c1031fb109f605180f31e2d074e0a3851f02ef1f6c7c94175848e04ce1469062823706040be90811e2e133c6ae40d78b723132064c1df055a40d2055c6ad06d601e40ba855506d61ab449080c901ae02ac08d827c8157035c1ea80d700f215541b586510d5a030c0bb8133141e02ac8cb80dd1235046e03c855506d617145238b870155035e03c855506d61ab40108485078610c41c78b77075a105c48d819f0dde1a548f88ed92332138471e8105157a2a74372811a819319440eb82e9019216e42e780d70786074c012494788fa02e44a34a8ba0ca3f72544c23104f52a161438fdc9507308c3868c1f0e1e11d45fc432d812e1e72047c08f065929e62618de50fda1f8427a4a758a6e10da288c64d0a2129ce25e8dbc87d326b41f491230bb641e2538d06b0402368246fc5a317d20d8c11c876711be0a4c50c4a6983da299618f8913053249ea52ec603053a07b493d891294b30ddc67e46878d8e1a1a52bc4c309963dda529c699156928365068a528fa31f4460a4a5396920a744ce4a498c3a07724cfc99f086d291e0ec81d10049002e005931a92b328044f344eb89d625622facb8306bd077632481dd0be9039e07390fa948b42642628f1c8beb10e496485f4948713941b84a419b32290410b820520d529066d081ff1b0d27e653e85a50b4610e238bc71713f207144ce48499fce07fc7ed41f583ea212248fc33b05d5090623a82410c423ad21c8c91f07222f1a120c47523fa0a04120866b0c821a0a51fcb3b0e1e2d52042c70d1541009e0428026947b18042cd85de84e7011c637900d04e6467a51dc5a920ad1b9e36486e69467134c61f49b9a3fe489426584691b72350a48fc391123d26be2268bea81cf039c7a084c31e75265e4d782a5053a265a4d7c9af05322c5a16ccbc30e222c7a092c2d91e6d023e092808e921b1c444dc426b84d60ab2483c907209243b41048dc2920f28cc6d08211205521ae48682a5120d12264358489164d28ce10582171ae9242e0f6890a945707e4514d05d1bb607dc8554a27850a111a512c1ff1b4d288e144828304e9288677584b690d70a944354a1ba0f611a48404a118da24c9a507c28b050a09ea506c29923bd282e25983c51be91f162d287c4822f2a1408b49538abe254a1ead0c1004a07641ea47c58da2) (ReplayFast.packedGroup 6 0x10346c28a4f01220f543988737097a130c3bf90810b1e3f6464c8de11f2623cc1c292e720ed00ee016840d1b0a0e8422592c9001a4a0472083f720f6013483f8a4f0e621cdc8ff877f0fc200ec24e83d908163a6c06180a701523c5c7c984c71bbd030e8ca80d8807700b483f800d000215f492684ef1e2e130c05380f1210235a47c98de11fb100b628c8000801b00b483c800d1c8205847ec81591f2605ec00081430afa00ec6c2802f0113025c3e981988077100c000907b08de00b483c8397021641fc02b800d1c8205847ec81591f2605ec030816b008a050c0008cdd19be01fc044819304d2096c8cf901920c6420401d81a71bca1fa413e8720811315f466e8cdf20d2026c0cc877d24aa37948408273082e425a016c00d1c8205847ec81591f2605ec0a1800107ee00b4037c40d1b0900b62be809703321df43bf873500de00b480c406f9386115c66e8cdf1496097c139906920c6286c3eb400d80de3f640068d8501120002051c40920fd022604881430afa293c399873724ea1dfc0cc817f00e341dc145828520c6216c834406f833e0002006c00d001f103483c400d801a024404982e91b090036000800d20fe003c78b810b028615f46c285951fb229343be8735149d003e0a3800d801e3c5c00683ad006b3e4c000857d149e1cdc3bf8de1052d00360078f17014e0ecc0a180010afa337466f815302b63f64037907b006a1104221907d01e636140068a4f21021cc439b919f0a6e48943bf81410876066411e8631011a26ac1f484bd122d00d601a803f075901be0a98fd9001e3c5c0538035028600042be8cdd19be01c4220806f0e821dfc0cc818102fe420483b84d314660c2418683850196117c03981290b5901c60a98fd9006a050c000857d00e201bc39d87410fba1dfc0cc808d030205fc840907719e20a2c149907d199e31c2038c443011241f2007c4e3001e131c262907b2102000406d84030b1e047a007c001006a050c03887ed0e82003c037907b0882110c83e8b790a3e02247c98183053502260a18cf102a642047ec800d078501c60a180010afa17a43bf8ddf149a3e4c0a98fd8801f0e5c01a857d1bca0f8c840808d08d6163c8428fd906220a1c0ba90688003337466f800120f2037c0388143001e11042288e41006a00fc6c2810b080603cc83f907b1e2e131c044806f0e7e48d46ef8f9302b626ba044c0710286003c22080df08a239040009079006a00fc6c2840320f6042c83f80f31e2e131c0448093135a3f643f681530bd210c201fca4f01220dfa007c071028611dc0728e41001e105c3408d8520d22364121803e801f01c40078fd902ca058c081847719be33741bc8c5e801f420c06f847701ca39040388143000241e40f7907b072e003c83f810b1b0a293c46c87310486489462090850cf241a401fc24b048e40641209062801f000483c80df00e211dc07281ef20f60e5c02b8e410126420c01a805f0286138c20d91a501e63c5c263817d001e136456e8f930146377c37b87eb0eb61d8c91492750fe2496c0368c410a3e0894842843b0c6a418a007c21901e63c5c0be907b098e00fc0009079072e015c0728e41012600d402f807101be033406181e104921fac0518f932532003a124c1a30386202c0f1901883df39040a183ff080641fc6c28a4f001a1cdc840877f19e23e4c2c28de083c3139c46540e5878e01c606f807108a21f52038c00120f239040728d850216105c201907f210641ec0818fd90126078480c85b700e226048d286d30b0a2fca038d0190b6e0e5c720803508ee11041dd87df0fc6489439f8c4100e24214146824883c303946c28219080641ec085907f01e63c5c2638417210600fc0008cdd19be078423b81ef0f2246945e786090c062f1457f895c85c32c8c3008b2083df2dbc69692a718123a945cb884683c303946c280f31e2e040c7ec8e410126100c085907f03c2003e0be907b098e286c00741e181ca36140858417080641ec83f821901e63c5c2639083007e037c66f84e108e210ec21c852b004600841c0838910160782072ce41000241e45278731244a0394209840120fe41ec6f2839721020b840f784770cee42142358d2313590b860488059203207d43408477088221440e38d1883df037c10c8cdd19be11044288243198e0b844d740e59c8203940548f93149e1cc48ff80a71e2e377c25e80212106489402c80df000241e462f820303de11c433c867f0872421451d92bd247a41ea0f7c21908ee11044288243018a331a072d0831c82293c398922500b2086462f82031caa039423b844110a2090c15640e58096037c000907908e227e433c867f210a4af483d83a71f6a137c21240df81be03940a3c0f720fd0396000907901be03cc6c2802f028e039472081ef252a0ebc0b08fd883df1ccc3c180e51c82051c84180df01e6000483c8d85005e41f41cc841f0faa07bc22087c72031107e0728e41078f011422d835319ba337c20f41ef81e64b8c62f40e5828e420c06f80f30002361483c907d0732293c04884430e62214468c87dd048616d42db9019009638a4831824701ca41a41439084828f037c0798d85000241e483e8399080241ec23181471c82293c22183d50e6212f426187dd210236f42144147a0fa100483d8463000241e406f80f31b0a00bc0288065028e)) (q (ReplayFast.packedGroup 6 0x337c66e80531c82019c840845120fe000475691d112e22de421b815520f241ec1ca862d1fb1019e228853714ea481c8e8801d02ba01fc323919f0aed014e83f80011d5a019c01880531fb2024c0a58133210201b47c98537232e41e425180711e2e02f42be8adc80e314dc8ee91fb06ca15ac56e406d80a63f640008ead0296010c3aa806c80871df40214053a0fe000475680bf1b0a0244527812f1f2605243ff807100a641e2097c0bf1b0a41fc52787370fc21074097908100023ab429b91970ebe41e425e810b89464a0a05fc40320fe103420b90792106042c83d839700023ab425180570062017c04f84c7028226b41f3808d09d240f405f87eb051a1d6c3b182b520c61e0c40a81a7072617fc279414189464a143f64133883a04bc0008ead20fe024c0c0814b0b020664206877d20f249546f280c2825f3614048800a8253114420084032106361401dc09920d2211467c400d81220032005d07d20fe00047568d850056002c01d847726361cc439b92250fe61f8409492c907ee102c83d908309861382094c47720fe0004756907913f2128c6f2907b1f6a2de42008a9f21061894337866b210a11b433285d3247a12f430284f280770004756802b08821144720803f0286052c0d08fd8801711bc6c281290816317c10183f7108a41ec720800b00763e4a094c57d20fe0004756802b20f20d54251931b0e621cdc91287e11bca13dc83d8fb5080211d484186610c1a2092085c0f91e2d01c60008ead029202843988733020249d4038812a81cb00047568f930292361404880a120f21ffc83f83ff0b2a11dc83d8413072e293c84187310e6648940809275188201c4842812b0c66147c74b843a80e300047568149030a01c206cc45101b2390439f874124ea017c04992350efe042c7c9840301c9042e04980011d5a052c0bd87591bc103960008ead01ca14dc2f684bd099e44ec78b40e5a0f6015c8408a1b03024baa06fc0df082a361206fc0df20f6000475680e50e621cdc912877f0216050c0a58e4100fa47449408081003a14dc83c84392102286c1cb89b907c63c5c25e83a9187e08e41b189aa8217102483c841321064af4842811b0195039604b80011b3e3ab206fc0011d5a10546c2802b012e1f4c20a8d85012e00047568f9302f605144c4406d80023ab40a280a120fe01b43a1800f1b0903660008ead088211443228e4080870004756876914fe010c8348281050a312a021c0011d5a02840bd87690256147c065908501360664021907f01b20ffc83d40d982f6018402b846b025d010e2be919720f2000475680a100861d0c2c08751210248942b991b7097a41ec23589ac81970a1c1499069002a41da036c0011d5a025c3ff9079232e147c6f940538a3e465a021c18f0002067200ac09b18c9002e234857d00023ab4033803100a63f642ca907f0986010c043818d031641dc78b828b05260a14056906320d2091c065806d028604e419f80f91b0a002c3988793244a005463440cba0c641fc000873f0e7649543c98de520f20e848cb92c908962a7c31291cd1886410480c4043a0fe017c00080cb012202546c29069050e0a04142908520ee1c243b090790742465c964844b153e473402140cb898611a402b92590d8a495428f8de5232e41e2029c05f08d2015c0008ead0302024c0a5879c80770004756805f08d2015c2be8187029200d483f85951fb2024c3ce403580023ab405084690986208c28f919720f200ce6f28d010e8500360888d84800300cc83d800d0002100c20083ae805b1a6c65b40018e661e0c019907b007641e4016800d0002100c2378475080236143ea9083234a00bc7208035072a0e9c1f7907d0886181c1dd4035806641ec2008403006a3c5c0538cdd19be014c353869b1bc6080a029c03320f60034000846f0faa390439b877f006a3c5c2be80f11fb237847c983a900a6134c51983f50d9e0c4a029c0351e2e00040539267005a03c42cb4035806641ec016907f001a00042be803501523e4c0658401075e1cc439b91ff0efe10b4840846f0b1e1f547ec8de11c8100d606d803500a63614065c0330187100c83d4053805a173a01ac001006a163c840403580a63e4c016907f000215f4262842d0ec617a440a873709de12743f2800d0002337c5278e4123ee00d43ea405380a600b483f80c3210213140c580cb001a0a9c01d802d19ca2ef40818d8500020cfc28f803320f615f466e8cdf01be03641b087952342390402f8a4f01221cc463386c520fa11b41d389af237e421206fc0010afa01140258e412032017c52780910e621b143c9846d188a04cc84240cb805a036c01980cb20f5030e06d803320f600b406180cb8806047a061c58f000101360179294806b192c7e74033806611bc0004033807641e400687d51c8200cc83e8443006a3c5c0798d8507ba293c39887dd01e234840e98fd8806b00cc83e8463001a1f54720803b20f2110c016907f098e26b40b887ed0a3e17a46ef8176806700343ea8e4107b600b483f80010afa00d478b84c7009a286c2c78fd9006649dc7c940338066378201ac02d20fe00ec83c800d01e636145278731244a379484091dd00690136016907f007641e4000857d098e26b43f687e10da613d201dc02d20fe0034000857d07ee41ec02b92811c82017c01d907d08c6) (q (ReplayFast.packedGroup 6 0x3614005907d0732004c01584012106084480c800d1fb21e0c90583b90882110c7208fc50286055401d8742806b0ffc00940338806004e0068fd9002603e46c280011d5a00ac01a81430066002c83e907b073a015c0068fd900ca337466f83d523d6201c72087f12416055439c8f931b3e028404c8721017641a40e183a52032011c0c94035806600347ec8013001641f483d80011d5a03e46c280fd20fe0f5472091eb25021fb483c87e1021500ce83d84bd006641fc26190810af241ec019907f09864204006858f1fb100ce0068fd901fa004e83d800d1fb23c5c0198013098e044483f401380263c5c005907d20f647ac0008ead001641f41ce84630fd21fb493c85e9085629dc83b82930516333a019cf1720f6002c83e80011d5a36140158033007a47aa019cf1720f612f426584c7210241fc0068c6d1fb1004e0008ead1e2e027c005907d20f6118c0068fd9088200cc83c84431c82004c6c280352102163c6918039135a00f63f687f10bd21ce421f903c80270004756809f001641f4231800d1fb200f41d58dd30222050c7c9907f0306131c3a180130ea100ce78b907b00663904037800b20fa1024217907e80673c5c005907d20f6118c0068fd900023ab466e8cdf250205547c98183006641a42068d850056026405184c72636004c3984033a5020124034401588861d2a007c02b01110036005907d001e118c83d800d00230fdc83c400d801a002c83e800f08ce421483f80011d5a00446c2802b252a1cdc3bf87330f061cc43c9808d09460e641dc844108861084720828d050e418c06590690286310c7e290188023002c83e800f08c6030a007c03320ee05fc005907d00ca00047568011001e421401f8053002900fe04d8418802b003c842803320ee05fc006907f001641f403280011d5a496441687e30ef200fc720803d002a050c03e84410806103483d91db20f100560bf800b20fa01944168779007e390492c87e3002a41a420b840d2106013483c403f82fe0004756814b002a1062007c03320ee05fc005907d00ca0004756800f00233614028802b012e47e494a400f801e00cc83b817f001641f4032803f1b0a0044029c05701850046005907d00ca003483f803320ee05fc01f8d850022024c04d8e4120d2105c841804d0fbe489495e80c2809b002c83e839900023ab4251803907260ee42db8441108a4062008c00b20fa01940bf803f1b0a0e640008ead094600e492c92eb0be21d543f192690ef20ee422084431c8200f41d5916f0286090c00a874320d2004412d902f20c500fe028809723f20132019c00d031e000409080330526421201dc0a11f2500ce019828b050a105c8349063001641f43139079210619c406192bd0baa261a019c06f00023ab4015828b20c64a543999275006639040a5885b050a41a2019c73324161cc43c98735012e0004756802b00a20a2c831836f001641f44e1928105260a141218143210a333c834902f25ca08b4621801102f609e2006c409001641f41ff907b08c6015c0329079082a361404b930f0e62046c416400b80160ffc01d8e41001a3f640008ead029600cc83c80390016037c22080d9007e361201dc4510075010e030817b028a0cb201dc00d1fb2002c1ff80de801b00cc83c800b19ba337c0068e4108a216541ff847720f6105420980571b0a420c0219085119a13a495e846b11ce1574043803a8087114433a866b074a3f8421c403b9b0a495401d9258801b0034283800a801b000400580331d5a00347c981490222361483c8039007e1104072400d80be002c0008ead01fa3c5c04f80b12102062c021907b1436132c0068c4880870ffc00540359a86132c969876280671024005c00b006600d41fe9078806b00d40a18033074e019c7c980432102061c0008ead0142014c720907f0e861d44080812b0a3e114421b403580a63904005803d1a8900ce0298e41001600f46a28043210241fc83d800b00023ab40338f930142050c019800e8017010c84080671f26014c720907f083a337466f8d850016026404b90691fb21144094907b00e2050c0b48167006a0de494440718986000475692810da641e4251838f1bc9010e0298e4108a2000475680671f2602840298e4120fe02f483c8043010201fc8b78143003a36143a187ff086e1d44043851f0ac5010e0008ead017a41e401c80671f26028403080531c82090c021801d007a011c21c8d8520321894028823320c6069c11587970e6a1c8c98d8397025241ea021c0bd20f2000475680671f2602840298e4120fe01f40a187430ea204040218fd902d202fc21d851f0256021c0c1875300e1010e0008ead20fe019c7c980a10e861d5402140bf86d6337472640bd80a6390466e81bd0a6a3f0c2e1836b1c9901c678b80f91b0901b600c82c9114a01ea033c0531c82107466e8cdf08a2019c840806d02860eac03e80811b0a002c00e8099012e10e48348fd90c8e09b48d081a080db01b42988001153e337c0298e4108a241fc756807100fa02049408019003a41e436981390872128c4a783630c8e219a038c06d19be33740298e4100ce4204228907f083a05546568fd9030201c421c80bd1b0a025c00540bd8c4a00f48b78025048608cc0d1849720c608ac64280ca80e316040008ead072a0e841d3907920f6128c261881080db) (ReplayFast.packedGroup 6 0x122c6a691d909f6002435780bb1776286494e8cf70362052c650877b03a603ae3648eb48177037400a83bf0796122c6a684fb0d5e02ec8d8802501d232842d9876d03c502ee8ec84fb105202ec07480c7027a441205dc6cd0d9226ec8ec84fb105210f40698015077e0f2c1d9848b1a9a00940e786d3004f2a0c57b8959067a231488a897d057a009c05d4015a3b226ec07583bf0916353406e86af002a1b343b291b101d2009200ac40b0029052e0fb8024802b13ec1fb83cb091635348ec89bb0012052c00a86930df6054c26b869b05ca078c0d882851fb9054e2f28c9f0aed005627d814b0dce0fdc06a828f05262564369801482970fdc27d848b02a603d44c6814a82a70efc2458d4d23b2034c0048c9f0bca15dc7648cf7056d052e1df83cb01ba1abc245816d0d92034c06a833c81d70a142e1828b04e9037627d89bb0012122c37886950d3a1a8437986a9111e47644ea86eb0dda10f406e828502a5026e04b809b1b51034e6f384ff23b203ac069821904220834368848b0d5e26ec3b283ed02da1a740f390250d521f5491340d39bce0fdc4dd84ff23b203ac10886d10012122c3578a350966034c37d86f319c2052c0dd8df48433086424586d1146e0f2c27d86730c5203d422c42199f7a084610882c30c9e28da108d1d904220b1415c86a10da2002424586af09fe232441084b313e21bec4ea4211879a0b0c16283230049083610682c3058a08641088025074e379a108c21100121abc11084b11c99088610686a504320b0c1628bb500490866069821184220f344104215886e18f2108c20d05860b1401283231041083610886d109161abc410820d079a179a108c6eb064e1fe2107c8e91389083607686d10a0e0fdc9074093812600f2105c5a5216908068b49099040a372a0fbc13b2375064625e81970ac20642015c5e3050600aa0f7c3f50c32215a0f0c71f04fd064e2e381de806b064c01a8a128327072c0c940db85621b0c3dd882b0f560bf42ef847901b62bb20e9c01f00324704427404184fe010438f41a783da0606190818081f30ac419080f8833b0dcc52841998e222c8a0c9c1c5136906462ad895e831b06340fd82011ab106366ab82131e29062e0f68176830f061c6d1820120d9061e0fd8616830b168c545418185621d220bfc6c7136505ee2cd82ff03961804655417792ca00020bac54f057d00ee01d860e824319a40904171863e17120b4c32114b9059e7588a2282cb28049004163940233b20aac6fb1391054e3768910829712544704149822a27020a3c5af0c6d051665c81418dd2146c8a38417193104a630e810b11f630f473586970d8e31341b881c102521ec4099ca5f0e222a3a097c25711a104ae1c383630fde3c2a094c94117f504862d486410c2a4194341411b8c02320461785dc821728044fb8a5f06562782080c36305562a2207ec31d066903e630481cb0b8232a416940e583960a94110849b0f19037e310833b1991036619d8cc081a3345434b883a8197277c73d40c38b46463205fc54d1a7102f682a85ca8177108c57840b3898a45b2042c6ef010902c68709043041236ea051c8611b59011e02280470165028619e8014812707dc1c6408d8e2e1c44044c2d5138e07145174087863a1b8c4ac40858d62340a00ac015000101ce5008aa5010a2804552870f08ea2a32038ca010e1e29aa037c093012a3fb2034c26b2341019e03984d680a71c6c551404d8502289a024cc790d69001614182890092279c147844700ce014c1038069051201244f3828f088e00140268dbe80d3013482340538512279c147844700a5019e144804913ce0a3c223821300a743a4026c6d315ed012618e8283009a084c1068049206101360268053040e083c20b910c80a700148188215082e416a026c31d1b4e081c6bc8049873e3ac201fcdbb03fa438201ed1851b7500ee1fc884a80732e6c5874035838e25ea00ac0151505004600884750067213475a401187e21b4c74d884d032200440198d07052200aa019c011050e0a0c2f1402b805600cc6ee820920bd00ce10b820b1afd00ae8888dab042240da008c40d00221734015850701fe00d2015c84d0066004420685d10dfa173435282e30d5a280434b86130d3a1a8c8f9896d19fe45bc3698a8300723a6c283805d0bd603a46968fb50cda00aa019c05d0a0e004401985cd0bd61a5c0748403241d00ce42680110da600ec1f28a83006600e474d83fd0cda005201dc01100ba10342e686130b4e1f140f84039802226047d683fd079e103c69680e90f35004601c801100821e6c2068d1a8073213462e402b832200aa00ad2030ca50046206850701d2004401a8a7c8023213400283e500220c5c0748021003e1ca428380410072198436981910cda2a0c010801f122a48c406882ad07360d84503910f070e2bdc4a580148073491401ac4031a5900ae0158603147100ae85791611cf645e40f6844314dd00462838403002100563018bae80273b8c8bc8f7f22c2460480a8e7b22fe062c2c080148023198400f800507ca213408480e9241e34b434d8d1b248a0df433682ad0da62a0c1cd819120ea281a006cd8d144a3762005c8491ffd0006009801100663614009800d1fb2337466f84012106084480c80010e66293c1d78e4105be317a000c0011d5a00d483f84a30066))))) (q (q (q (ReplayFast.packedGroup 6 0xcac01b82d7113e227405b8cd300a903ce01687a50eea018402f814e81d303a4388889681d300b414c805f00c609343d287750e4a0194075871b067603cc074879f250e018c8c3871111fe22b42df83610316239a079c32501d3227c23a88a080cb1c6c03280f301d2071444a40e981d622640798065038a03a2079c06501d604f419b81c701e504f638888fe80cb03ac007805f00c6019414c824d0f4a1dd48a3887c80cb03ac02f806300ca0cdc6538d0911ce17ec079859b136216ea079c71111e10196032815881d3017c07488e70f4e2242074c0eb0242329c4fe8891053204f2032c0eb0d9600b48a384d506721b94271871d01d100de18f82b100be018c14c81c5059d00b600788710e2221e200ac03701d6003c030806500be3e3c07988e310f223ac00a88d50d1e207c3bb878102a2225c05b8367067600b461b40159f1e03cc475800f10f200dc471806100ca017c00a88dd090614a436b881f031e1ddc0a880b700a903ce7c780f30e2222d2079c4750e22231c45e408b8d8e18445434037811600dc04580f3112e218c46388fe81e7022c01b80f3011622b41b182cd01d6003c0a9826f0ff503ce045800f10f2022c460833f01d61aac0078153029605542a288eb0a1a2ee405b80f3112e0d9c3258e4d097103ce03080f3068e280445141558296022c075806100be23ac46a82cb02aa1f3c3ba8781029e225c0c7833b02810556075808b1182018480e91471145052e045871d1181022e7c7808b0c8e03ac355800f02a6018402f871110e222d42a187870616229c446850b0f9e1dd43c088b113b22ee2045c08b0e2222ea045c08b118e052c0aa815b1f1e055a0adc06100c622ac1a488bc82af01840318157069222d4431888c82af222c43188fa82ab052c045850b0e22229a0a5c08b118e0554075806500c61f343e788430eea1cf431788e7029605640ab88ab115200ee01d8aca829703ac0a588b711de1c9443188e4829719440a54159940a22520abc0eb0d8e018402f878102ae22dc47788cf0e4a185474f88e482af03ac03080630ca248fc0e0834b063a16fc0b1415581d6003c030806500c621bc43a887702aa19343e688430e7a18bc43988e70c3648fc3638d2f010e07041a5886c82ab003c030806310de0d24438408b8e22022a0a5c1d7247d022e1b180eb001e054c46388bd2546150c04540558a96143c50f91092502465c2cb838300a9003e00780eb917e1c44480400f801e0072056c70f1169022e7c788b480f30dd41bb88a6803b3e3c00e40379f1e23aa00ec8b5002f1c44475400f8d56018403280630a9e003c6f4836b003a3a8401b874f04ca005c7ce81591bd200741b5891f0295005e6f4801d0d56464c21d8de90d5600748c98fb506d63a84132854f1ace113c03080630f961d1400b85371f8615c46a58ee71f36018c0308f9914da145c33988e70cda3e7c7d084c7125e175446b88c311b6128c24f87f4806f1aac6f4801d232601e41d1838b006e10ec1c5407980be019403c836b1bd2007475082611c72097472b805f00ca07cc1448e4480f30dac6f4801d1d42098412e806100be01e470c8e13051207cc70a40799bd20074355919300f204d421d40799bd2133401bc5370e890076032805f0dda149c00e815518c10076376807926320a2c85c400f80ca017c031800f0a4e4b1c98b400f801e11bc1b4808b0a9e25e403f900d003a0cec01b408b819a003e137846f14da239c28b854f00ca017c0318ea102ae165c007815b02ba022c08c8417080644cc2bd85371c9e0a24075408b86ca02b48fd8def1a95003e28b8a6d0afa050c0dc816b22de01fc00c801d0232003c6a58def086d003e045806100ca3a4c7c3800f1ac106e6473806100be018c70b8289051a385471385db0bae38742008e2482af11d475086ab00c2017c031858f074a055c7118e1705160a041468e1b1c32389c384888911fe0a8446041b188ea1c6c44a416d8e2222220aac2f923e1054e9088526829709bc750413d80be018c0e3873d1322093a079c8b90a1503ae032805f125a3912074c06100be00e405c8781094e1dc206ec70d16a1030e37788ae804f15bc13b4015937600242458d4d002a223c410880124421bec013843b018603a4394872b01ba0d4c38f40e98df600241f6820b13de03761a9827e8187030c00a84f9080235cc75a40c3937613ec00a882109f2030c079841b01a71a0423b40c3802a13ec40084f90aee1362013c0d30556005441089bb1002009c00483270e522ed444780c30c6a0d4c3d440c3802a034c061888f0df6122c9108d4d001205540f040278046009a069c015017713e44dd8476802b0efc2458d4d1376005405d8545004e0094074854b09f615dc8cd40278c8e16c401340bb877e122c6a68693018e009400a864723b226ec0048237150a125a013c2370429005605d8015077e122c6a68009027a034c950802681a703542c54027804e03ac24591d9137604f405d8d4d01ba002435781bb19c21bec326850318b9009e09e801523b2034c0a586cd004d052e64f80f50176122c07980dd0d5e06e4205820281a7327c8ec84fb137602ec00a80090916328401384dd13aa0fec3268d7318b9009e4dd84fb105210f436983cb0766034c3648026827b0efc3fb80bb23b2002437d845d25a902ee00a83bf0796) (ReplayFast.packedGroup 6 0xce01984750af1004600884750ca200cc2ba8471029a00643e5807d020100ce23a8107006500463778107218219443568087022e0b0402786a30b4a004452380ed142100460838011010d045e0438107002208c408b80210299045e0ec8363020e19445c1812b1431021e083808724860f0432880bd0b960d8c08b814d170604c409791b8822f041c04392431a2a19442e18100822304dc24c4087810e1a94085c2310139028623a824501a2155a043c6a50b421a5c37786ad08be16841b186a50fde1a5c08386510d060a0c1c286d3010e39ac050410788ea372207ec70d16a903de2d18a17055103c60cc8bca81d324dc4ee40e1888a325206ad1530b023ffa066c6211a11031600291d2801b018400640af908a06f42e840a78aca1222007c00f0cf5029600780a480f7003c9114073801e1eb2038c0e1053a0a944d2406983ae1742033ceb10f3101361eb8a0b096900160398329064a05ac500831d0092054c00289650d8e32dc0ad4005940201241448153063a0a3c22386b1021601cc19483250dfa1bd41b380050d4e1a6c8f9829117c6029c026400582a60d9c18e8049140200140f88073064a0ca40858289051e111c14886fd17c63314026cb5d16c22bdc55c89a3044e2d62002c15306ce28040248289063a0a3c223804d00e60ca400d81af05ce035403382f115ee24ac4c18c750e5a01a442f80f701e200140a28a4280d3054c1b3836900f5019e02481af02a60d9c00d8369051e0134033806900f621ea034c15306ce042c039832517b5019e0268049051242cc1039022809b0a0c024c0490296186409e4049863a054c0248a01070e042c2028c5d02a602b40a5804d0db6187c085831d02a901360a980491402042c0a78387009a052c039832500ce02bc205846f030e055c3868b49162e0ed4582406782a601245008293029e0c741c38abf209e012c026836105761bbc35880c5051603a48dc88930d920684249811f0bce378c03391dd02b10126085807111fa0c74034904f009201cc08388f7027a052c50080ad023a104406682ef05e224ac73f84a31e3503360248073063a01a4083811d0296044420380fd027a294c2de869b09ba18640668411015a23dc19281171e323abc84384c709462c2a08bc073064a07b451f4111819a052c18e80690092041c08e8411027a02b4827807311ee042c19282ad02a2044408b81fb05e63cda08bc2ad20d63abc84384a3132d0446024810b00e60c9417782f102c60a7478a40cd863a01a4827813d021601cc1928cb70d3616f406682ef02c61c340bb40cd82160c74034813d196e1a6c2de82ad009201cc083811d0296101c07e8cb9082202b447b8325019a252c0928b0a819b012408581fb0912131c78c4069820e04f408b8073009231fc085831d0206066c0ae82ad06ce03340d080691715041e08b81070216045c088815d055a0d9c039831d0092066c175826b0b2223e20b5c10b0b25045e0a5810b022e187c62e4117827a042c0398325061e0124039814b063a147408f840701fa23dc30c8117016e17ec085832500e205ac4ff8b51015a166c58b816d12c22c9a0b6c4bf09ca134459f846f160905ae024807302960c7428e811f080e03f447b8619022e02dc2fd83250e1a05945aa80ad03da166c58d817702d605b459584bf09ca13445a1846f161105de024810b00e60c9415689a5053a3c54178906a82db1b2424a84dc82bb0124039818d05e60bc40ae416b82d60d9c44081cf246105ae1b381d518c5058e18a8b5e82bb361c109906a809304f418e804901e205140ad4159818205620adc10b11f105660858073064a2872053ccb711f1012609e80a7029e147418e8a010091055e5a687fd163505461f5899a829f105c0a540af8c3e052a053c07300e2029c18e80af029e0b9c0a841559976188a0a7c0a7015e0c740a785bd02a701cc038815182160c940e4414f814e052c18e83430be6413c20b861f02160ab4039832914022bdc1cd8a7082971a7c09ecc5d021711d475a831d12a103ce026838681d3280418e81a1193101ce074807301e6280423a871481e703a40398a010a0103a6500831d0a3a20dc0748a6701d71c4455140e994021c6c3868a6a81b30a042234071865e01c2056c51501b2035434c869b096a1bfc61b4071815a03a4190832b00e103a6190832b059a280418e810b14d6146c8d28a010c422492056ca0116fd026e03c870f0451020e324828d1e1501e659b897308ea24ca037c33b234901961b3833b02ed018e7c2843880c301840fe8217215101864b3910c80bf36446e685db1bb9011e1308e28806f453c84681ff21d100b60238082803b026c0378e2e801f003c23a801c801f003c385871311fd005e29581e4802b08e446f8184801f003c00b888d006e226c00a887f00be018c48981c51429003e00b80371136005443f80eb00c2017c031833b1182003c3b9876f0f464a1c95b88a704a62afa007c02d002e018402f8f8f116a276400b8037113603ac19d8cb70d8e239c0f6869b11820054007805f15aa0b9c1c380791d6249ac7214037802e230400b80eb228e02b200bc01502da017c0318299002e03cc1284017805a065400b80eb006e07140c781b100ab0cec0a2403785320194016800f00c2017c031824d0f421e943d987750e4a03cc0c780e90f02)) (q (ReplayFast.packedGroup 6 0x1c5c5808b3b09ca0ed4826401789ca416a005c0070cde01b2004c415082e4694370869b081a0cec004836308060404326805d00161fbc142868280170d8c34d83570eae205c11a801707620092004c417082a46943268471000e0cec00489ef1e1619e414681588013105c20a91a5067603fc08786e100ba11d42068699021212dc03b864d15961d3420184710a0a0e1c1218007055600240ad80d106d615e4003808f005a0b6401b800b032a16044a2894912ae0ed489a4009882e193420a91a501fe0174084840d0dc21a6425b869500ee2b2c20184710a0a11d41c38007075631bc6b3921b0d6e057c04d8575001201e4047802d01e218043888bc680130dc4396892b1026262c27286010011046e8738fa30a4243aa068c3710e5a24ac409898b09ca18048af8edf0236034203bc417094901ce5598b15154d01b66fe8072802f005c226843a80670d8c019807708aa009409d80a900d9056e3268a9482b309d428883aa80830eac02041578da629e20aac6d30369054e36984ec82a31b4c27b40799f76454c290914880d301a403c414f891a026a0a6c28903e20a3c93740d181a23dda0a5c95701722e220a2c711152504f65728377152104ee2a88330827314e404d41319c1a026a090c09b137e157c3ec411b85da24ac1da82ed12722012068d011084e39da066c36f0eae262a039cbef000e2fda032cd050135017e02f8299053a24fa02fc90b1209016e37d898e805b00140688131164e00b452d805b165604f406689f30276311a02dc131164e04f401684ab14b500b60988b27027a01cc4f9802d0d0e03c2016c07313e62cac0168131164e03445908065133225fc02f8b1f0f7a0c6c02d406583da174c03989f305da019409e407382622c9c0688b2111660bfc3da87af106a1e3c41f87bb1656046c0788c8100e5046e09e8833188d01ce35f81cb0c0207b444280c5043e0874331837b013201ca02dca59155500b662d8afb027a04c459380d1164204844f980cd0d0e2cac52d80f103da04e44cc805f02363aec3de883d164a016c52c88850c82249c5558703126a0214432802d00d6161c724413982622c9c09e812113e6033452d868701e207b4032412182622c9c068813b106604f2068c1390279017e41881c7190203c402f8831191e2c943df8b2b02421c2c594405f80be27cc2fd860b01a22ca202fc14516521b1c02f860910762c9a02fc00523ca072c9658aab1062323c5738b25133216ac02f8b26828b00148f281cb25962aac418860b191e2b9c59289990b56322209dc13b027b1b4c594413b85c203c459081cb000a04ec04d813d000a02dc5dc80e1017224d40cf91471a0a296c39687b1155504ee0788b21027603842868145016e38ac23c856909aa296a0a2cb2105c2072c002813d8daa03c209dc0f108fa15a48a38a5a8273001c3df41318e1a2caa041c08319dd009e0418026825f020c726412b810634da094c0831bc5045e0418930820f020c66a410181062be207bc08306f103b604191b081d3020c38040e588de200c3e188f881bf3f547c085211fa1035e0418786814f029c03840d18d8e242205fd1d90af61d1205ec60901c9026e04d847510d102be0f681708143020c05f405f8396017a019c5b1003e08fc019822f0275021e2cd866681071aac93f8c5c80d301a432f8659182901e6602865b180d01a65048c0c80c30d8c476801480bf001424d403b855a40a2019c2c7063100268ba917b0a423f22003c0070c3611d44268578800f186c252861b0c92213401d874d000e0024142847501a214744a8883b015e0774596833b0d361a5c4e88343017a17241438d7710ae335c077840d009e00cc39688131a163a64030805f09860cca019cb2d13a249bc2fa83570dfe00ca02fc5d50196017c52b83d480c3314c0308709040213143c240619b9e42741029170809f023c07880e90a4900460c8819712a6256a003c0df000e002430d86490d0611d40d9828d002201d414981e50fde0d7c37f851d00672cb437083430d32349a008c61b0c921a0c14682a30cc2465c21a81dc800f186c324868301be0a34004861b094a0e1c32481b30d060a4442684750022147441d817308e2292459686990d2e0d0c29c800680231bfc00880090c36192428e883b010611c45248b2d0d3215041a1813880231bfc004861b094a0e1c32481b30d060a4442684752436154c2aa899f0a3a20ec59686970686001e2e48007081a29041b880610e59002600481070d2e39aa004c1070ca2172c019826724861034004836b0dfe0044027847501a2091420486e10e9a1a64365814d070e02840ee853f0af201e2019c1072486004403480870dda1ab42a38e6b029a077434c84750812103405080330a8102861d480a912ed021e328810700d2020e73580a10d1901a60088475020e490c03484a5109a194490d80ab009e15d40ee80c316e214743a68083010e0e1c90d840d0cf209ec0af807980f21cb45204079870e2904030c92b09ca1c3c030904b00f2375c2908d62810f041c36c4069895a2db2027c10708ea194400880690b96075c0274069820e1944041808706ce075c06b80692502330a043c1070d2e1b8c23a8011067204a2008c1070d5a2be404386970b461b8c19d8010810f041c32885cb2486075c00880f708a60bd2027c8990251) (q (ReplayFast.packedGroup 6 0x11a071c0e3182504be35d86bd01e1048615982b114a9040e0e5806881e703148ce40df83e2007c0774047808e23e44a8834081b314741a040ad979a3074608862b184d0236386819d14cd021653582a5154501566ad8db1007a012e26380f0808f0d0402a80ad06de1ba430f808d1ce2111c82780a90096011c9338084811b0d04046805514da3ac428b8837015a204c002800103da24a438d8788815b0d043748417068202b4374861f12a2023402a8cb70d8e3ac434b869501b2037c002800100ae09ac15682870502099c71886390249037e1a08cb719721a6428d808d00aa02d40a080df0be61ad40258e29088e0a9c2c7809a81bf0d0405a808d00aa32dc3638eb10d2a0d9c097830b0cda09ac130829481b30d040568951011a015465b86c71d621a6c34a851b19720014000911500ae09ac15680d919320c2c2de82a70b123b1c05a40c181822d6a056c341011a0e1c65b80550dd22b5465c81410206146c36380f31d6215f4200840b0b1e0014000890f015a34a46d740ad815a07f46db81571b6102b686b815721b902361a08517187101561a0851717160d9c2c68d0f157e0e1c41b808d055a1b9434d82e7008a0d040818054811b0ab455f898b130600140e39029053a0a643c54045800a36b481c820921a5002e336814707e900261a0817b0dc21a6400580090dfe02b40ac8007008a154c94082ab02b5002e1a0815902f6002c370869b0dfe1bec046868305020a141ab408d8dfe1fba005c34102b2002c0bd86fb02b21d3405e85530a9615441a086e10d964694056800703be023405d8dbd0d8e062c4e983f710ae288401081050242037c0c681f9070e05bc0c78f8d0a4241120c7c601131506361c3905b20ba41242c0837083170e1c05d841b026e416c82e904920a2130c39640a7855a40d4053905c82f70d043108158805730f43878711167605ec52f400989662f9c67a84b7139e011423b83410316016c3ea80bd0dfe02ec0048acb1b7a06340ad82830cf21a043708ceb0d9627bc08285590056063c0b78a2a831f325c30088f5145216043818c3d02f62a3a0c6c0ad0681062e1a0805b0faa1bfc37d91a501a609fc056871e80b709141a040458df21bec37f83cd096e012c02292b100b5061e0e5893a830b1a9c18391b882bf144c24791891bea276a09cc14f027103b60af814f01d9045605e814f022905de23d86bd0e4d052e05c814a82e7053c05e8513027612cc1df811591e604520b7c0f10aca1d7208ac439022905b605a8100822308e404e82c90d1217bc1b1835b0c8e494414381111fb905ae11c80330d4a0a4c2b640338472191c1b18757050a0a4c7ee84650c7610cc019415f803e49448dd40bb81760d020aec00505ad02ee27e80bb1ae6102c51a40bb8d9213f4282848b15b235cc07a84dd07f602ea0acc54b11f1055609a8596829711ec25441378bf60d0409b813f8d8e0b7209cc0bd027104de09b8263079618044414137826e04fc0a5870f0e22180459d414b827e04dc0a5860117f5052e09f871d0c022d5209fc13f000e04dc64b413f826e23e209dc14f017a12d209bc3cb08ea04dc3e886030e362d1209bc1370e3617f407e4137826e18045a841378e22180461041358a3e15ea092c51f0875048628f813e813714ec04d41158a7e026a088c4350135039e2b8809a819704dc04d40c5826a026a05fc549013502f62a2809a816b150c04d40b38dda026a030c64300c102c600286b8814700147d2409fa12a02fa04ac6c3018901ee00280bc80f3001467e4077800a087203ac005043501be0028b6480db0014845404380a2010a02ec0051a61015e00280a2809300140584037800a46ca018c0051325004602485e08017105c426806d00161054008884d005a002403b8007121a1c445e382db150100468d280ff00220a4401880370526013c2ec8f19098e4232027d14f098e3d6201bc403109a004414891a501fe00c433c8475006e0a4c09281ff211100de8b48f6d0af202ca018c471081a100c14891a502121b8423a884d01fe19e4004916f006e00c42ec85791a1a132c2618f2080630f7c1f0805714ae013c8868f7721523b7c73b818903d6027c018809500f5013e26385791ef500de34c84b7006e013c8b48ed309463242027c57901ce07fc522909a806f455c84981ff21e100460368037082a004200bc2830e0e315a008c00908e245bc3708699081a11d48d28109096e2134036840300ee001c03a806f03be017408780ff00f200441c380170c02262c2bc804f011e07a40168bc714f6284c0a581708023001c0ef869b0af2315c68580b50722180400840b58d2e118411d8e97004a07941d840118d2e3a5c0f283b11a16136c065823b004a0444008812100d6160c57e4079800e077c37086970d321bf437f836d0e0e1d3483285791a16079429c801102420e4405a8601038e272c57e857f20b501d68d2833b234a042420686e10d3212dc34b884d0806002403b800703be043c07f816f024601d41c380170c02262c03c80d18af2023a03cc02d159a13c453d4017870e005c7ac8ecb2282453c89b8fff0946055200bc98b13060dc4495872d038e005a03ace9700e901b656581150b7d00de426800b88ea03c4004840d000e11c420a883b12a21a64084833b096e002c01b87110e3a2fea01bc1df088a) (ReplayFast.packedGroup 6 0x3d402b40558002012c0bd814100b6015404f81d523ee03d408480578e1a05ba02ac14100b6077c0728055009605ec004849d055a14f40d5903102a21f840ad87370036015c03d8d7100fe0fdc719902d01224c3a03dc00102f600241fe89bc80af0154025853d0282016c0d580c9000205ec0048149026e106a02ac7190097012c04f88f8809700040a08159177e04a40258a6712261ed441a814700b62d446408b488097000409480eb177e0a640a08159038a244c38887b512ea1e8c12a80e5170101263888962808f0ef4182400181b20002022c15f11f100f61b18854806b02fc0eb40318e1e297a010c7191691006601680af01e10046548871b14c1000600880470002068c1de81df082e10040ec81e9004208340dc8031000a082c00c81f52076037c26380b0806328b4107402180024bf40d14019808e00040ef82ad037200d4244902880231c34018400183b20002005c00909690006002803d001601ec022820d03720124025828701de00841fa8019000200440498812803306e400580ef0032007c02381e3077a068a025c00b00f601140dc804703ea317c1de852d01dd012601e81b9001630fc1b1804b06b100f60dc800b187e0c241c3828b06b9002e03d820d008a002c1498285000206e4487807d07ea00f402a80f103fa1a2a005c1b9041a01240f480570af219b4323800b050e01ec018811d023e021438781fa810b11940b081a080af01240f4820d0cda0a1c03d811d016e020c023817f0d361d5c34c81a3077a17ec03d80450002083401881f500ae14b40ab80cd102639544aa80868093012420081a280fb011c62f81f5077a27ba024c045041a01240bf869b0215012e34d817e809307a40008031009206e47a391a32226012c88b407b882e068a024c81303da0232022c20d03d207640dc8031008e07c41478eb1040e0a4406f801b092e01f40d1800500f60114897903f0092445a03dc031008e449c81d9113009327d40e583bd131501160dc8031008e01144fa80492072072c104404990261cb432e865f097e0ef409e8569153501160dc911d008a3d32018c1e900620834023816503b20a0c00081f7007f00ec5aa4031841a00c45aa81e900771c6c610403183460ef40f4804702ca00c400081ed0076016401f403b88020ef401d81e9008e0594018800103da07d401e81c1052619b447c804702ca07640418aa313d22a4c0888121110d00c60f4828f03b200c4023816521a6436c0f881b700460a241de803b037202741fa80df0d161cb2018c28f03b207c40db8291051201c40428497013a06e41de841700610116263872c8063037c758828f0522011c0188049008a02c4034872d040213042b4403f83b22a8c4f48a9300f629aa01ec001007e00f42ed8cfa8077011c0ef8089007508360cc817e8417243c758803084130ef4034420783e2008c1fa4205801202ec6a0420382ae08064f68a0283ff007c00d81a5047e18e20fdc38706e2023c0ed41f9801202ec1fa829f091e12ca0fbc1ed00a7014c535416b832205aa04fc09f068107be419834083d735ec1a0408b81160d02003c007068107a641b834083cf07bc1a041e5950e0d020f0ccdb0681077612c834083b3343c1a041d79ace0d020eac5670681074e138834083a33a7c1a041cfa2660d020e4ca6d0681071e41d8340837f1d1c1a041bd8a0a0d020ddc4ad068106e663c8340836b2cb41a041b3a5560d020d8c691068106be8e38340834746941a0419f8dc20d020cec6dd0681066e365834083331b1c1a041978c420d020c8c6190681063636f834082ff1b941a041738a1a0d020b5d2b3068104fe735834082530ce41a041238c12302a08ac84d068103de0bf834081db4c6c62a9282809b0d0428a80090ca20f4c026801b03a203da060c13f068102f695783408137048c006809a80fb008c0ca400d8682050408a817b0276031c05e80e502b606340c8800d02e6125c11b84d5068202f40a784b3077e03941d9813b016e1be4059817f052201f406081291d9901f61c383b3000a290409b807c81830d041c380050bf61b74000805700fb262c409808702b100361a080bd029e1be425983bf02b6068c0728243016602ec24e833f06c608d40ca92a302d60a3c1498fc300fa04e413a857901da15f4060800d026e0544407926918d22462060c3410dba03020cacb83046a02720c8c0bd029e1be425980bd02b606441438496832302f40ad83bf01ca05cc5c18235050a02720c6c341017a053c259813b082204248d2418b868202f40a784b3077e02ec0f741158682145405e804d017a053c25983c507a21be409d865103a203dc08a8497046e0a1c76640f786c6261204dc341048a048c00bc141068202f40a7817b0966039466883bf027602cc05d808903be00ec0c880f502b60ce4082816f08ea20ec310869b0d2e005c14188570af206fc04d818b06a203da00bc3410c4202f423a814f096602ec6838291026e005c2bc818d1fad05be0ef80890176127403882ad02de38cc7868d71012200a498d87370fc24a0c0a884c50afa15e48194191821200ee1a08005106e01c401d417b8a2a0d02091c341029e2db2062c123199a03120b7c1df011201c4156903082bf146c1a0415b82be20620acca0511f9055e3888bf0828f2ba41a040d7816a035a0a0c3410676)))) (q (q (ReplayFast.packedGroup 6 0x71403787b50f1e00c400f805900e9007e017808b005207140a081e50d2e007c2e689d100f500a64eb86031399007e03f808b028200740f286b30d360ab4158810f0f5e1eec0188093003e1bf40c98d0718ae00a4004401f803a043c3d787bb0282079435982b10116011434a802f003e00c4049803316f6180c5c04033803a043c3da87a300e201fc5df802904aa00240838974806307b401f402f91f2022c00e802500531c6c5df816916a900965af8c2114d2275a00fc48503c2011c4b683c915fe1a8c34b811719d5007603f8052801b03cc49f400b839e002c016400980121e2a005c1cf0bf100264a68dd4800b240c064400381c2000600f80c1003e00240ea80b7000a05cc0248be7026e0ecc0e8869b0336152c37c81b1000602ec0a081eb016200bc0008475077e01540198167103a19b40ca823b02aa0a140e0800d003a002c4fa8069004e00c407c811e8017007c0ea80bd02e601245f3813707ee12748b88ddd1efe39ec8bf84c7005203b2004c049001205ec058800a8013013401e80030a260024080804909660efc00f819f0d2e1a6c25a86f900b6215437e8361018e077c3a6823b004900f6289801f033e1a6c001803d0095013607284770a26002402484b501520134001812d24a1013600f8003017601340988139019648f428980e508360f341df8063034a3a5c23b404d817615e2024c01f0d3205ec0cf401f80ae0234004807f013e000c05d81c700960d8c0ad801f046a03bc024818513d501260678b6b023a0462017c0030dde001c02582bf0099005e024830e800701fc001800582f60214004811d0975000e001857d017600146de870f01350016289800901ca000c2be83870176001400b8087032e27ac069814f091e12442af855b0a660abc08d4017800a000c05d872d0ab60202006c00d002d00162898009028e016c0018387009e053c09d84b3016e0ecc017898b10260504101818f0009013e0a3805b00060e1c05d802f0e5a262c409848302821b04101818f039630b43878120805f144c004857d093a45347fe808f1b82025c043840b097644d405e802f009e03b2043c009033e021c34c81370965023e2898009082e10345b3819e810f03548a740818ac2026a001c00306e205cc02d81471316204c040819f03aa1a6405b8673076604dc0a080050405020600180bb06e2152c0408173013a27aa040c00306e205cc2a5811d010a12ea001c3870102000c05d819703b6144c004840b097627ac0a7808502a9000e2898009093a067c34c89a7096602f40428137081a453c7ac8dc31ffe054c04b817d101a03b48ff800281030e1c04085130012013c05e80870975013e28980bb009e1004068404f8a2600240cf869909660fdc09b804f228102061c3808f010204dc205817303aa450405e804e810305cc2a58387010202ec5f3809d82aa053a047c17301760fdc0f3848f17cd02060b980810b1e08140fc808e80f303148ce406d8332071a015c4750055010e38789408063010c013806d03de1c44018406d8e22298a021c70d0e22299a013c711004d00e603f8a66804f01fc013865d14ce11d4018402782821c44013865d140a27fa013c711004e15a401c808d004e0ac423c804301c2002425a84b3016e0ecc05288390f720272021c4790072027c0468043004e197c32e865708f611f4016806d07b6135c0738078814b17ec68b406d8bf6166c15886bb03da177c420872f0126065c0364079837a23e2039c3f3021d00e60f687110086009c2cd82b10cbe197435d865700f200e41b7837700da06f423880a5182e20bc03980e1037e1a6405f40738ba62c540398b030d12265205fc513001225a425940a5805a120c23d80e10a2604ec0c580bd014a45a42608f6c814b132425f8f7680731aec04987bd0f82216441f85df022a00b438784c9090611ec25f803901c23ddc05e813a80f31804013406d86de2d5c4d0868902c5010e01382b10d7603fc0e687b50f5e20d43dd8c330bae1c1404940278cbe197432b8711004e2d245a381970c821a0c8328697038d009e1de87110cba197c0038b570cae190c01391cd0446244c3d79287068a2adc0ff85a304860b346a78e9a804f197c331865d0cae1c44013800716ae26848e680610446058c55b830318fa0252013c2cd05da07b415886bb0ba62d245a3899d092e07c40138ab1131601e40c087bd23ca1f24087806d00860d1496d81c3044608ac0c1856d0f2e16640528858804f1904375876706c608e435186970556009a021c99d168e0bb4158809d021e070409483871562262c78c92db017e037c3878fdb0086361a094c85d050a1a2208fca31152e2d44603881b183104760048085010f12d420581ba800b00140434113800a30c206dc00501b5044600285f6821b00142ce4001821a0002087c00512790426002923a820b19f400040ff800a1daa007c005001d03ee002921e81eb06cc00040df81fe000205fc0fb000102f607a80008163042400040af821e000204fc19d0001027600282d08127001417d4091800a0bf2046c18d000102160828000810306440008113017901fe09480008073057c289803880fb1c440c3407b8002057c09481410cfa33aa025c0550096015e000817b001210444de404b81ca11dc0008141013e05ec02a80e50102016c025840b143e) (ReplayFast.packedGroup 6 0x240018b4d0002000c0048159000e038449d80b9001e1b0c0f6818102121ebc180800105620bb407085d3169a071c0de869b003203340bb859f168d001e004800300260024003807f125100260068711002a01fc004800f000625ac0088083001604ac2398125018500560018c968023000c4b1400980220564007807f002e1c6c07580010ca2001404f808d0bf6050c07080b90d8607b4084817103021ebc0048363002a309c2cf87ab01b6234a00bc0110006005a008c00101c2056405c800f0006001c388807f15261b0c0f6810903021ebc4c591cb00222fd40af816d128e167c0d782f71821004600080e1000e02e408981bd178d003e00781590036007403f8011003e24740b4893e803f007400d80050bf605645348011001e01fc38889228023000400e807f02b2071400d80050bf6000c07080b902ba1ed43c7800d141a028c0f68010803b2efc00dc003000e4714001800f000e056403f801b028a0a640e2800712261c443da896b0f461c7412a8bf508e62dd200dc001037a003c03f81590006001c0708a61127600b405c811308ea2ce2007c07f00362efc00781590036014c00285fb0ba605a4012401b801e000c0ac8007138e2d340448a93089207b453287af0bf6472c3dd8105027e11d404a8bc70d362fd41b780791315003e388800f0036001c03f89248037000c007801380fe2982007c0270006174c0ac82ed03da1c440078377001a26740ef8ab10e2e05a40a68b492042325c33a8106801f1c4438680950f7a4794489899d000e2682001c00300fe003c00d8a6b00261c7423a81328037004c2e9802a8027003c00d80390e22004a00dc00f0e1a014a009c07f1545003e0ac859b0c02072c039856908f611fc24081ed0396180436182b10b360edc2508b6900ba04443d780510f1a1ef441e8077012a03ec048800f110a28f404c9235031206b423592e4801b001c1de8004801702cc01a4005803a1c340a088fd00020384005801d00260014006801d0e222cfc0e781e5005a066423d856916a1002e387801c800b23e4017801b000a05044e881df003a01fc0458eb100161bec37e86430b8e19b403d80af016245bc0bc8711160a24fc4d08b5100d6009c297400b800201fc002814103be022c75881e50d2e006c156801d0b920ecc005801f01c211ec388800101c227fc086893e803f01fc083840d070e0024520401b80260072006c01d001a004e3888038801b006c009800d003e2d2403f80050382043c3d787bb003e2d4404a8009003a009c58287b5108619440308b57191a035c47c400d8026000400680e1003a01fc00b88f90e22045404580a114ce24fc0978b51001202e40d3400d8156005a002c01d0e1a003400280d901ee180400e871116a10036006801b8332079447c400d8036005c0008141001a007403f8e9b003e03844ff8a6716a22d5c15886bf012a167c0f087bd1fd200b2006c005003a007c014870d0019006e386801c801b006c1b7807f00122d240068b51011623e2006c0011d362d5c03f8a6701c20074013859f01b207840e9896d079e0f0401683b3160a2e0c23d810d0a460032014c01f000a007438686010047036407b8b50803f1c4400e401b803a01fc0a0801b06ea279430180d901ee278a00dc14113fe180c06c80f713f500160a0800511f9004e0a088fc800b004c00e807f000a1c34004400580260dbc47c81e50d36042c01488f903ca06640e7815f00fe0ab4237801b015e02c48b792e10009006e0008d0703e2006c01183d919d5001601488f9002602c40028291003d001600082ad03ca066400280e101723acc75581f31d7d001600e807f028201f4002805f203d004e009802f88de23e2009c02911f2079434b8199002600bc82481cb0062423c0f990ed050e4554140856d00d100c614482910ada01a48aa402f8282073c0af807f070e0a141b1802f015e02c401881550516019424340318df6153c020401383ca1a5c156802f015e02c48b78013006600c401b82930df60a2c31c403780fe0e1c05781e50d2e1a6c0e7815f0b2e0a4c1458855035218fa019c2ad209243b40e58a0c802707940cc82ad005e45bc05880af0d2a19b432a801301d200c4824810322a900c6156807f02820e1c1a7834d06ca038c093886b0009004e0f28199055a00bc8b7866d081a037c05880af039e057c05a8135024a029c0818012805323e40f2869702be49c40ee82ad081a00a4017c9b7120d00a647c81e503323a6c336869724e2007e00e8bbf0e0a071482f401d828223f447c801f003a05040e781e5033200c4156807103be022481a8029005e00cc0b481228063000407081e50332073c00f801d006600f400e801f039e07940cc80330062020c15881cb0c12332c056403397a2308460a847b0ad100c600081e50332073c00f801d05620384018810901721ed441a8033006e2f446108509182900de0cc82b1006e00f638d8b4c806f1c6c01b8b5480671a1423d8bc719162f42018c96b12ea00dc4b7401f80020074022801f0ca223e40e781e5011606d434a8697038205d492180e10766043c3da87b70f1e20240188033007a07b403b82a5005a052c4a1403d81e2052c4b740318f6e2024018871b00672f440a5897480632d7c3018b54805f00045d886031751007e47c802f00e20074158808b0052)) (q (ReplayFast.packedGroup 2 0x40e4847516a1000603f800d001e001c1b580090006174c53081ed00021bbc37880f51316019c671400180020024070800b001a000c007800700222ce4272802d037a0082008c12b061d002e00780070012000c0068a6103da174c18780d906d619340058475037a2d340338b391b7a157c8534007801a) (q (ReplayFast.packedGroup 1 0x40218002800b1c44001c0010282000c01d80030e3a11d45fd400182820002001c0030cde0014000819101f9000e0008023000601b40008a3e8007) (ReplayFast.packedGroup 0 0x5ac00384750002000c00280dc800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35470 : (runProg 6 (evenMask 217) (s35470,get4 s35470 0) p35470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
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
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h84 h87 h96 h100 h104 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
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
  have good : Claims4 f s35470 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3679,Z7464,(R u1 Z4 1)⟩,⟨(R u20 Z978 20),(R Z5350 u96 96),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5851 u127 127),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u20 Z2670 20),Z6903,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4211,Z7594,(R (R Z297 u69 69) u72 72)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z5480 u127 127),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u57 Z2093 57),Z6184,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u104 Z2923 104),Z7042,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4731 u127 127),Z7717,(R u76 Z582 76)⟩,⟨Z1372,(R Z5603 u96 96),Z1372,Z1372⟩,⟨Z2274,Z6480,Z2274,Z2274⟩,⟨(R (R u126 Z3210 126) u128 128),Z7196,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),(R Z5207 u127 127),Z7852,(R u7 Z714 7)⟩,⟨(R Z1578 u23 23),(R Z5751 u127 127),(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨Z2461,Z6806,Z2461,Z2461⟩,⟨Z3473,Z7293,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3750,Z7500,(R u65 Z32 65)⟩,⟨(R u20 Z996 20),(R Z5396 u127 127),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1874,(R Z5867 u127 127),Z1874,Z1874⟩,⟨(R u100 Z2709 100),Z6928,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u1 Z392 1),Z4359,Z7620,(R u1 Z392 1)⟩,⟨Z1197,Z5506,Z1197,Z1197⟩,⟨Z2145,Z6264,Z2145,Z2145⟩,⟨(R u121 Z2960 121),Z7086,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z598 76),Z4964,Z7746,(R u76 Z598 76)⟩,⟨(R u20 Z1396 20),(R Z5619 u96 96),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2310,Z6572,Z2310,Z2310⟩,⟨Z3319,Z7223,Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),(R Z5244 u96 96),(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨(R u65 Z1692 65),(R Z5778 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),Z6830,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3530,Z7342,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3792,Z7529,(R u65 Z64 65)⟩,⟨(R Z1074 u69 69),Z5420,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1924,Z6004,Z1924,Z1924⟩,⟨(R u126 Z2800 126),Z6961,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z466 u12 12),(R (R Z4467 u96 96) u127 127),Z7659,(R Z466 u12 12)⟩,⟨(R u121 Z1274 121),Z5540,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2193,Z6336,Z2193,Z2193⟩,⟨(R u57 Z3032 57),Z7127,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z4989 u96 96),Z7780,(R (R Z651 u69 69) u79 79)⟩,⟨Z1461,(R Z5636 u96 96),Z1461,Z1461⟩,⟨Z2347,Z6668,Z2347,Z2347⟩,⟨Z3376,Z7245,Z3376,Z3376⟩⟩,⟨⟨Z864,Z5292,Z864,Z864⟩,⟨(R u100 Z1741 100),Z5800,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6853,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3577,Z7384,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3859,Z7567,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1109,(R Z5437 u96 96),Z1109,Z1109⟩,⟨Z1975,Z6080,Z1975,Z1975⟩,⟨Z2839,Z6997,Z2839,Z2839⟩⟩,⟨⟨(R Z517 u12 12),Z4639,Z7696,(R Z517 u12 12)⟩,⟨Z1331,(R Z5571 u127 127),Z1331,Z1331⟩,⟨Z2241,Z6414,Z2241,Z2241⟩,⟨(R Z3118 u128 128),Z7171,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z689,Z5036,Z7817,Z689⟩,⟨(R u126 Z1533 126),(R (R Z5652 u96 96) u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2407,Z6773,Z2407,Z2407⟩,⟨Z3428,Z7268,Z3428,Z3428⟩⟩,⟨⟨(R Z913 u84 84),Z5320,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1782,Z5828,Z1782,Z1782⟩,⟨Z2642,Z6885,Z2642,Z2642⟩,⟨Z3633,Z7428,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3713,Z7473,(R u1 Z10 1)⟩,⟨(R u20 Z982 20),Z5375,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5855,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u20 Z2679 20),Z6909,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4251 u127 127),Z7598,(R u7 Z306 7)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5487 u127 127),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u57 Z2102 57),Z6198,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2947 57),Z7047,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z586 76),Z4931,Z7722,(R u76 Z586 76)⟩,⟨Z1379,(R (R Z5607 u96 96) u127 127),Z1379,Z1379⟩,⟨(R u76 Z2278 76),Z6496,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3231,Z7201,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z722 7),Z5217,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1611,Z5755,Z1611,Z1611⟩,⟨Z2484,Z6810,Z2484,Z2484⟩,⟨Z3503,Z7303,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,Z7512,(R u1 Z36 1)⟩,⟨(R Z1044 u23 23),Z5401,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1893,(R Z5871 u127 127),Z1893,Z1893⟩,⟨(R (R Z2740 u54 54) u61 61),Z6939,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),Z4399,Z7628,(R u65 Z418 65)⟩,⟨(R Z1206 u23 23),(R Z5511 u96 96),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6280,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2964 121),Z7092,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z620,Z4971,Z7755,Z620⟩,⟨(R u20 Z1403 20),(R Z5623 u96 96),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6588,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3324,Z7231,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z823 1),Z5266,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),(R Z5782 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2544 121),Z6837,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3545,Z7352,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3808,Z7537,(R u65 Z68 65)⟩,⟨Z1082,Z5424,Z1082,Z1082⟩,⟨(R (R Z1949 u46 46) u54 54),Z6028,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2809 126),Z6968,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z472,Z4543,Z7674,Z472⟩,⟨(R u121 Z1280 121),(R Z5550 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2204,Z6356,Z2204,Z2204⟩,⟨(R u121 Z3047 121),Z7139,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z657,Z5012,Z7785,Z657⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5640 u96 96),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),Z6708,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3385,Z7251,Z3385,Z3385⟩⟩,⟨⟨(R u20 Z878 20),Z5303,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u100 Z1750 100),Z5809,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2607,Z6863,Z2607,Z2607⟩,⟨Z3591,Z7393,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z259,Z3875,Z7578,Z259⟩,⟨Z1114,(R Z5441 u96 96),Z1114,Z1114⟩,⟨(R u7 Z1995 7),Z6108,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2852,Z7005,Z2852,Z2852⟩⟩,⟨⟨(R u76 Z523 76),Z4663,Z7701,(R u76 Z523 76)⟩,⟨Z1339,Z5577,Z1339,Z1339⟩,⟨Z2248,Z6428,Z2248,Z2248⟩,⟨(R Z3123 u128 128),Z7179,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z693,(R Z5041 u127 127),Z7828,Z693⟩,⟨(R u126 Z1545 126),Z5732,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2423,Z6787,Z2423,Z2423⟩,⟨Z3445,Z7274,Z3445,Z3445⟩⟩,⟨⟨Z917,(R Z5326 u127 127),Z917,Z917⟩,⟨(R Z1790 u36 36),(R Z5834 u127 127),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2647,Z6889,Z2647,Z2647⟩,⟨Z3644,Z7438,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3727,Z7484,(R u1 Z15 1)⟩,⟨(R u20 Z986 20),Z5383,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u100 Z1860 100),(R Z5859 u127 127),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2694,Z6916,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z335 7),Z4291,Z7604,(R u7 Z335 7)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z5496,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u121 Z2119 121),Z6232,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2951 121),Z7061,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4939 u96 96),Z7732,(R u76 Z590 76)⟩,⟨Z1388,(R Z5611 u96 96),Z1388,Z1388⟩,⟨(R u100 Z2282 100),Z6520,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7209,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z761,Z5231,Z761,Z761⟩,⟨(R u64 Z1616 64),Z5761,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2493,Z6816,Z2493,Z2493⟩,⟨Z3515,Z7316,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3776,Z7518,(R u1 Z40 1)⟩,⟨(R u87 Z1051 87),Z5409,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1902,Z5964,Z1902,Z1902⟩,⟨Z2748,Z6947,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z428 65),(R Z4431 u96 96),Z7633,(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R Z5515 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2180,Z6300,Z2180,Z2180⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7101,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z631,(R Z4980 u96 96),Z7768,Z631⟩,⟨(R u20 Z1412 20),(R Z5627 u96 96),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2330,Z6608,Z2330,Z2330⟩,⟨Z3351,Z7236,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z843 65),(R Z5276 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1706,(R Z5787 u127 127),Z1706,Z1706⟩,⟨(R u121 Z2551 121),Z6841,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3564,Z7360,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3824,Z7550,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5428,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u104 Z1954 104),Z6040,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 Z2816 126),Z6978,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z480 76),Z4575,Z7687,(R u76 Z480 76)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5559,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2226,Z6376,Z2226,Z2226⟩,⟨(R u121 Z3060 121),Z7149,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5020 u127 127),Z7793,(R (R Z677 u30 30) u46 46)⟩,⟨Z1481,(R Z5644 u96 96),Z1481,Z1481⟩,⟨(R u126 Z2391 126),Z6727,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3412,Z7258,Z3412,Z3412⟩⟩,⟨⟨Z897,Z5308,Z897,Z897⟩,⟨Z1755,(R Z5815 u127 127),Z1755,Z1755⟩,⟨Z2612,Z6870,Z2612,Z2612⟩,⟨Z3596,Z7405,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z270,(R Z4071 u96 96),Z7584,Z270⟩,⟨Z1119,(R Z5463 u127 127),Z1119,Z1119⟩,⟨(R u104 (R u100 Z2068 100) 104),Z6128,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨Z2885,Z7025,Z2885,Z2885⟩⟩,⟨⟨(R u76 Z573 76),(R Z4691 u127 127),Z7705,(R u76 Z573 76)⟩,⟨Z1347,Z5582,Z1347,Z1347⟩,⟨(R Z2265 u12 12),Z6448,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u126 Z3197 126),Z7186,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z700,Z5052,Z7832,Z700⟩,⟨Z1554,Z5739,Z1554,Z1554⟩,⟨Z2428,Z6795,Z2428,Z2428⟩,⟨Z3454,Z7279,Z3454,Z3454⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5342 u96 96),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u100 Z1799 100),Z5839,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2661,Z6893,Z2661,Z2661⟩,⟨Z3651,Z7447,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,Z7491,(R u65 Z21 65)⟩,⟨(R u20 Z990 20),(R Z5389 u127 127),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u100 Z1864 100),Z5863,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u100 Z2700 100),Z6921,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u7 Z340 7),Z4313,Z7614,(R u7 Z340 7)⟩,⟨(R u20 Z1193 20),(R Z5502 u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 Z2126 121),Z6248,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2956 121),Z7075,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4951 u127 127),Z7738,(R u76 Z594 76)⟩,⟨Z1392,(R Z5615 u96 96),Z1392,Z1392⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6536,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7218,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R Z780 u12 12),(R Z5238 u96 96),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1666 1),Z5772,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,Z6823,Z2507,Z2507⟩,⟨Z3522,Z7335,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3783,Z7522,(R u1 Z44 1)⟩,⟨Z1058,Z5415,Z1058,Z1058⟩,⟨(R (R Z1920 u69 69) u103 103),Z5984,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2767,Z6953,Z2767,Z2767⟩⟩,⟨⟨Z459,(R Z4453 u96 96),Z7646,Z459⟩,⟨(R u121 Z1265 121),(R Z5519 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2187,Z6316,Z2187,Z2187⟩,⟨(R u57 Z3021 57),Z7119,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z4984 u96 96),Z7775,(R (R Z646 u69 69) u79 79)⟩,⟨(R u76 Z1430 76),(R Z5632 u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2342,Z6648,Z2342,Z2342⟩,⟨Z3359,Z7240,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z853 65),(R Z5284 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1734 u36 36),(R Z5795 u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6846,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3570,Z7367,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z141,Z3835,Z7561,Z141⟩,⟨Z1104,(R Z5433 u96 96),Z1104,Z1104⟩,⟨(R u104 Z1965 104),Z6056,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2826,Z6988,Z2826,Z2826⟩⟩,⟨⟨Z491,Z4603,Z7691,Z491⟩,⟨Z1319,(R Z5565 u127 127),Z1319,Z1319⟩,⟨Z2237,Z6404,Z2237,Z2237⟩,⟨(R Z3095 u58 58),Z7161,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z683,Z5027,Z7802,Z683⟩,⟨Z1496,(R Z5648 u96 96),Z1496,Z1496⟩,⟨Z2401,Z6753,Z2401,Z2401⟩,⟨Z3422,Z7263,Z3422,Z3422⟩⟩,⟨⟨Z909,(R Z5312 u127 127),Z909,Z909⟩,⟨Z1763,Z5821,Z1763,Z1763⟩,⟨Z2623,Z6879,Z2623,Z2623⟩,⟨Z3611,Z7413,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z293,(R Z4119 u127 127),Z7589,Z293⟩,⟨Z1125,(R Z5472 u127 127),Z1125,Z1125⟩,⟨Z2083,Z6168,Z2083,Z2083⟩,⟨(R u104 Z2914 104),Z7033,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u76 Z577 76),Z4715,Z7712,(R u76 Z577 76)⟩,⟨Z1359,(R Z5598 u96 96),Z1359,Z1359⟩,⟨Z2269,Z6464,Z2269,Z2269⟩,⟨(R u126 Z3206 126),Z7192,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z704,(R Z5195 u96 96),Z7842,Z704⟩,⟨Z1569,Z5745,Z1569,Z1569⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6802,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3469,Z7289,Z3469,Z3469⟩⟩,⟨⟨(R u20 Z974 20),(R Z5346 u96 96),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u100 Z1846 100),Z5845,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2665,Z6898,Z2665,Z2665⟩,⟨Z3671,Z7455,Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3707,Z7467,(R u1 Z5 1)⟩,⟨(R u20 Z979 20),(R (R Z5351 u96 96) u127 127),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5852 u127 127),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u20 Z2673 20),Z6905,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R Z298 u69 69),Z4231,Z7595,(R Z298 u69 69)⟩,⟨(R u87 (R u71 Z1161 71) 87),Z5481,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u57 Z2095 57),Z6188,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2926 u128 128),Z7044,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u76 Z583 76),Z4921,Z7719,(R u76 Z583 76)⟩,⟨Z1373,(R Z5604 u96 96),Z1373,Z1373⟩,⟨(R u76 Z2275 76),Z6484,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u64 Z3219 64),Z7198,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u7 Z716 7),Z5208,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1579 u23 23),(R Z5752 u127 127),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u64 Z2464 64),Z6807,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3477,Z7298,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3752,Z7503,(R u65 Z33 65)⟩,⟨Z1023,Z5397,Z1023,Z1023⟩,⟨Z1879,(R Z5868 u127 127),Z1879,Z1879⟩,⟨(R Z2714 u84 84),Z6929,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4367 u127 127),Z7621,(R u1 Z398 1)⟩,⟨(R u20 Z1199 20),(R Z5507 u127 127),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2151,Z6268,Z2151,Z2151⟩,⟨(R u121 Z2961 121),Z7088,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z599,(R Z4965 u127 127),Z7747,Z599⟩,⟨Z1398,(R Z5620 u96 96),Z1398,Z1398⟩,⟨(R (R Z2316 u46 46) u61 61),Z6576,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3321,Z7224,Z3321,Z3321⟩⟩,⟨⟨Z811,(R Z5245 u96 96),Z811,Z811⟩,⟨(R u65 Z1694 65),Z5779,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2538 121),Z6831,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3531,Z7344,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3801,Z7530,(R u65 Z65 65)⟩,⟨Z1076,Z5421,Z1076,Z1076⟩,⟨Z1931,Z6006,Z1931,Z1931⟩,⟨(R u126 Z2803 126),Z6962,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u76 Z467 76),Z4519,Z7661,(R u76 Z467 76)⟩,⟨(R u121 Z1276 121),(R Z5541 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2194,Z6340,Z2194,Z2194⟩,⟨(R u57 Z3033 57),Z7131,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z652,(R (R Z4990 u96 96) u127 127),Z7781,Z652⟩,⟨Z1464,(R (R Z5637 u96 96) u127 127),Z1464,Z1464⟩,⟨(R u126 Z2377 126),Z6672,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3378,Z7246,Z3378,Z3378⟩⟩,⟨⟨(R u20 Z866 20),(R Z5297 u127 127),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1744,(R Z5801 u127 127),Z1744,Z1744⟩,⟨Z2599,Z6854,Z2599,Z2599⟩,⟨Z3579,Z7386,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3861,Z7568,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1110,(R Z5438 u96 96),Z1110,Z1110⟩,⟨(R u7 Z1990 7),Z6092,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2842,Z6999,Z2842,Z2842⟩⟩,⟨⟨(R Z518 u12 12),(R Z4647 u127 127),Z7697,(R Z518 u12 12)⟩,⟨Z1336,Z5573,Z1336,Z1336⟩,⟨Z2242,Z6416,Z2242,Z2242⟩,⟨(R Z3119 u128 128),Z7172,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z690,Z5037,Z7821,Z690⟩,⟨(R u126 Z1535 126),(R Z5716 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2412,Z6775,Z2412,Z2412⟩,⟨Z3430,Z7269,Z3430,Z3430⟩⟩,⟨⟨(R Z914 u84 84),Z5322,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1787 u36 36),Z5829,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2643,Z6886,Z2643,Z2643⟩,⟨Z3635,Z7430,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3715,Z7475,(R u1 Z12 1)⟩,⟨(R u20 Z983 20),Z5380,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5856 u127 127),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u20 Z2681 20),Z6910,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 Z308 7),Z4259,Z7599,(R u7 Z308 7)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5488,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u121 Z2112 121),Z6200,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7049,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z587 76),Z4932,Z7727,(R u76 Z587 76)⟩,⟨Z1384,(R Z5608 u96 96),Z1384,Z1384⟩,⟨(R u100 Z2279 100),Z6500,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7203,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z5221 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1612,Z5756,Z1612,Z1612⟩,⟨(R u104 Z2485 104),Z6812,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3505,Z7305,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3757,Z7513,(R u1 Z37 1)⟩,⟨(R Z1046 u23 23),(R Z5402 u127 127),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1894,(R Z5872 u127 127),Z1894,Z1894⟩,⟨(R (R Z2743 u54 54) u61 61),Z6940,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),Z4411,Z7630,(R u65 Z421 65)⟩,⟨(R u87 Z1212 87),(R Z5512 u96 96),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6284,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7093,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z621,Z4972,Z7757,Z621⟩,⟨(R u20 Z1405 20),(R (R Z5624 u96 96) u127 127),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2323,Z6592,Z2323,Z2323⟩,⟨Z3326,Z7232,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z830 1),(R Z5267 u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1701 65),Z5783,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),Z6838,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3546,Z7353,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3809,Z7539,(R u65 Z69 65)⟩,⟨Z1088,Z5425,Z1088,Z1088⟩,⟨(R u104 Z1951 104),Z6030,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 Z2812 126),Z6969,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u76 Z477 76),Z4547,Z7676,(R u76 Z477 76)⟩,⟨Z1282,Z5551,Z1282,Z1282⟩,⟨Z2207,Z6360,Z2207,Z2207⟩,⟨(R u121 Z3048 121),Z7143,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z663,Z5014,Z7786,Z663⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5641 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),Z6712,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3386,Z7253,Z3386,Z3386⟩⟩,⟨⟨(R u20 Z879 20),Z5304,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u100 Z1752 100),(R Z5810 u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2608,Z6865,Z2608,Z2608⟩,⟨Z3593,Z7394,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z267,Z3881,Z7579,Z267⟩,⟨Z1115,(R (R Z5442 u96 96) u127 127),Z1115,Z1115⟩,⟨(R u7 Z1996 7),Z6112,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u87 Z2855 87),Z7016,(R u87 Z2855 87),(R u87 Z2855 87)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4671 u127 127),Z7702,(R u76 Z529 76)⟩,⟨Z1340,Z5578,Z1340,Z1340⟩,⟨Z2254,Z6436,Z2254,Z2254⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7182,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z695,(R Z5046 u127 127),Z7829,Z695⟩,⟨(R u126 Z1546 126),Z5734,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2425,Z6789,Z2425,Z2425⟩,⟨Z3446,Z7275,Z3446,Z3446⟩⟩,⟨⟨(R u20 Z921 20),(R Z5327 u96 96),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1791,(R Z5836 u127 127),Z1791,Z1791⟩,⟨Z2648,Z6890,Z2648,Z2648⟩,⟨Z3645,Z7440,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3729,Z7485,(R u1 Z16 1)⟩,⟨(R u20 Z987 20),Z5384,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R u104 (R u100 Z1861 100) 104),Z5860,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u100 Z2695 100),Z6918,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u7 Z336 7),Z4299,Z7605,(R u7 Z336 7)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R Z5498 u127 127),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u121 Z2121 121),Z6236,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2952 121),Z7062,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z591 76),Z4945,Z7734,(R u76 Z591 76)⟩,⟨Z1389,(R Z5612 u96 96),Z1389,Z1389⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6524,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7211,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z772,(R Z5234 u127 127),Z772,Z772⟩,⟨Z1623,(R Z5767 u127 127),Z1623,Z1623⟩,⟨(R u104 Z2495 104),Z6817,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3517,Z7322,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3778,Z7519,(R u1 Z41 1)⟩,⟨(R u87 Z1053 87),(R Z5411 u127 127),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z1903,Z5968,Z1903,Z1903⟩,⟨Z2757,Z6948,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z431 65),(R Z4433 u96 96),Z7634,(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R Z5516 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2183,Z6304,Z2183,Z2183⟩,⟨Z3018,Z7105,Z3018,Z3018⟩⟩,⟨⟨Z632,(R Z4981 u96 96),Z7770,Z632⟩,⟨(R Z1417 u12 12),(R Z5629 u96 96),(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨Z2332,Z6628,Z2332,Z2332⟩,⟨Z3352,Z7237,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z845 65),Z5278,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,(R Z5788 u127 127),Z1712,Z1712⟩,⟨Z2556,Z6842,Z2556,Z2556⟩,⟨Z3566,Z7361,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3825,Z7553,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5429,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1955,Z6044,Z1955,Z1955⟩,⟨(R u126 Z2818 126),Z6980,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 Z481 76),Z4579,Z7688,(R u76 Z481 76)⟩,⟨(R Z1312 u58 58),Z5561,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2233,Z6378,Z2233,Z2233⟩,⟨Z3071,Z7156,Z3071,Z3071⟩⟩,⟨⟨Z679,Z5021,Z7794,Z679⟩,⟨Z1487,(R Z5645 u96 96),Z1487,Z1487⟩,⟨(R u126 Z2393 126),Z6742,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3413,Z7259,Z3413,Z3413⟩⟩,⟨⟨Z899,(R Z5309 u127 127),Z899,Z899⟩,⟨Z1756,(R Z5816 u127 127),Z1756,Z1756⟩,⟨Z2613,Z6871,Z2613,Z2613⟩,⟨Z3608,Z7407,Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z271,Z4099,Z7586,Z271⟩,⟨Z1121,Z5466,Z1121,Z1121⟩,⟨(R u104 Z2070 104),Z6136,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u64 Z2887 64),Z7026,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u76 Z574 76),Z4699,Z7706,(R u76 Z574 76)⟩,⟨Z1349,(R Z5583 u127 127),Z1349,Z1349⟩,⟨(R (R Z2266 u12 12) u36 36),Z6452,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u126 Z3198 126),Z7187,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z701,(R Z5053 u127 127),Z7837,Z701⟩,⟨Z1557,Z5741,Z1557,Z1557⟩,⟨(R (R Z2449 u79 79) u103 103),Z6796,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3455,Z7281,Z3455,Z3455⟩⟩,⟨⟨(R u20 Z971 20),(R Z5343 u96 96),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1805,Z5841,Z1805,Z1805⟩,⟨Z2662,Z6894,Z2662,Z2662⟩,⟨Z3661,Z7449,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,Z7495,(R u65 Z22 65)⟩,⟨(R u20 Z991 20),Z5390,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u100 Z1868 100),Z5864,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2703,Z6923,Z2703,Z2703⟩⟩,⟨⟨(R u7 Z342 7),(R Z4319 u96 96),Z7615,(R u7 Z342 7)⟩,⟨(R u20 Z1194 20),Z5503,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u121 Z2128 121),Z6252,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2957 121),Z7076,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z595 76),Z4952,Z7739,(R u76 Z595 76)⟩,⟨Z1393,(R (R Z5616 u96 96) u127 127),Z1393,Z1393⟩,⟨(R u76 Z2287 76),Z6548,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7219,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z782,(R Z5240 u96 96),Z782,Z782⟩,⟨(R u1 Z1669 1),(R Z5773 u127 127),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u57 Z2509 57),Z6825,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,Z7336,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3784,Z7524,(R u1 Z45 1)⟩,⟨(R u87 Z1060 87),(R Z5416 u127 127),(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨(R (R Z1921 u69 69) u103 103),Z5988,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z2769,Z6955,Z2769,Z2769⟩⟩,⟨⟨(R Z461 u12 12),(R Z4455 u96 96),Z7651,(R Z461 u12 12)⟩,⟨(R u121 Z1268 121),(R (R Z5520 u96 96) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2188,Z6320,Z2188,Z2188⟩,⟨(R u57 Z3029 57),Z7122,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z4985 u96 96),Z7776,(R (R Z647 u69 69) u79 79)⟩,⟨(R u76 Z1436 76),(R Z5633 u96 96),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2344,Z6652,Z2344,Z2344⟩,⟨Z3372,Z7241,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z854 65),Z5287,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1735 u36 36),Z5796,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6847,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3572,Z7368,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3837,Z7562,(R (R Z163 u12 12) u36 36)⟩,⟨Z1105,(R Z5434 u96 96),Z1105,Z1105⟩,⟨(R u104 Z1966 104),Z6060,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2827,Z6990,Z2827,Z2827⟩⟩,⟨⟨Z493,Z4607,Z7693,Z493⟩,⟨Z1322,Z5567,Z1322,Z1322⟩,⟨Z2238,Z6408,Z2238,Z2238⟩,⟨Z3105,Z7162,Z3105,Z3105⟩⟩,⟨⟨Z684,(R Z5028 u127 127),Z7806,Z684⟩,⟨Z1497,(R (R Z5649 u96 96) u127 127),Z1497,Z1497⟩,⟨Z2402,Z6754,Z2402,Z2402⟩,⟨Z3424,Z7264,Z3424,Z3424⟩⟩,⟨⟨Z910,(R Z5314 u96 96),Z910,Z910⟩,⟨Z1765,(R Z5822 u127 127),Z1765,Z1765⟩,⟨Z2632,Z6881,Z2632,Z2632⟩,⟨Z3613,Z7414,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4191,Z7590,(R (R Z294 u69 69) u72 72)⟩,⟨Z1126,Z5475,Z1126,Z1126⟩,⟨(R u57 Z2086 57),Z6172,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u104 Z2916 104),Z7036,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4719 u127 127),Z7714,(R u76 Z578 76)⟩,⟨Z1363,(R Z5599 u96 96),Z1363,Z1363⟩,⟨(R u100 Z2270 100),Z6468,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u126 Z3207 126),Z7193,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z707 7),Z5199,Z7849,(R u7 Z707 7)⟩,⟨Z1572,(R Z5746 u127 127),Z1572,Z1572⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z6803,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3470,Z7290,Z3470,Z3470⟩⟩,⟨⟨(R u20 Z975 20),(R Z5347 u96 96),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R u100 Z1847 100),(R Z5846 u127 127),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2666,Z6899,Z2666,Z2666⟩,⟨Z3674,Z7457,Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3710,Z7470,(R u1 Z6 1)⟩,⟨(R u20 Z980 20),(R Z5372 u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u100 Z1853 100),Z5853,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u20 Z2675 20),Z6906,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u7 Z302 7),Z4239,Z7596,(R u7 Z302 7)⟩,⟨(R u87 (R u71 Z1163 71) 87),Z5484,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u57 Z2097 57),Z6192,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2945 57),Z7045,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z584 76),Z4922,Z7720,(R u76 Z584 76)⟩,⟨Z1375,(R Z5605 u96 96),Z1375,Z1375⟩,⟨(R u100 Z2276 100),Z6488,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u64 Z3220 64),Z7199,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u7 Z719 7),(R Z5209 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u87 Z1590 87),Z5753,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u64 Z2473 64),Z6808,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3500,Z7300,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3753,Z7506,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1028,Z5399,Z1028,Z1028⟩,⟨Z1885,Z5869,Z1885,Z1885⟩,⟨Z2719,Z6930,Z2719,Z2719⟩⟩,⟨⟨(R u1 Z402 1),(R Z4369 u96 96),Z7622,(R u1 Z402 1)⟩,⟨(R u20 Z1200 20),(R Z5508 u127 127),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6270,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),Z7089,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z609,(R Z4966 u96 96),Z7752,Z609⟩,⟨(R u20 Z1399 20),(R Z5621 u96 96),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6578,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3322,Z7227,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5246 u96 96) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),Z5780,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),Z6833,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3533,Z7347,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3805,Z7533,(R u65 Z66 65)⟩,⟨Z1077,Z5422,Z1077,Z1077⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6008,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z2806 126),Z6965,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u76 Z469 76),Z4531,Z7667,(R u76 Z469 76)⟩,⟨(R u121 Z1277 121),Z5544,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2196,Z6348,Z2196,Z2196⟩,⟨(R u57 Z3034 57),Z7133,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z653,Z5003,Z7783,Z653⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5638 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),Z6700,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3382,Z7247,Z3382,Z3382⟩⟩,⟨⟨(R u20 Z875 20),Z5300,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1746,Z5805,Z1746,Z1746⟩,⟨Z2602,Z6857,Z2602,Z2602⟩,⟨Z3586,Z7387,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3866,Z7572,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1112,(R Z5439 u96 96),Z1112,Z1112⟩,⟨(R u7 Z1992 7),Z6100,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2848 u23 23),Z7000,(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨Z519,Z4651,Z7698,Z519⟩,⟨Z1337,Z5574,Z1337,Z1337⟩,⟨Z2243,Z6424,Z2243,Z2243⟩,⟨(R Z3120 u128 128),Z7173,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z691,Z5039,Z7822,Z691⟩,⟨(R u126 Z1536 126),Z5718,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2413,Z6779,Z2413,Z2413⟩,⟨Z3441,Z7270,Z3441,Z3441⟩⟩,⟨⟨Z915,Z5324,Z915,Z915⟩,⟨(R Z1788 u36 36),(R Z5831 u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2645,Z6887,Z2645,Z2645⟩,⟨Z3641,Z7434,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3725,Z7477,(R u1 Z13 1)⟩,⟨(R u20 Z984 20),(R Z5381 u127 127),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5857,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u20 Z2684 20),Z6911,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4263 u96 96),Z7601,(R u7 Z315 7)⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5492,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u121 Z2115 121),Z6212,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2949 121),Z7051,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z588 76),Z4934,Z7728,(R u76 Z588 76)⟩,⟨Z1386,(R Z5609 u96 96),Z1386,Z1386⟩,⟨Z2280,Z6508,Z2280,Z2280⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7204,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z5222 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1614,Z5758,Z1614,Z1614⟩,⟨Z2487,Z6814,Z2487,Z2487⟩,⟨Z3509,Z7311,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,Z7514,(R u1 Z38 1)⟩,⟨(R Z1047 u23 23),Z5405,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z1895,Z5956,Z1895,Z1895⟩,⟨(R (R Z2744 u54 54) u61 61),Z6942,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4419 u127 127),Z7631,(R u65 Z424 65)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),(R Z5513 u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨Z2164,Z6288,Z2164,Z2164⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7097,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z623,Z4975,Z7763,Z623⟩,⟨Z1407,(R Z5625 u96 96),Z1407,Z1407⟩,⟨Z2325,Z6596,Z2325,Z2325⟩,⟨Z3328,Z7234,Z3328,Z3328⟩⟩,⟨⟨Z833,Z5273,Z833,Z833⟩,⟨(R u65 Z1703 65),(R Z5785 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),Z6839,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3550,Z7356,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,Z7542,(R u65 Z70 65)⟩,⟨(R Z1097 u30 30),Z5426,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u104 Z1952 104),Z6032,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u126 Z2813 126),Z6970,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4551 u127 127),Z7682,(R u76 Z478 76)⟩,⟨Z1288,Z5553,Z1288,Z1288⟩,⟨Z2220,Z6364,Z2220,Z2220⟩,⟨(R u121 Z3058 121),Z7145,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5018,Z7791,(R (R Z675 u30 30) u46 46)⟩,⟨Z1475,(R (R Z5642 u96 96) u127 127),Z1475,Z1475⟩,⟨(R u126 Z2388 126),Z6713,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3388,Z7256,Z3388,Z3388⟩⟩,⟨⟨Z882,(R Z5306 u127 127),Z882,Z882⟩,⟨(R u100 Z1753 100),(R Z5813 u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2610,Z6867,Z2610,Z2610⟩,⟨Z3594,Z7397,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z268,Z4059,Z7580,Z268⟩,⟨Z1116,Z5457,Z1116,Z1116⟩,⟨(R u7 Z1997 7),Z6120,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2872 u103 103) u127 127),Z7020,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨Z535,Z4679,Z7703,Z535⟩,⟨Z1341,(R Z5580 u127 127),Z1341,Z1341⟩,⟨(R Z2263 u36 36),Z6440,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7184,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z696,Z5047,Z7830,Z696⟩,⟨(R Z1547 u96 96),Z5736,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2426,Z6791,Z2426,Z2426⟩,⟨Z3447,Z7276,Z3447,Z3447⟩⟩,⟨⟨(R u20 Z926 20),(R Z5339 u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u100 Z1793 100),(R Z5837 u127 127),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2649,Z6891,Z2649,Z2649⟩,⟨Z3647,Z7442,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3732,Z7488,(R u1 Z17 1)⟩,⟨(R u20 Z988 20),Z5386,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5861 u127 127),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2697,Z6919,Z2697,Z2697⟩⟩,⟨⟨(R u7 Z337 7),Z4303,Z7606,(R u7 Z337 7)⟩,⟨(R u87 Z1177 87),Z5499,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u121 Z2123 121),Z6240,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2954 121),Z7064,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z592 76),Z4946,Z7735,(R u76 Z592 76)⟩,⟨Z1390,(R Z5613 u96 96),Z1390,Z1390⟩,⟨(R u76 Z2284 76),Z6528,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7216,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z774,(R Z5236 u96 96),Z774,Z774⟩,⟨Z1659,Z5769,Z1659,Z1659⟩,⟨(R u104 Z2498 104),Z6818,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3519,Z7326,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3780,Z7520,(R u1 Z42 1)⟩,⟨Z1054,Z5413,Z1054,Z1054⟩,⟨Z1905,Z5972,Z1905,Z1905⟩,⟨Z2761,Z6950,Z2761,Z2761⟩⟩,⟨⟨Z436,(R Z4443 u96 96),Z7637,Z436⟩,⟨(R u57 Z1244 57),(R Z5517 u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2185,Z6308,Z2185,Z2185⟩,⟨(R u57 Z3019 57),Z7112,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z635,(R Z4982 u96 96),Z7773,Z635⟩,⟨(R u76 Z1423 76),(R Z5630 u96 96),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2334,Z6632,Z2334,Z2334⟩,⟨Z3353,Z7238,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z847 65),Z5279,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1729,Z5790,Z1729,Z1729⟩,⟨Z2560,Z6844,Z2560,Z2560⟩,⟨Z3568,Z7364,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3830,Z7554,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5430 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1957,Z6048,Z1957,Z1957⟩,⟨Z2821,Z6983,Z2821,Z2821⟩⟩,⟨⟨(R u76 Z482 76),(R Z4587 u127 127),Z7689,(R u76 Z482 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5562,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2234,Z6380,Z2234,Z2234⟩,⟨(R u64 Z3088 64),Z7157,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z680,Z5022,Z7796,Z680⟩,⟨Z1494,(R (R Z5646 u96 96) u127 127),Z1494,Z1494⟩,⟨(R u126 Z2394 126),Z6744,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3415,Z7261,Z3415,Z3415⟩⟩,⟨⟨Z907,Z5310,Z907,Z907⟩,⟨Z1757,Z5817,Z1757,Z1757⟩,⟨Z2619,Z6873,Z2619,Z2619⟩,⟨Z3609,Z7408,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z291,Z4107,Z7587,Z291⟩,⟨Z1123,Z5470,Z1123,Z1123⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6148,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u104 Z2907 104),Z7031,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4707 u127 127),Z7708,(R u76 Z575 76)⟩,⟨Z1352,(R Z5585 u127 127),Z1352,Z1352⟩,⟨(R (R Z2267 u12 12) u36 36),Z6456,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u126 Z3199 126),Z7190,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z702,(R Z5055 u127 127),Z7838,Z702⟩,⟨Z1560,(R Z5742 u127 127),Z1560,Z1560⟩,⟨(R (R Z2450 u79 79) u127 127),Z6797,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3456,Z7287,Z3456,Z3456⟩⟩,⟨⟨(R u20 Z972 20),(R Z5344 u96 96),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5842 u127 127),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2663,Z6895,Z2663,Z2663⟩,⟨Z3663,Z7451,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,Z7498,(R u65 Z23 65)⟩,⟨(R u20 Z992 20),Z5393,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1871,(R Z5865 u127 127),Z1871,Z1871⟩,⟨(R u100 Z2704 100),Z6925,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨Z387,Z4331,Z7617,Z387⟩,⟨(R u20 Z1195 20),Z5504,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2136,Z6256,Z2136,Z2136⟩,⟨(R u121 Z2958 121),Z7078,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4953 u96 96),Z7740,(R u76 Z596 76)⟩,⟨Z1394,(R Z5617 u96 96),Z1394,Z1394⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6560,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7220,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R Z783 u12 12),(R Z5241 u96 96),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1672 1),Z5774,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),Z6827,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3525,Z7337,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3786,Z7525,(R u65 Z62 65)⟩,⟨(R u87 Z1064 87),(R Z5417 u127 127),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R Z1922 u69 69),Z5992,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2770,Z6956,Z2770,Z2770⟩⟩,⟨⟨(R Z462 u12 12),(R Z4459 u96 96),Z7654,(R Z462 u12 12)⟩,⟨(R u121 Z1270 121),Z5537,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,Z6324,Z2189,Z2189⟩,⟨(R u57 Z3030 57),Z7124,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z4987 u96 96),Z7778,(R (R Z649 u69 69) u79 79)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5634 u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2345,Z6660,Z2345,Z2345⟩,⟨Z3373,Z7242,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z856 65),Z5290,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1736 u36 36),Z5798,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2584 u58 58),Z6850,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3574,Z7377,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3841,Z7564,(R u100 (R u76 Z182 76) 100)⟩,⟨Z1106,(R Z5435 u96 96),Z1106,Z1106⟩,⟨Z1968,Z6068,Z1968,Z1968⟩,⟨Z2830,Z6991,Z2830,Z2830⟩⟩,⟨⟨(R Z514 u12 12),(R Z4619 u127 127),Z7694,(R Z514 u12 12)⟩,⟨Z1325,Z5568,Z1325,Z1325⟩,⟨Z2239,Z6410,Z2239,Z2239⟩,⟨Z3106,Z7167,Z3106,Z3106⟩⟩,⟨⟨Z686,Z5029,Z7812,Z686⟩,⟨Z1498,(R Z5650 u96 96),Z1498,Z1498⟩,⟨Z2403,Z6758,Z2403,Z2403⟩,⟨Z3425,Z7265,Z3425,Z3425⟩⟩,⟨⟨(R Z911 u84 84),Z5317,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1777,Z5826,Z1777,Z1777⟩,⟨Z2635,Z6883,Z2635,Z2635⟩,⟨Z3620,Z7417,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z4197,Z7591,(R (R Z295 u69 69) u72 72)⟩,⟨Z1127,Z5476,Z1127,Z1127⟩,⟨(R u57 Z2089 57),Z6176,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2917,Z7038,Z2917,Z2917⟩⟩,⟨⟨(R u76 Z579 76),Z4723,Z7715,(R u76 Z579 76)⟩,⟨Z1365,(R Z5601 u96 96),Z1365,Z1365⟩,⟨Z2271,Z6470,Z2271,Z2271⟩,⟨(R u126 Z3208 126),Z7194,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z710 7),Z5201,Z7850,(R u7 Z710 7)⟩,⟨(R Z1574 u23 23),(R Z5749 u127 127),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2454,Z6804,Z2454,Z2454⟩,⟨Z3471,Z7291,Z3471,Z3471⟩⟩,⟨⟨(R u20 Z976 20),(R Z5348 u96 96),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u100 Z1848 100),(R Z5849 u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2667,Z6900,Z2667,Z2667⟩,⟨Z3675,Z7458,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3712,Z7472,(R u1 Z7 1)⟩,⟨(R u20 Z981 20),Z5373,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R u100 Z1854 100),Z5854,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2677,Z6908,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z304 7),Z4243,Z7597,(R u7 Z304 7)⟩,⟨(R u87 (R u71 Z1165 71) 87),Z5486,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u57 Z2100 57),Z6196,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2946 57),Z7046,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4924 u96 96),Z7721,(R u76 Z585 76)⟩,⟨Z1376,(R Z5606 u96 96),Z1376,Z1376⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6492,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u64 Z3221 64),Z7200,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u7 Z720 7),Z5215,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z5754,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R u104 Z2482 104),Z6809,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3501,Z7301,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3754,Z7510,Z35⟩,⟨Z1032,Z5400,Z1032,Z1032⟩,⟨Z1888,(R Z5870 u127 127),Z1888,Z1888⟩,⟨Z2735,Z6931,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z415 65),(R Z4371 u96 96),Z7627,(R u65 Z415 65)⟩,⟨(R u20 Z1201 20),(R Z5510 u96 96),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6272,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2963 121),Z7091,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z615,Z4968,Z7753,Z615⟩,⟨Z1401,(R Z5622 u96 96),Z1401,Z1401⟩,⟨(R (R Z2319 u46 46) u61 61),Z6580,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3323,Z7229,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z817 1),Z5261,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),Z5781,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),Z6835,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3534,Z7349,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3806,Z7535,(R u65 Z67 65)⟩,⟨Z1079,Z5423,Z1079,Z1079⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6020,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z2807 126),Z6967,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4539,Z7671,(R u76 Z470 76)⟩,⟨(R u121 Z1279 121),Z5548,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,Z6352,Z2198,Z2198⟩,⟨(R u121 Z3046 121),Z7137,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z654,(R Z5011 u127 127),Z7784,Z654⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5639 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),Z6704,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3384,Z7248,Z3384,Z3384⟩⟩,⟨⟨(R u20 Z877 20),(R Z5302 u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u100 Z1749 100),(R Z5806 u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2605,Z6859,Z2605,Z2605⟩,⟨Z3589,Z7392,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z247,Z3868,Z7576,Z247⟩,⟨Z1113,(R Z5440 u96 96),Z1113,Z1113⟩,⟨(R u7 Z1993 7),Z6104,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2850 u23 23),Z7003,(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨(R u76 Z522 76),Z4655,Z7699,(R u76 Z522 76)⟩,⟨Z1338,(R Z5576 u127 127),Z1338,Z1338⟩,⟨Z2245,Z6426,Z2245,Z2245⟩,⟨Z3121,Z7176,Z3121,Z3121⟩⟩,⟨⟨Z692,Z5040,Z7827,Z692⟩,⟨(R u126 Z1544 126),(R Z5724 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2415,Z6780,Z2415,Z2415⟩,⟨Z3443,Z7271,Z3443,Z3443⟩⟩,⟨⟨(R Z916 u84 84),Z5325,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R Z1789 u36 36),Z5833,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2646,Z6888,Z2646,Z2646⟩,⟨Z3642,Z7435,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3726,Z7483,(R u1 Z14 1)⟩,⟨(R u20 Z985 20),Z5382,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u100 Z1859 100),Z5858,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2693,Z6913,Z2693,Z2693⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4271,Z7603,(R (R u7 Z317 7) u23 23)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5493 u127 127),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u121 Z2117 121),Z6224,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2950 121),Z7052,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4936 u127 127),Z7729,(R u76 Z589 76)⟩,⟨Z1387,(R Z5610 u96 96),Z1387,Z1387⟩,⟨(R u76 Z2281 76),Z6512,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7205,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z758,Z5227,Z758,Z758⟩,⟨(R u64 Z1615 64),(R Z5760 u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u104 Z2489 104),Z6815,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3512,Z7314,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3775,Z7516,(R u1 Z39 1)⟩,⟨(R Z1049 u23 23),(R Z5407 u127 127),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z1897,Z5960,Z1897,Z1897⟩,⟨(R Z2745 u61 61),Z6944,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4429 u96 96),Z7632,(R u65 Z427 65)⟩,⟨Z1235,(R Z5514 u96 96),Z1235,Z1235⟩,⟨Z2177,Z6292,Z2177,Z2177⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7098,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z625,(R Z4978 u127 127),Z7765,Z625⟩,⟨(R u20 Z1409 20),(R Z5626 u96 96),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2326,Z6600,Z2326,Z2326⟩,⟨Z3339,Z7235,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z840 65),Z5274,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1704 65),Z5786,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2550 121),Z6840,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3563,Z7358,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,Z7543,(R u65 Z71 65)⟩,⟨(R Z1099 u54 54),Z5427,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u104 Z1953 104),Z6036,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 Z2815 126),Z6976,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u76 Z479 76),Z4567,Z7684,(R u76 Z479 76)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5558 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2222,Z6368,Z2222,Z2222⟩,⟨(R u121 Z3059 121),Z7148,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5019,Z7792,(R (R Z676 u30 30) u46 46)⟩,⟨Z1476,(R Z5643 u96 96),Z1476,Z1476⟩,⟨(R u126 Z2390 126),Z6725,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3390,Z7257,Z3390,Z3390⟩⟩,⟨⟨Z895,Z5307,Z895,Z895⟩,⟨(R u100 Z1754 100),Z5814,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2611,Z6868,Z2611,Z2611⟩,⟨Z3595,Z7398,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z269,Z4067,Z7582,Z269⟩,⟨Z1118,Z5462,Z1118,Z1118⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6124,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨Z2878,Z7024,Z2878,Z2878⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z4683,Z7704,(R (R Z545 u67 67) u79 79)⟩,⟨Z1346,Z5581,Z1346,Z1346⟩,⟨(R (R Z2264 u12 12) u36 36),Z6444,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7185,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z699,(R Z5050 u127 127),Z7831,Z699⟩,⟨Z1553,(R Z5737 u127 127),Z1553,Z1553⟩,⟨Z2427,Z6793,Z2427,Z2427⟩,⟨Z3451,Z7277,Z3451,Z3451⟩⟩,⟨⟨(R Z943 u23 23),(R Z5341 u96 96),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u100 Z1794 100),Z5838,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2660,Z6892,Z2660,Z2660⟩,⟨Z3649,Z7443,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,Z7490,(R u1 Z18 1)⟩,⟨(R u20 Z989 20),Z5388,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5862 u127 127),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u100 Z2698 100),Z6920,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4311 u127 127),Z7612,(R u7 Z339 7)⟩,⟨Z1182,Z5500,Z1182,Z1182⟩,⟨(R u121 Z2125 121),Z6244,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2955 121),Z7066,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z593 76),Z4948,Z7737,(R u76 Z593 76)⟩,⟨Z1391,(R Z5614 u96 96),Z1391,Z1391⟩,⟨(R u100 Z2285 100),Z6532,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7217,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R Z779 u12 12),(R Z5237 u96 96),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1663 1),Z5771,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2503 u128 128),Z6819,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3521,Z7328,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3782,Z7521,(R u1 Z43 1)⟩,⟨Z1056,(R Z5414 u127 127),Z1056,Z1056⟩,⟨(R (R Z1919 u69 69) u103 103),Z5980,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2766,Z6952,Z2766,Z2766⟩⟩,⟨⟨Z440,(R Z4447 u96 96),Z7641,Z440⟩,⟨(R u57 Z1248 57),(R Z5518 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2186,Z6312,Z2186,Z2186⟩,⟨(R u57 Z3020 57),Z7114,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z644,(R Z4983 u96 96),Z7774,Z644⟩,⟨Z1424,(R (R Z5631 u96 96) u127 127),Z1424,Z1424⟩,⟨Z2336,Z6644,Z2336,Z2336⟩,⟨Z3355,Z7239,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z851 65),Z5282,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1732,Z5794,Z1732,Z1732⟩,⟨Z2576,Z6845,Z2576,Z2576⟩,⟨Z3569,Z7366,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3833,Z7555,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R Z5432 u96 96),Z1103,Z1103⟩,⟨(R u104 Z1963 104),Z6052,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2825,Z6986,Z2825,Z2825⟩⟩,⟨⟨Z483,Z4599,Z7690,Z483⟩,⟨(R (R Z1314 u30 30) u58 58),Z5564,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2236,Z6400,Z2236,Z2236⟩,⟨Z3091,Z7159,Z3091,Z3091⟩⟩,⟨⟨Z681,Z5023,Z7801,Z681⟩,⟨Z1495,(R Z5647 u96 96),Z1495,Z1495⟩,⟨Z2396,Z6751,Z2396,Z2396⟩,⟨Z3417,Z7262,Z3417,Z3417⟩⟩,⟨⟨Z908,(R Z5311 u127 127),Z908,Z908⟩,⟨Z1758,Z5818,Z1758,Z1758⟩,⟨Z2620,Z6878,Z2620,Z2620⟩,⟨Z3610,Z7409,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z292,Z4111,Z7588,Z292⟩,⟨Z1124,Z5471,Z1124,Z1124⟩,⟨(R u104 (R (R Z2080 u72 72) u103 103) 104),Z6160,(R u104 (R (R Z2080 u72 72) u103 103) 104),(R u104 (R (R Z2080 u72 72) u103 103) 104)⟩,⟨(R u104 Z2910 104),Z7032,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R u76 Z576 76),Z4711,Z7711,(R u76 Z576 76)⟩,⟨Z1358,(R Z5586 u127 127),Z1358,Z1358⟩,⟨(R (R Z2268 u12 12) u36 36),Z6460,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u126 Z3204 126),Z7191,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z703,(R Z5056 u127 127),Z7839,Z703⟩,⟨Z1566,Z5744,Z1566,Z1566⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6800,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3458,Z7288,Z3458,Z3458⟩⟩,⟨⟨(R u20 Z973 20),(R Z5345 u96 96),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5844,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2664,Z6897,Z2664,Z2664⟩,⟨Z3670,Z7452,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3741,Z7499,(R u65 Z31 65)⟩,⟨(R u20 Z994 20),Z5395,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1873,Z5866,Z1873,Z1873⟩,⟨(R u100 Z2706 100),Z6926,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u1 Z389 1),Z4343,Z7619,(R u1 Z389 1)⟩,⟨Z1196,(R Z5505 u127 127),Z1196,Z1196⟩,⟨Z2138,Z6260,Z2138,Z2138⟩,⟨(R u121 Z2959 121),Z7080,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z597 76),Z4959,Z7744,(R u76 Z597 76)⟩,⟨Z1395,(R Z5618 u96 96),Z1395,Z1395⟩,⟨Z2295,Z6568,Z2295,Z2295⟩,⟨Z3318,Z7221,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z797 76),(R Z5243 u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1689 65),Z5776,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),Z6829,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3527,Z7339,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3789,Z7527,(R u65 Z63 65)⟩,⟨Z1067,(R Z5418 u96 96),Z1067,Z1067⟩,⟨(R (R Z1923 u69 69) u103 103),Z5996,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z2771,Z6957,Z2771,Z2771⟩⟩,⟨⟨(R Z464 u12 12),(R Z4463 u96 96),Z7656,(R Z464 u12 12)⟩,⟨(R u121 Z1271 121),Z5538,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2191,Z6328,Z2191,Z2191⟩,⟨(R u57 Z3031 57),Z7126,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z650 u69 69),(R Z4988 u96 96),Z7779,(R Z650 u69 69)⟩,⟨Z1447,(R Z5635 u96 96),Z1447,Z1447⟩,⟨Z2346,Z6664,Z2346,Z2346⟩,⟨Z3375,Z7244,Z3375,Z3375⟩⟩,⟨⟨Z859,(R Z5291 u127 127),Z859,Z859⟩,⟨(R u100 Z1740 100),Z5799,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6852,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3575,Z7381,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3854,Z7566,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R Z5436 u96 96),Z1108,Z1108⟩,⟨Z1969,Z6076,Z1969,Z1969⟩,⟨Z2836,Z6995,Z2836,Z2836⟩⟩,⟨⟨(R Z515 u12 12),Z4635,Z7695,(R Z515 u12 12)⟩,⟨Z1328,Z5570,Z1328,Z1328⟩,⟨Z2240,Z6412,Z2240,Z2240⟩,⟨Z3117,Z7168,Z3117,Z3117⟩⟩,⟨⟨Z687,(R Z5035 u127 127),Z7813,Z687⟩,⟨Z1499,(R (R Z5651 u96 96) u127 127),Z1499,Z1499⟩,⟨Z2404,Z6760,Z2404,Z2404⟩,⟨Z3427,Z7266,Z3427,Z3427⟩⟩,⟨⟨(R Z912 u84 84),Z5319,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1779,(R Z5827 u127 127),Z1779,Z1779⟩,⟨Z2637,Z6884,Z2637,Z2637⟩,⟨Z3632,Z7421,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z4203 u96 96),Z7593,(R (R Z296 u69 69) u72 72)⟩,⟨Z1128,Z5477,Z1128,Z1128⟩,⟨(R u57 Z2091 57),Z6182,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u104 Z2920 104),Z7040,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4727 u127 127),Z7716,(R u76 Z580 76)⟩,⟨Z1369,(R Z5602 u96 96),Z1369,Z1369⟩,⟨(R u76 Z2272 76),Z6472,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u126 Z3209 126),Z7195,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z713 7),Z5205,Z7851,(R u7 Z713 7)⟩,⟨(R Z1577 u23 23),Z5750,(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R u64 Z2460 64),Z6805,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3472,Z7292,Z3472,Z3472⟩⟩,⟨⟨(R u20 Z977 20),(R Z5349 u96 96),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5850,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2668,Z6902,Z2668,Z2668⟩,⟨Z3677,Z7459,Z3677,Z3677⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35470 ok35470)
