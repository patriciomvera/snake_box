import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
private def s17520 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117004865827602504) (lf 90117) (lf 90117)) (node (lf 135252212596902) (lf 76969035333644) (lf 135252212596902) (lf 135252212596902)) (lf 2040041) (lf 6442680331)) (node (node (lf 112159649513604) (lf 119855223930970) (lf 112159649513604) (lf 112159649513604)) (node (lf 98530627489893313900199942) (lf 3221405716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9224480056518695862450) (lf 117657073090646)) (node (node (lf 2080595991) (lf 138003608223766) (lf 2080595991) (lf 2080595991)) (node (lf 13893198023) (lf 107757508788272) (lf 13893198023) (lf 13893198023)) (lf 3195149) (lf 136347898544156)) (node (node (lf 1351104630041640972) (lf 134703328395332) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 69825498701915) (lf 3457357) (lf 9150548929844295155764))) (node (node (node (lf 1138823) (lf 1117018059967332424) (lf 1138823) (lf 1138823)) (node (lf 9224227824150620029098) (lf 891789696731103244) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 15906726117) (lf 918833285130780683)) (node (node (lf 1695879) (lf 1035953267077333092) (lf 1695879) (lf 1695879)) (node (lf 57729259970569) (lf 93461709930518) (lf 57729259970569) (lf 57729259970569)) (lf 16712130775) (lf 136348770959456)) (node (node (lf 12013887651) (lf 1130507971080994852) (lf 12013887651) (lf 12013887651)) (lf 5839167571) (lf 3195163) (lf 918828888426643500)) (node (node (lf 4228243499) (lf 134705744511056) (lf 4228243499) (lf 4228243499)) (lf 7181492323) (lf 3359067) (lf 1053941277307781172))) (node (node (node (lf 1409392645) (lf 9150611993433217990732) (lf 1409392645) (lf 1409392645)) (node (lf 12819325103) (lf 8191093036038052151308) (lf 12819325103) (lf 12819325103)) (lf 16040943791) (lf 918836587893719098)) (node (node (lf 14161240211) (lf 16844783624) (lf 14161240211) (lf 14161240211)) (node (lf 8634058124478226456714) (lf 7231871364596804927524) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 2056413) (lf 1026915279751708700)) (node (node (lf 12282290339) (lf 1130507971483648042) (lf 12282290339) (lf 12282290339)) (lf 1098999269653364932) (lf 3211569) (lf 8486529189186280128556)) (node (node (lf 167129056116752) (lf 93461307113480) (lf 167129056116752) (lf 167129056116752)) (lf 9003074085041039229124) (lf 3359083) (lf 1053942375477149750))) (node (node (node (lf 1188989885118226438) (lf 1053958869493825620) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 46734412161093) (lf 882782497342423052) (lf 46734412161093) (lf 46734412161093)) (lf 1666396739890462770) (lf 128649974579211)) (node (node (lf 50029859659795) (lf 134699570298892) (lf 50029859659795) (lf 50029859659795)) (node (lf 1062970472097464516) (lf 891803991053746214) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 3187075) (lf 112158642372636)) (node (node (lf 90067113590792198824411146) (lf 138004279394352) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1558295504352788506) (lf 3506491) (lf 1116991671688036404)) (node (node (lf 31339638464533) (lf 93463857414152) (lf 31339638464533) (lf 31339638464533)) (lf 131407143297191) (lf 3252619) (lf 963872581281824826)))) (node (node (node (node (lf 155659) (lf 116556688949320) (lf 155659) (lf 155659)) (node (lf 171527639580724) (lf 891789696731086860) (lf 171527639580724) (lf 171527639580724)) (lf 1630363545429098570) (lf 8455946251)) (node (node (lf 385041) (lf 9150639022727563657306) (lf 385041) (lf 385041)) (node (lf 963883583311200390) (lf 108856349229076) (lf 963883583311200390) (lf 963883583311200390)) (lf 2007221) (lf 119853210615819)) (node (node (lf 6375596055) (lf 1130494776270176282) (lf 6375596055) (lf 6375596055)) (node (lf 16040714439) (lf 891820483057057848) (lf 16040714439) (lf 16040714439)) (lf 3244303) (lf 810742497369554988)) (node (node (lf 130303739076749) (lf 1130514570432561222) (lf 130303739076749) (lf 130303739076749)) (lf 69825364451415) (lf 3244369) (lf 981883683269722164))) (node (node (node (lf 1204363) (lf 128651317035080) (lf 1204363) (lf 1204363)) (node (lf 1548475) (lf 6272586616372495335436) (lf 1548475) (lf 1548475)) (lf 1941677) (lf 1053941275965161483)) (node (node (lf 3288473613) (lf 1117019159881777254) (lf 3288473613) (lf 3288473613)) (node (lf 1663051) (lf 999903577189629974) (lf 1663051) (lf 1663051)) (lf 16577650871) (lf 1053967664244621323)) (node (node (lf 11611185315) (lf 1130496976098770982) (lf 11611185315) (lf 11611185315)) (lf 14295916739) (lf 3522845) (lf 918828890439909420)) (node (node (lf 7449600047) (lf 1103512766159634536) (lf 7449600047) (lf 7449600047)) (lf 15772475619) (lf 3490139) (lf 9150422830154240180278))) (node (node (node (lf 13221601413) (lf 1053954471447314508) (lf 13221601413) (lf 13221601413)) (node (lf 1597507) (lf 7453232280287582666764) (lf 1597507) (lf 1597507)) (lf 1076488969238724782) (lf 102263910301754)) (node (node (lf 46732801187861) (lf 134703730999304) (lf 46732801187861) (lf 46732801187861)) (node (lf 44535388921925) (lf 1044925280483147812) (lf 44535388921925) (lf 44535388921925)) (lf 2007229) (lf 918833285130780700)) (node (node (lf 15503646887) (lf 1130525563669954602) (lf 15503646887) (lf 15503646887)) (lf 12618104422856248672278) (lf 3391797) (lf 9150638997438796218412)) (node (node (lf 3959873587) (lf 111055640641544) (lf 3959873587) (lf 3959873587)) (lf 61029942616135) (lf 3506539) (lf 1035927978309894198))) (node (node (node (lf 352267) (lf 9150566962934502342742) (lf 352267) (lf 352267)) (node (lf 117111747289283) (lf 7453367388276404027404) (lf 117111747289283) (lf 117111747289283)) (lf 2007251) (lf 963882479772155980)) (node (node (lf 85232590831888008332066826) (lf 134703462531092) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1062970472097415308) (lf 1044928579018031146) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3293443) (lf 117656200593436)) (node (node (lf 102815948431523) (lf 138001997414456) (lf 102815948431523) (lf 102815948431523)) (lf 122610245001371) (lf 3547567) (lf 918833286473154612)) (node (node (lf 1387139475112755220) (lf 5369102344) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1908841) (lf 3473785) (lf 981886981804605498)))) (node (node (node (node (lf 548883) (lf 117656200593480) (lf 548883) (lf 548883)) (node (lf 34638576050203) (lf 1044912086343385100) (lf 34638576050203) (lf 34638576050203)) (lf 131407411962027) (lf 94562832187403)) (node (node (lf 647179) (lf 1117018059967332448) (lf 647179) (lf 647179)) (node (lf 8486466157489704943750) (lf 999906875724562452) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8121147447) (lf 119856096591962)) (node (node (lf 2617548835) (lf 1130511268944838682) (lf 2617548835) (lf 2617548835)) (node (lf 53331750395977) (lf 111056043720760) (lf 53331750395977) (lf 53331750395977)) (lf 3195157) (lf 810742499382820908)) (node (node (lf 1062952877763674252) (lf 1130534361642156102) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 14967062734) (lf 3424597) (lf 1116991671688233012))) (node (node (node (lf 1597587) (lf 954875279644983372) (lf 1597587) (lf 1597587)) (node (lf 1548461) (lf 7453178237092054122508) (lf 1548461) (lf 1548461)) (lf 1957999) (lf 98964502642699)) (node (node (lf 5436219409) (lf 16441851912) (lf 5436219409) (lf 5436219409)) (node (lf 99740291233317385788735498) (lf 108857020432406) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8121032761) (lf 125352782102539)) (node (node (lf 15369347237) (lf 1130512369261789222) (lf 15369347237) (lf 15369347237)) (lf 14430134419) (lf 3260711) (lf 9150548925446248644652)) (node (node (lf 12819226791) (lf 765688905285599240) (lf 12819226791) (lf 12819226791)) (lf 1876069) (lf 3375461) (lf 918834385984782390))) (node (node (node (lf 188423) (lf 981901275455766612) (lf 188423) (lf 188423)) (node (lf 15235326147) (lf 7453250294686092181516) (lf 15235326147) (lf 15235326147)) (lf 1949932) (lf 1116994971229945914)) (node (node (lf 47832447049751) (lf 138003608223752) (lf 47832447049751) (lf 47832447049751)) (node (lf 1495239061920104460) (lf 8191237164420267802660) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1126034063100707004) (lf 1026919677798285340)) (node (node (lf 15570616484) (lf 134703328297008) (lf 15570616484) (lf 15570616484)) (lf 1761493) (lf 3522869) (lf 9150404814656219037748)) (node (node (lf 12148170899) (lf 765696601867108360) (lf 12148170899) (lf 12148170899)) (lf 108203214782563847118798918) (lf 3309935) (lf 981886979388538938))) (node (node (node (lf 1400971) (lf 9150611998930776129622) (lf 1400971) (lf 1400971)) (node (lf 954875284410613892) (lf 7453376395475658784780) (lf 954875284410613892) (lf 954875284410613892)) (lf 2023635) (lf 1117004867103031372)) (node (node (lf 119857170497674) (lf 16844718102) (lf 119857170497674) (lf 119857170497674)) (node (lf 6376005711) (lf 8781532978078582079530) (lf 6376005711) (lf 6376005711)) (lf 3514795) (lf 126450683084828)) (node (node (lf 8633913990596238000266) (lf 1130512370872401982) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 9224371956933029609626) (lf 3260743) (lf 9150503893848021368884)) (node (node (lf 1499191) (lf 5369167880) (lf 1499191) (lf 1499191)) (lf 66527500738633) (lf 3383707) (lf 1116994970223116346)))) (node (node (node (node (lf 1138821) (lf 125351037239368) (lf 1138821) (lf 1138821)) (node (lf 105016045559963) (lf 765688905285681164) (lf 105016045559963) (lf 105016045559963)) (lf 9224444023324234498218) (lf 1116987274916986924)) (node (node (lf 81605370723245044590002182) (lf 126452293746784) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 44535120453641) (lf 765702099425329174) (lf 44535120453641) (lf 44535120453641)) (lf 7986798679) (lf 126450683084811)) (node (node (lf 11476967587) (lf 1130525562596212762) (lf 11476967587) (lf 11476967587)) (node (lf 12396576851988690042896) (lf 1071967769371213898) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3277079) (lf 9150422824656682041388)) (node (node (lf 3288719399) (lf 1130525565817438282) (lf 3288719399) (lf 3288719399)) (lf 1859683) (lf 3359063) (lf 9150611980239078457396))) (node (node (node (lf 872488965) (lf 1053954470105055308) (lf 872488965) (lf 872488965)) (node (lf 34638576148511) (lf 6272631652368769122316) (lf 34638576148511) (lf 34638576148511)) (lf 13503584176538449985582) (lf 100062001020939)) (node (node (lf 1812127763) (lf 134701314785288) (lf 1812127763) (lf 1812127763)) (node (lf 129207314784459) (lf 738675004505620506) (lf 129207314784459) (lf 129207314784459)) (lf 2056427) (lf 136347898544139)) (node (node (lf 10846928735012479320070) (lf 1130525563401519142) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 186922681647124) (lf 3440941) (lf 1026915279752134700)) (node (node (lf 167129056133164) (lf 1476558856) (lf 167129056133164) (lf 167129056133164)) (lf 1603336999258325028) (lf 3506533) (lf 963870384271835190))) (node (node (node (lf 1630343) (lf 116556689047636) (lf 1630343) (lf 1630343)) (node (lf 14161633475) (lf 891789696731316236) (lf 14161633475) (lf 14161633475)) (lf 974931) (lf 117657073008712)) (node (node (lf 1269787) (lf 137998104690700) (lf 1269787) (lf 1269787)) (node (lf 130305886871749) (lf 8191210143922015158310) (lf 130305886871749) (lf 130305886871749)) (lf 1040505) (lf 1116992771199516700)) (node (node (lf 1400875) (lf 16442327088) (lf 1400875) (lf 1400875)) (lf 1794139) (lf 3359035) (lf 918833285130944564)) (node (node (lf 12550824099) (lf 891803990382395400) (lf 12550824099) (lf 12550824099)) (lf 128108608413863) (lf 3424627) (lf 918836585008037946))) (node (node (node (lf 80999653353768227677749252) (lf 1026940568519573594) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1026937276964839556) (lf 8781559983183671934988) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 2056371) (lf 116556688949259)) (node (node (lf 156132597514260) (lf 138001997414422) (lf 156132597514260) (lf 156132597514260)) (node (lf 7449731147) (lf 107756703383600) (lf 7449731147) (lf 7449731147)) (lf 3260681) (lf 1117018059967332380)) (node (node (lf 26941055131661) (lf 1130525565012131902) (lf 26941055131661) (lf 26941055131661)) (lf 14832853197) (lf 3195211) (lf 8634031088580233429044)) (node (node (lf 135802505322663) (lf 693631310173995020) (lf 135802505322663) (lf 135802505322663)) (lf 1908967) (lf 117656804573195) (lf 9150639005135377612858))))) (node (node (node (node (node (lf 155653) (lf 112158642372680) (lf 155653) (lf 155653)) (node (lf 135252682399910) (lf 76969572204556) (lf 135252682399910) (lf 135252682399910)) (lf 1925227) (lf 136347495137287)) (node (node (lf 918828891447050372) (lf 9150612001129799385178) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 98531217785703672605851654) (lf 107756703105044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2040053) (lf 117656804900950)) (node (node (lf 4228112411) (lf 134706147213334) (lf 4228112411) (lf 4228112411)) (node (lf 14966972619) (lf 108857020432432) (lf 14966972619) (lf 14966972619)) (lf 3244301) (lf 810742495758942252)) (node (node (lf 1351106279510409228) (lf 138001863278660) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 69825498701911) (lf 3490125) (lf 963869284760207412))) (node (node (node (lf 1204359) (lf 125352782102600) (lf 1204359) (lf 1204359)) (node (lf 9224227824150620029082) (lf 909804095509020684) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15906726093) (lf 954862082686615563)) (node (node (lf 1695919) (lf 1053967665586847844) (lf 1695919) (lf 1695919)) (node (lf 57729796874249) (lf 107756703318038) (lf 57729796874249) (lf 57729796874249)) (lf 16712130743) (lf 9060728928)) (node (node (lf 15235113123) (lf 1130514568150859812) (lf 15235113123) (lf 15235113123)) (lf 6107603027) (lf 3440925) (lf 8412634126500250615852)) (node (node (lf 7449468971) (lf 134706147213392) (lf 7449468971) (lf 7449468971)) (lf 15504023779) (lf 3391835) (lf 1116991672091082804))) (node (node (node (lf 2483134469) (lf 1026932873683042380) (lf 2483134469) (lf 2483134469)) (node (lf 12819292335) (lf 8560027917512914272268) (lf 12819292335) (lf 12819292335)) (lf 16040911055) (lf 954865384912748602)) (node (node (lf 115460667555987) (lf 134702925594632) (lf 115460667555987) (lf 115460667555987)) (node (lf 8634058123378647646346) (lf 7305676355290286866468) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2056381) (lf 1035922479140667420)) (node (node (lf 15503515811) (lf 1130512369530224682) (lf 15503515811) (lf 15503515811)) (lf 1761367) (lf 3244337) (lf 9150611975841031946284)) (node (node (lf 1466419) (lf 3758276616) (lf 1466419) (lf 1466419)) (lf 9003074085041039229092) (lf 3391851) (lf 1116992771199860790))) (node (node (node (lf 1138699) (lf 1117009264277127252) (lf 1138699) (lf 1138699)) (node (lf 55530505183301) (lf 76971183112204) (lf 55530505183301) (lf 55530505183301)) (lf 2023669) (lf 9060728904)) (node (node (lf 50031738740763) (lf 1130525561656688652) (lf 50031738740763) (lf 50031738740763)) (node (lf 990904631520952460) (lf 8191246172719034187814) (lf 990904631520952460) (lf 990904631520952460)) (lf 3195139) (lf 116554675683356)) (node (node (lf 90068884478223274941366282) (lf 134706147213360) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 12765570287405265141786) (lf 3522875) (lf 98964502806580)) (node (node (lf 1387139475112869924) (lf 3758489608) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 135805189808295) (lf 3375481) (lf 981886979791339578)))) (node (node (node (node (lf 286731) (lf 981902372551442504) (lf 286731) (lf 286731)) (node (lf 171531867463734) (lf 909804095509004300) (lf 171531867463734) (lf 171531867463734)) (lf 1630363545429098538) (lf 9329164316)) (node (node (lf 647185) (lf 1117012562812010586) (lf 647185) (lf 647185)) (node (lf 1035941177349128326) (lf 5369167892) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8523817079) (lf 119856096346202)) (node (node (lf 6375858207) (lf 1130496975293464602) (lf 6375858207) (lf 6375858207)) (node (lf 16040845519) (lf 107757508788280) (lf 16040845519) (lf 16040845519)) (lf 3260687) (lf 8412526040109193527340)) (node (node (lf 846771849111306380) (lf 134703462613062) (lf 846771849111306380) (lf 846771849111306380)) (lf 122610245099727) (lf 3342673) (lf 1026919677798645812))) (node (node (node (lf 1335435) (lf 136347898544200) (lf 1335435) (lf 1335435)) (node (lf 12685107381) (lf 693631311650439180) (lf 12685107381) (lf 12685107381)) (lf 15906676941) (lf 1116991672695062580)) (node (node (lf 5435957261) (lf 1117021358905032810) (lf 5435957261) (lf 5435957261)) (node (lf 58829979623499) (lf 891820483057057814) (lf 58829979623499) (lf 58829979623499)) (lf 1117028512710705334) (lf 1117018059967332359)) (node (node (lf 12148056227) (lf 137999849750566) (lf 12148056227) (lf 12148056227)) (lf 14295916691) (lf 3522847) (lf 954857685445673004)) (node (node (lf 11745452199) (lf 76967156219912) (lf 11745452199) (lf 11745452199)) (lf 15504007363) (lf 3539291) (lf 837769594705231926))) (node (node (node (lf 13221798021) (lf 1117004866230616140) (lf 13221798021) (lf 13221798021)) (node (lf 5033746499) (lf 747674509326467084) (lf 5033746499) (lf 5033746499)) (lf 16040960233) (lf 1026922978682372154)) (node (node (lf 10182836931262867980292) (lf 16442327048) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 44535388921869) (lf 90165322645540) (lf 44535388921869) (lf 44535388921869)) (lf 1941725) (lf 954862082686615580)) (node (node (lf 8486322024707295297670) (lf 1103512761998884906) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14967038151) (lf 3424565) (lf 1053936879261270060)) (node (node (lf 12282405043) (lf 5368889352) (lf 12282405043) (lf 12282405043)) (lf 61029942616103) (lf 3539307) (lf 9150639002936354357302))) (node (node (node (lf 614411) (lf 981902374967394390) (lf 614411) (lf 614411)) (node (lf 125908377182403) (lf 882782498147827724) (lf 125908377182403) (lf 125908377182403)) (lf 2007219) (lf 112156629106699)) (node (node (lf 85232590957989897410068490) (lf 137999044263958) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1695823) (lf 93463857528874) (lf 1695823) (lf 1695823)) (lf 3318163) (lf 119853210615836)) (node (node (lf 6862972516324592599178) (lf 16442327096) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 120410684874907) (lf 3162439) (lf 8412634130898297126964)) (node (node (lf 1098981675319574692) (lf 107756703383560) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 66527500755045) (lf 3187075) (lf 1026922976333529146)))) (node (node (node (node (lf 548899) (lf 119853210615880) (lf 548899) (lf 548899)) (node (lf 1414164371814629418) (lf 1071933684510261260) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 131407411765419) (lf 918828887084204043)) (node (node (lf 385055) (lf 125352782102624) (lf 385055) (lf 385055)) (node (lf 44535120453701) (lf 1071964470836232212) (lf 44535120453701) (lf 44535120453701)) (lf 8523800679) (lf 125353386082400)) (node (node (lf 2885984291) (lf 1130512368456482842) (lf 2885984291) (lf 2885984291)) (node (lf 44535388905489) (lf 127550328799288) (lf 44535388905489) (lf 44535388905489)) (lf 3227925) (lf 819749696624312364)) (node (node (lf 1062952877763625100) (lf 134703731048522) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 14967029966) (lf 3473749) (lf 98964503003188))) (node (node (node (lf 1597603) (lf 9150548943038434689100) (lf 1597603) (lf 1597603)) (node (lf 12685058221) (lf 8191048000041778364428) (lf 12685058221) (lf 12685058221)) (lf 69826438324327) (lf 837769595577647158)) (node (node (lf 1204243) (lf 16844505096) (lf 1204243) (lf 1204243)) (node (lf 120410416455883) (lf 999907975236206614) (lf 120410416455883) (lf 120410416455883)) (lf 1693419988264484920) (lf 126452897923174)) (node (node (lf 12148056197) (lf 1130514568285077542) (lf 12148056197) (lf 12148056197)) (lf 14698569875) (lf 3309863) (lf 963864886713696300)) (node (node (lf 16040452263) (lf 76969572139016) (lf 16040452263) (lf 16040452263)) (lf 57731139018789) (lf 3391845) (lf 9150503894947532996662))) (node (node (node (lf 319495) (lf 1026937269984690260) (lf 319495) (lf 319495)) (node (lf 13624729795) (lf 765688907835981836) (lf 13624729795) (lf 13624729795)) (lf 1949928) (lf 1116994971498381370)) (node (node (lf 10256632915856606773254) (lf 134705744510984) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1495237412451287052) (lf 8781532974780047196196) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 8523735135) (lf 1035926877187244060)) (node (node (lf 15570616484) (lf 138001997414448) (lf 15570616484) (lf 15570616484)) (lf 2040023) (lf 3178809) (lf 819754096684089396)) (node (node (lf 12550856883) (lf 84666153648136) (lf 12550856883) (lf 12550856883)) (lf 108203214782563847118798886) (lf 3482023) (lf 102261024423994))) (node (node (node (lf 1663115) (lf 1026938371241181270) (lf 1663115) (lf 1663115)) (node (lf 1026932878448541828) (lf 909804095912099852) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2023603) (lf 963886874261880843)) (node (node (lf 119859250946186) (lf 138001460477974) (lf 119859250946186) (lf 119859250946186)) (node (lf 7449747535) (lf 891806190077001770) (lf 7449747535) (lf 7449747535)) (lf 3178761) (lf 128649974775836)) (node (node (lf 8633913991695749628042) (lf 1130514569895690302) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 9224362949183415074970) (lf 3293511) (lf 918833288486420532)) (node (node (lf 34638441930775) (lf 122052099375112) (lf 34638441930775) (lf 34638441930775)) (lf 15638257893) (lf 102263909990407) (lf 102263037886522)))) (node (node (node (node (lf 1204357) (lf 136347495694408) (lf 1204357) (lf 1204357)) (node (lf 105015911276715) (lf 76969035350028) (lf 105015911276715) (lf 105015911276715)) (lf 9224435015574619766954) (lf 94566456066059)) (node (node (lf 1433739) (lf 1117021358502264928) (lf 1433739) (lf 1433739)) (node (lf 57729259986953) (lf 90163174998038) (lf 57729259986953) (lf 57729259986953)) (lf 7986798647) (lf 128649974775819)) (node (node (lf 12013838499) (lf 1130534358689366042) (lf 12013838499) (lf 12013838499)) (node (lf 12396644407632502292496) (lf 8560289160376162697290) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3293463) (lf 918828887084433452)) (node (node (lf 4228259887) (lf 1130534361910591562) (lf 4228259887) (lf 4228259887)) (lf 6913040483) (lf 3408215) (lf 1026919679543509044))) (node (node (node (lf 1409359877) (lf 1117004865827766348) (lf 1409359877) (lf 1409359877)) (node (lf 69823216705591) (lf 7305649320498383061004) (lf 69823216705591) (lf 69823216705591)) (lf 13503584176538181550126) (lf 100064887046198)) (node (node (lf 3422773267) (lf 134701583253512) (lf 3422773267) (lf 3422773267)) (node (lf 129206509461699) (lf 8191102050933888303130) (lf 129206509461699) (lf 129206509461699)) (lf 2056411) (lf 136348771008632)) (node (node (lf 10847144907794593103878) (lf 1103512761730449446) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1531270608053633044) (lf 3506477) (lf 1053936877919010860)) (node (node (lf 1369121227842879504) (lf 91262015406088) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1603338648727093284) (lf 3539301) (lf 981884780768084022))) (node (node (node (lf 1188959098322862084) (lf 9150611997831264501844) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15235375299) (lf 909804095509233676) (lf 15235375299) (lf 15235375299)) (lf 974899) (lf 9060483144)) (node (node (lf 32437673631771) (lf 1130488178260787212) (lf 32437673631771) (lf 32437673631771)) (node (lf 112713566560397) (lf 7305793449980110340134) (lf 112713566560397) (lf 112713566560397)) (lf 1040481) (lf 1116994970222805020)) (node (node (lf 32438613270563) (lf 16844980272) (lf 32438613270563) (lf 32438613270563)) (lf 52232909840411) (lf 3391803) (lf 954862082686779444)) (node (node (lf 12550824083) (lf 909818389160312840) (lf 12550824083) (lf 12550824083)) (lf 131407143526567) (lf 3473779) (lf 9150503897146556252218))) (node (node (node (lf 81000833945388945089052676) (lf 1035947767908532314) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1630279) (lf 1044912086343876620) (lf 1630279) (lf 1630279)) (lf 1859795) (lf 981902375839809622)) (node (node (lf 156132597514252) (lf 138002265882646) (lf 156132597514252) (lf 156132597514252)) (node (lf 6375989319) (lf 108856349229104) (lf 6375989319) (lf 6375989319)) (lf 3293449) (lf 125352782102556)) (node (node (lf 24741897609229) (lf 1130534361105285182) (lf 24741897609229) (lf 24741897609229)) (lf 14832804045) (lf 3342667) (lf 9150539922645040398388)) (node (node (lf 104465887019174) (lf 738667307118788620) (lf 104465887019174) (lf 104465887019174)) (lf 16712016103) (lf 102263909990428) (lf 1116994970625966138))))) (node (node (node (node (node (lf 286725) (lf 116554675683400) (lf 286725) (lf 286725)) (node (lf 1107989974220161190) (lf 855760899175251980) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 61030076604459) (lf 136347495137291)) (node (node (lf 112161729912970) (lf 1026940570264436826) (lf 112161729912970) (lf 112161729912970)) (node (lf 98531217821735768226848774) (lf 90165322481684) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2007269) (lf 117656200593419)) (node (node (lf 6375596059) (lf 138004682096662) (lf 6375596059) (lf 6375596059)) (node (lf 16040714443) (lf 127550328799280) (lf 16040714443) (lf 16040714443)) (lf 3162383) (lf 7527082324569524437036)) (node (node (lf 95119232770189) (lf 1103503967650562116) (lf 95119232770189) (lf 95119232770189)) (lf 53332690001951) (lf 3539277) (lf 981883681256456244))) (node (node (node (lf 1335431) (lf 1053968763756265544) (lf 1335431) (lf 1335431)) (node (lf 9224227824150619963546) (lf 6051225687487578062860) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1941733) (lf 963869282075574283)) (node (node (lf 113261375733894) (lf 1117018060370149476) (lf 113261375733894) (lf 113261375733894)) (node (lf 12101532530700077023300) (lf 5369102358) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 16577781975) (lf 8456503307)) (node (node (lf 1351717) (lf 134701180911652) (lf 1351717) (lf 1351717)) (lf 6107619411) (lf 3473693) (lf 8486421102795223040044)) (node (node (lf 4228243495) (lf 138004682096720) (lf 4228243495) (lf 4228243495)) (lf 15772459235) (lf 3440987) (lf 8043618185729653817398))) (node (node (node (lf 4630683653) (lf 9150621000632472748108) (lf 4630683653) (lf 4630683653)) (node (lf 105015844192430) (lf 8781388846397831544844) (lf 105015844192430) (lf 105015844192430)) (lf 16040911023) (lf 963872584167505978)) (node (node (lf 46731190509587) (lf 134703328296968) (lf 46731190509587) (lf 46731190509587)) (node (lf 8634058124478159274122) (lf 8560054952304818077732) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2007277) (lf 1116987273641295900)) (node (node (lf 12282355879) (lf 1130514568553513002) (lf 12282355879) (lf 12282355879)) (lf 52232641372183) (lf 3309873) (lf 1026915281496997932)) (node (node (lf 3691421747) (lf 107756703105032) (lf 3691421747) (lf 3691421747)) (lf 9003074083391570215076) (lf 3441003) (lf 100064014630966))) (node (node (node (lf 106507) (lf 981902372954128470) (lf 106507) (lf 106507)) (node (lf 55531042054213) (lf 999876089398886412) (lf 55531042054213) (lf 55531042054213)) (lf 2056437) (lf 8456306699)) (node (node (lf 50031738707987) (lf 138000118136852) (lf 50031738707987) (lf 50031738707987)) (node (lf 1062970472097464460) (lf 999890383050244134) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 3227907) (lf 116556688949276)) (node (node (lf 90068884532267570048622602) (lf 134703328297016) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 122610379350171) (lf 3211583) (lf 7822338320538517733428)) (node (node (lf 1387139475112869908) (lf 107756703318024) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 9076870068535266394310) (lf 3408249) (lf 8486484160886587736122)))) (node (node (node (node (lf 548875) (lf 117654187327560) (lf 548875) (lf 548875)) (node (lf 171531867463732) (lf 76971182817292) (lf 171531867463732) (lf 171531867463732)) (lf 1630361895557480490) (lf 810742494416699403)) (node (node (lf 253963) (lf 1035953265466703968) (lf 253963) (lf 253963)) (node (lf 1035945575395639430) (lf 882809985133166612) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8121147495) (lf 1035947767908483083)) (node (node (lf 10551960982613777399830) (lf 137999044444186) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1071978770998051014) (lf 108857020432440) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3293455) (lf 8486313016404165951532)) (node (node (lf 1062952877763674276) (lf 138001997496390) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 122610177982670) (lf 3375445) (lf 1035926877187604532))) (node (node (node (lf 1597579) (lf 954875277631717452) (lf 1597579) (lf 1597579)) (node (lf 12685107373) (lf 693631312187310092) (lf 12685107373) (lf 12685107373)) (lf 15906676909) (lf 1116991672963498036)) (node (node (lf 3288473609) (lf 134699569741832) (lf 3288473609) (lf 3288473609)) (node (lf 99739700883462732043010058) (lf 909834881834975254) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2039929) (lf 1117018059967332363)) (node (node (lf 12148121765) (lf 1130507971215212582) (lf 12148121765) (lf 12148121765)) (lf 14698602707) (lf 3162407) (lf 954857687458938924)) (node (node (lf 12819226795) (lf 76967290437640) (lf 12819226795) (lf 12819226795)) (lf 15772442819) (lf 3318163) (lf 918834384642572342))) (node (node (node (lf 1105927) (lf 9150548947436481200212) (lf 1105927) (lf 1105927)) (node (lf 13356277955) (lf 7231889365801174908940) (lf 13356277955) (lf 13356277955)) (lf 15973843176) (lf 1035930178205564986)) (node (node (lf 10182981046450943836164) (lf 16844980232) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 44535388872717) (lf 7305793448880598712356) (lf 44535388872717) (lf 44535388872717)) (lf 1941693) (lf 963869282075574300)) (node (node (lf 15637733541) (lf 1130534359763107882) (lf 15637733541) (lf 15637733541)) (lf 1108007568553951430) (lf 3473717) (lf 1116987274044571692)) (node (node (lf 12550840499) (lf 122052099096584) (lf 12550840499) (lf 12550840499)) (lf 57731273252903) (lf 3162479) (lf 1053942376819408950))) (node (node (node (lf 1155211) (lf 1117010363385905238) (lf 1155211) (lf 1155211)) (node (lf 117111747289221) (lf 8191237151226128269324) (lf 117111747289221) (lf 117111747289221)) (lf 2056439) (lf 1026932871938015243)) (node (node (lf 120409073868947) (lf 137999715434518) (lf 120409073868947) (lf 120409073868947)) (node (lf 5436465227) (lf 7305793452179133595690) (lf 5436465227) (lf 5436465227)) (lf 3350935) (lf 119855223881756)) (node (node (lf 8633859947400709554314) (lf 138003608223800) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 9224371956933029675210) (lf 3211591) (lf 8486421107193269551156)) (node (node (lf 134153036538034) (lf 108856349229064) (lf 134153036538034) (lf 134153036538034)) (lf 57731273498697) (lf 3219847) (lf 1035930175722487866)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117012562409111624) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1414164371814629402) (lf 738667307118805004) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 129207851638955) (lf 963864887586111532)) (node (node (lf 647199) (lf 1053968763756265568) (lf 647199) (lf 647199)) (node (lf 40136939708425) (lf 747682203089190934) (lf 40136939708425) (lf 40136939708425)) (lf 8523800663) (lf 125351037239307)) (node (node (lf 2886000675) (lf 1130514567479771162) (lf 2886000675) (lf 2886000675)) (node (lf 53331750363153) (lf 1071978764487606328) (lf 53331750363153) (lf 53331750363153)) (lf 3162391) (lf 9150404810258172526636)) (node (node (lf 1433647) (lf 138002265931850) (lf 1433647) (lf 1433647)) (lf 122610177982670) (lf 3490133) (lf 8486529193584326639668))) (node (node (node (lf 7158066364012550996100) (lf 1026932871938179148) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1564735) (lf 8559982881516640485388) (lf 1564735) (lf 1564735)) (lf 69826438291535) (lf 981884783653765174)) (node (node (lf 1543675923) (lf 137999044263944) (lf 1543675923) (lf 1543675923)) (node (lf 129206509478091) (lf 111056043720726) (lf 129206509478091) (lf 129206509478091)) (lf 16712130793) (lf 126452293746699)) (node (node (lf 15369412773) (lf 134701315129382) (lf 15369412773) (lf 15369412773)) (lf 1744981) (lf 3195179) (lf 981879283209945132)) (node (node (lf 16040583343) (lf 909804095508938760) (lf 16040583343) (lf 16040583343)) (lf 1603338648727339076) (lf 3424613) (lf 918834387998048310))) (node (node (node (lf 581639) (lf 1053958868151566420) (lf 581639) (lf 581639)) (node (lf 14161600707) (lf 8191120057635816423436) (lf 14161600707) (lf 14161600707)) (lf 1933544) (lf 102263037575179)) (node (node (lf 10256777031044682629126) (lf 134706147213320) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1495239061920055308) (lf 891803990382542886) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 8523604031) (lf 1116991671687872540)) (node (node (lf 1900710) (lf 134703730999344) (lf 1900710) (lf 1900710)) (lf 2040021) (lf 3277113) (lf 837768493180338228)) (node (node (lf 12282388643) (lf 91263223513096) (lf 12282388643) (lf 12282388643)) (lf 131407277777095) (lf 3359091) (lf 1116994970222919738))) (node (node (node (lf 1155085) (lf 1035945570495938646) (lf 1155085) (lf 1155085)) (node (lf 1026937276495052932) (lf 8191264172823892541452) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2056419) (lf 963886877818667092)) (node (node (lf 981886983751221386) (lf 134703328296982) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5302214727) (lf 1044928579018293290) (lf 5302214727) (lf 5302214727)) (lf 3211529) (lf 136347495694364)) (node (node (lf 1417261) (lf 134702925742142) (lf 1417261) (lf 1417261)) (lf 9224371956382669815962) (lf 3342663) (lf 954862083492184116)) (node (node (lf 31339772698647) (lf 127550328602632) (lf 31339772698647) (lf 31339772698647)) (lf 136904835916005) (lf 9060286475) (lf 9150611983537613340730)))) (node (node (node (node (lf 1335429) (lf 8456503368) (lf 1335429) (lf 1335429)) (node (lf 105015911276699) (lf 76969572220940) (lf 105015911276699) (lf 105015911276699)) (lf 9224444022773874507946) (lf 837768496066019380)) (node (node (lf 1695883) (lf 128651317035104) (lf 1695883) (lf 1695883)) (node (lf 57729796874309) (lf 882796790993436694) (lf 57729796874309) (lf 57729796874309)) (lf 7986667575) (lf 136348502524000)) (node (node (lf 15235063971) (lf 1130494776941264932) (lf 15235063971) (lf 15235063971)) (lf 12396644407632502259728) (lf 3326231) (lf 1026915279751938092)) (node (node (lf 7449485359) (lf 134705073340496) (lf 7449485359) (lf 7449485359)) (lf 7181475939) (lf 3424599) (lf 8634112153373526245428))) (node (node (node (lf 2483101701) (lf 112158642536524) (lf 2483101701) (lf 2483101701)) (node (lf 11732696719070564040734) (lf 7453223273088327909388) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 16040943847) (lf 100064618856502)) (node (node (lf 5570256915) (lf 16442064904) (lf 5570256915) (lf 5570256915)) (node (lf 129207314768067) (lf 84667764506650) (lf 129207314768067) (lf 129207314768067)) (lf 2056379) (lf 94562832187420)) (node (node (lf 10847144912193109417990) (lf 1130534359494672422) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 186922681532436) (lf 3522861) (lf 1116987273641721900)) (node (node (lf 1369121227842879504) (lf 3758260232) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 130307766132933) (lf 3359079) (lf 981884782781349942))) (node (node (node (lf 9740205138888510980100) (lf 1026937271729553492) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8338874188302428700867) (lf 999876089398820876) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 811059) (lf 6443040779)) (node (node (lf 32437539397651) (lf 1130507969470382092) (lf 32437539397651) (lf 32437539397651)) (node (lf 121509793849485) (lf 882796791798988838) (lf 121509793849485) (lf 121509793849485)) (lf 991329) (lf 8456306716)) (node (node (lf 58827831877675) (lf 138003608223792) (lf 58827831877675) (lf 58827831877675)) (lf 1558297154224275530) (lf 3440955) (lf 1026919677798449204)) (node (node (lf 6863008549520194945170) (lf 91264834125832) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 127008828350631) (lf 3506547) (lf 918836587021303866))) (node (node (node (lf 81000834017446539126980612) (lf 1053962166686449754) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 47834058006599) (lf 91262015422484) (lf 47834058006599) (lf 47834058006599)) (lf 1859763) (lf 117656804655190)) (node (node (lf 1279038238836817932) (lf 16442327062) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7449731143) (lf 5369167920) (lf 7449731143) (lf 7449731143)) (lf 3326217) (lf 1117021358502264860)) (node (node (lf 26941055082509) (lf 1103490773510832196) (lf 26941055082509) (lf 26941055082509)) (lf 1826911) (lf 3375437) (lf 954862085505450036)) (node (node (lf 1107989974220161190) (lf 747674506507747340) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 16712016101) (lf 117653515763723) (lf 112156629106760))))) (node (node (node (node (node (lf 548869) (lf 1117009263874179144) (lf 548869) (lf 548869)) (node (lf 66524279136309) (lf 882782497342128140) (lf 66524279136309) (lf 66524279136309)) (lf 58830516477995) (lf 136348770959388)) (node (node (lf 139275) (lf 1035947769519194202) (lf 139275) (lf 139275)) (node (lf 98531217821735768159698950) (lf 999889283538255892) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2007253) (lf 117657073336406)) (node (node (lf 4228112407) (lf 1130493676758532122) (lf 4228112407) (lf 4228112407)) (node (lf 14966972615) (lf 999903577189630008) (lf 14966972615) (lf 14966972615)) (lf 3211535) (lf 7822230229749414133804)) (node (node (lf 103915460010125) (lf 1130525565414785092) (lf 103915460010125) (lf 103915460010125)) (lf 52232909938767) (lf 3178833) (lf 8486484157588052852788))) (node (node (node (lf 1597575) (lf 126452293746760) (lf 1597575) (lf 1597575)) (node (lf 9224218816401005428890) (lf 6125012663782550487052) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1941709) (lf 1026919677798285323)) (node (node (lf 1140957193) (lf 1053968765098475622) (lf 1140957193) (lf 1140957193)) (node (lf 12101532530700077006856) (lf 5369167894) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 16577781943) (lf 9329164384)) (node (node (lf 55528894341157) (lf 1130525563267301412) (lf 55528894341157) (lf 55528894341157)) (lf 14698586323) (lf 3490077) (lf 9150503889449974857772)) (node (node (lf 7449468967) (lf 1130534363252768862) (lf 7449468967) (lf 7449468967)) (lf 15369789635) (lf 3473755) (lf 837769592691966006))) (node (node (node (lf 11074117765) (lf 9150639015030982262860) (lf 11074117765) (lf 11074117765)) (node (lf 1556668) (lf 7231871351402665394188) (lf 1556668) (lf 1556668)) (lf 131407411994831) (lf 981886982677020730)) (node (node (lf 46731190509573) (lf 134703462531080) (lf 46731190509573) (lf 46731190509573)) (node (lf 1679437) (lf 891802890870849572) (lf 1679437) (lf 1679437)) (lf 2007261) (lf 94566456066076)) (node (node (lf 15503581351) (lf 138000118448170) (lf 15503581351) (lf 15503581351)) (lf 12618104422856248672326) (lf 3326257) (lf 1035922480751755308)) (node (node (lf 3959857203) (lf 108856348950536) (lf 3959857203) (lf 3959857203)) (lf 1892455) (lf 3457387) (lf 9150611981338590085174))) (node (node (node (lf 221195) (lf 8634058128869695373398) (lf 221195) (lf 221195)) (node (lf 55531042086981) (lf 7453340366678639755276) (lf 55531042086981) (lf 55531042086981)) (lf 2007267) (lf 963882476215304203)) (node (node (lf 85231410240267290920763402) (lf 134703328296980) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8707854107422429315212) (lf 891806189405732906) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3252619) (lf 1117010363385823260)) (node (node (lf 102816082665643) (lf 134703462531128) (lf 102816082665643) (lf 102816082665643)) (lf 121510733373595) (lf 3350935) (lf 7896125296833490157620)) (node (node (lf 1387137825643986964) (lf 108856349163528) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 9076870067985174806694) (lf 3449251) (lf 8634058113476532584506)))) (node (node (node (node (lf 286739) (lf 1117010363385823304) (lf 286739) (lf 286739)) (node (lf 1531963) (lf 999876089398591500) (lf 1531963) (lf 1531963)) (lf 13355938164155175485482) (lf 837764098019508268)) (node (node (lf 385035) (lf 1053967664244621408) (lf 385035) (lf 385035)) (node (lf 1035945575865442438) (lf 891820483057057812) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 8121147479) (lf 119855223881739)) (node (node (lf 1335331) (lf 1130507970409906202) (lf 1335331) (lf 1335331)) (node (lf 53331750412361) (lf 999907975236206648) (lf 53331750412361) (lf 53331750412361)) (lf 3326223) (lf 9150395803058917769260)) (node (node (lf 1062944631225090188) (lf 1130525565549002822) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 14967062742) (lf 3391829) (lf 1053941275965521972))) (node (node (node (lf 1335443) (lf 9150539935839179931724) (lf 1335443) (lf 1335443)) (node (lf 1548469) (lf 7305604284502109274124) (lf 1548469) (lf 1548469)) (lf 15906480301) (lf 98965107228724)) (node (node (lf 5435957257) (lf 16441835528) (lf 5435957257) (lf 5435957257)) (node (lf 99740291179273090748661770) (lf 107757508788246) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8121147449) (lf 1117018061242564708)) (node (node (lf 11611185285) (lf 1103489671985922086) (lf 11611185285) (lf 11611185285)) (lf 14430134467) (lf 3227943) (lf 963864884700430380)) (node (node (lf 16040452267) (lf 747674506507681800) (lf 16040452267) (lf 16040452267)) (lf 15772442787) (lf 3514795) (lf 1116992771199664182))) (node (node (node (lf 73735) (lf 963886876946251860) (lf 73735) (lf 73735)) (node (lf 13624713411) (lf 7305676342096147333132) (lf 13624713411) (lf 13624713411)) (lf 15973843176) (lf 1053944576715079738)) (node (node (lf 10182981059645083369476) (lf 134705073340424) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1495239061920104516) (lf 882795692287361060) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1810621) (lf 98962489376796)) (node (node (lf 1360036) (lf 138001460478000) (lf 1360036) (lf 1360036)) (lf 16711868629) (lf 3506485) (lf 819754094670823476)) (node (node (lf 12148170915) (lf 747682203089190920) (lf 12148170915) (lf 12148170915)) (lf 61029808136231) (lf 3285391) (lf 1116992771602710582))) (node (node (node (lf 1269899) (lf 117656200675414) (lf 1269899) (lf 1269899)) (node (lf 1026937276964839618) (lf 8781532961585907662860) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 2023651) (lf 1053954470104891403)) (node (node (lf 102264984453258) (lf 138000118136854) (lf 102264984453258) (lf 102264984453258)) (node (lf 5436465223) (lf 882798990822244394) (lf 5436465223) (lf 5436465223)) (lf 3416479) (lf 125351037239324)) (node (node (lf 8633913991695816810634) (lf 1130511271360757822) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 9224371956933029675162) (lf 3227975) (lf 8633995059783214399540)) (node (node (lf 134153036538020) (lf 111055640920072) (lf 134153036538020) (lf 134153036538020)) (lf 66527500755017) (lf 3416479) (lf 1053944574500405306)))) (node (node (node (node (lf 1106053) (lf 119855223881800) (lf 1106053) (lf 1106053)) (node (lf 1414162721943142426) (lf 747674506507763724) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 9224444023324234498250) (lf 1053936877918584843)) (node (node (lf 647215) (lf 1117019159478976608) (lf 647215) (lf 647215)) (node (lf 57729796874311) (lf 999883785980035094) (lf 57729796874311) (lf 57729796874311)) (lf 8523800631) (lf 126452897726560)) (node (node (lf 11208532131) (lf 137999044706330) (lf 11208532131) (lf 11208532131)) (node (lf 101553310987325458780586000) (lf 8560289157077627813956) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3227927) (lf 819749698637578284)) (node (node (lf 3288719403) (lf 1103503968053215306) (lf 3288719403) (lf 3288719403)) (lf 6510338129) (lf 3539285) (lf 8634103146174271488052))) (node (node (node (lf 1089541) (lf 1035940071327137868) (lf 1089541) (lf 1089541)) (node (lf 34638576148527) (lf 8781343810401557757964) (lf 34638576148527) (lf 34638576148527)) (lf 13503516619794991923246) (lf 100064618610742)) (node (node (lf 1812111379) (lf 134701180551176) (lf 1812111379) (lf 1812111379)) (node (lf 129206375243971) (lf 6272631660065350516762) (lf 129206375243971) (lf 129206375243971)) (lf 136905708437736) (lf 136348502573176)) (node (node (lf 8412526040113556504708) (lf 137999850012710) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 186922681647172) (lf 3375405) (lf 981879285223211052)) (node (node (lf 1369121227842879504) (lf 999876089398525960) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1603338648727339044) (lf 3457381) (lf 963870382258569270))) (node (node (node (lf 1368199) (lf 1117009263874277460) (lf 1368199) (lf 1368199)) (node (lf 15235342531) (lf 8560054939110678544396) (lf 15235342531) (lf 15235342531)) (lf 974947) (lf 102263910547514)) (node (node (lf 84023517546408279781031942) (lf 134699569807372) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 121509793849541) (lf 91264834273318) (lf 121509793849541) (lf 121509793849541)) (lf 69826438225983) (lf 98964502642716)) (node (node (lf 1900708) (lf 138002265882672) (lf 1900708) (lf 1900708)) (lf 16644751572) (lf 3309881) (lf 9150422829054728552500)) (node (node (lf 12282388627) (lf 882796790993436680) (lf 12282388627) (lf 12282388627)) (lf 131407277777063) (lf 3391859) (lf 7822338323837052616762))) (node (node (node (lf 42334217805837) (lf 1117010363788755030) (lf 42334217805837) (lf 42334217805837)) (node (lf 8412670172895966150788) (lf 8560199054298754662412) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2056403) (lf 1117009265149542484)) (node (node (lf 15944730714125) (lf 134703462531094) (lf 15944730714125) (lf 15944730714125)) (node (lf 6375989323) (lf 8560289142783976652842) (lf 6375989323) (lf 6375989323)) (lf 3227913) (lf 8456503324)) (node (node (lf 26941055131685) (lf 138001460625470) (lf 26941055131685) (lf 26941055131685)) (lf 14832853205) (lf 3424585) (lf 8412670159695316156468)) (node (node (lf 34638307581975) (lf 76967290503180) (lf 34638307581975) (lf 34638307581975)) (lf 16712016103) (lf 112159246352395) (lf 9150620990736868098106)))) (node (node (node (node (lf 1597573) (lf 1053967664244621384) (lf 1597573) (lf 1597573)) (node (lf 105015911211163) (lf 882782497342144524) (lf 105015911211163) (lf 105015911211163)) (lf 1941739) (lf 98960878764043)) (node (node (lf 1433735) (lf 136347898544224) (lf 1433735) (lf 1433735)) (node (lf 44535120437257) (lf 91264834125846) (lf 44535120437257) (lf 44535120437257)) (lf 16712130791) (lf 136347495694347)) (node (node (lf 11476983971) (lf 137999715532836) (lf 11476983971) (lf 11476983971)) (lf 1728595) (lf 3162395) (lf 94566456295468)) (node (node (lf 3154468903) (lf 138003608223824) (lf 3154468903) (lf 3154468903)) (lf 6778806339) (lf 3490135) (lf 1035926878798266420))) (node (node (node (lf 4630585349) (lf 8634103159368411021388) (lf 4630585349) (lf 4630585349)) (node (lf 12819325111) (lf 738667310071709708) (lf 12819325111) (lf 12819325111)) (lf 16040943823) (lf 100064887291958)) (node (node (lf 12013756563) (lf 16442130440) (lf 12013756563) (lf 12013756563)) (node (lf 8634004080183119200394) (lf 999883785980280858) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2056429) (lf 94564442800156)) (node (node (lf 88859811120685952352403462) (lf 138000118186026) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14832804037) (lf 3178801) (lf 94566456492076)) (node (node (lf 167129056133136) (lf 84664140349448) (lf 167129056133136) (lf 167129056133136)) (lf 128108474179749) (lf 3408231) (lf 1026920777310273590))) (node (node (node (lf 9740205138888510980100) (lf 9150639019429028773972) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1613893) (lf 1044912086343614476) (lf 1613893) (lf 1613893)) (lf 679987) (lf 125351037042699)) (node (node (lf 50031738724379) (lf 1130514566540247052) (lf 50031738724379) (lf 50031738724379)) (node (lf 121509793800333) (lf 8191237165519779430438) (lf 121509793800333) (lf 121509793800333)) (lf 3162371) (lf 112156629106716)) (node (node (lf 58827831894059) (lf 134705744511024) (lf 58827831894059) (lf 58827831894059)) (lf 1558297154224275482) (lf 3473723) (lf 1053941275965325364)) (node (node (lf 1482805) (lf 999890383049900040) (lf 1482805) (lf 1482805)) (lf 135805726941351) (lf 3539315) (lf 8043744288718243676218))) (node (node (node (lf 94567463469188) (lf 1117012562409160794) (lf 94567463469188) (lf 94567463469188)) (node (lf 56630687899719) (lf 93461307113492) (lf 56630687899719) (lf 56630687899719)) (lf 1728691) (lf 117654187327499)) (node (node (lf 156132597465100) (lf 16844980246) (lf 156132597465100) (lf 156132597465100)) (node (lf 7449862223) (lf 891820483057057840) (lf 7449862223) (lf 7449862223)) (lf 3178765) (lf 128651317035036)) (node (node (lf 1351106279510458404) (lf 1130512371275055172) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 53332690034775) (lf 3440973) (lf 963869282746941492)) (node (node (lf 135252682399922) (lf 765688905285664780) (lf 135252682399922) (lf 135252682399922)) (lf 1908965) (lf 117657073008668) (lf 1035940071326974024))))))
set_option maxRecDepth 524288 in
private def p17520 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6bc4a34923809e12e425e8945132a01c45c681af015e248a60ec06716fb02bc14c8b7c977b12e425e819503362ef2491c173053224cc08c81a512462d7e04c803d16bd306e23b846d04f60d3425d894111de25244a6834509ae21aa287c50f01313066480835b11f5264625d84b91321305e25d84b912e225e459b835b12e530565f1835b1291304e16383169823013c01b805e981f0d1447d4b5982262d6448d4533834214ca606c0990a0a17ac279804f007e0a5402f4c0b858a25125bac4b916e906de0bb81b698130d145d54c078a0a0262602c4f70bc2150c0df4c03800a017a600cbd1175e066c4a04bb5972e242c08a84e0976312ec25c82f705f62ec24b0c96107aa254a4bdc97b034e06a4496497b927a06944bd4b69976a2662270cb69027504f6270813c8baf175c2304bff97aa25e25fecbdb0a852fee027806097f30f1c2244bf7833624fa5d7c1a1032e253a5bac3e1089114ce0d4894c8273013c5c085ad0a6604e4007800516e92e0602784fb0a362eba5bdc01501322dec271491f897212f448f893f00e22e022bac5670ae92f2e5e5809897eb24fc108894e97e701c45c64bf197b6140a5f7c4dd10392fae0348160971b12e425e8b8c8ab717bc2ad4be989b21e825c6c11f035605ca5c1cbeb11552d8604c8b5f96c20172487c4db0f1d168e2f785a28a1b143404c458f8bde163a483c1c70429233625f84b9098711240b1c3f908a9044e261890716ee243408989090332014c4668b8300da2de45c884b9097a2d7c12280a503e20c1448a891700d602c40b181b71216150c0b985e1021e14bc09c4113919a2e0c0368b91171a044a483cb7702ea243c5b6890712152f960e381e2921f2fa4487817517de2f944a04bef80de12e425e8171005e2d725f6c1af08a114b65b284e189c214b25f5c4dd11392fa611a84c38986091a5f3cb77121d2f965bb890782ea24340bc817711b6241c5d9c047174301b403f4b91836a2de25acc90b080a2452466c4bd16f206d41228b6d022611e423682009167065c0cc892889cb0c2c1c8411396f206d425c84bd048a07c40a4844916b20c24185814d119a22cc0e085430bc2139428b88d1032e044a468c0511292250c5d981091721044e02881b5097211241858309060a01a42858b9d02122d744c788d1124e26640598113007a23b61258014916723344778197037223fc47c854311da22cc14c80550bc200f427b805e8a1712e422482eb16c510d65d080530a1614c404c8435027d2f8e25d84b9128a2cdc4a14be180e206b425e84b902de05d45c54bdf81322e965d28b6497bb17842974bdb8bc213da5ebc05317ad2f6620289329757014404c8ba701ad15662f8855882c704540b141bb833a2f420b1c1630a6a2eac0dd4bd78076016a5eac4bd08f211b410082448a0317b42804bd3897612e44848915079e2cdc4894b6f88c22dbc2d84bd181321414270c4e1179f14fc0df4bcd8bda14d25d2cba50a5d2f2e28285eb09fd2f260248082973302a40be81ba89db15d404c84ed0a1d13ae296853309c213ac279857317312f1e284809897332e6402f4bc58bc215ba5e1c13b021e05ca5e0c0af12b52efe1258345050d2ef60b9893e977700bc0b94bb980a612f425c813916ca043c49f81ad02e52ede4ab8b3712a52ed659b898e976702cc05c8b5d12152ec64898b371229139e02880ad0132141428484e109ce13cc28b8baf80b6000c0694bad8a022eae2f6854097472e8c04c4ba98bc2145a5d3c517174b17842844ba38a162e8659680d2837b06f45cfc4eb0a892e765cd8919021223aa5cdc101020a24025ccc00705052e5e03380691215233605880ad11992e56219870c8a2b17ac28a4b9380b602645b0cb6109e52e461a280d6971f06740df4b8d897a12e408f8172971706640298b6296e32dc42964b898202034a599c1b7166604e25c3c5eb0a592e162f685209707130c25f84bd097206440c98071035a2e0608c817296ff17ac2b54b7d85de015408280990a0a142427084e70b0e15bc18b837f05012dee2f6850696f312fc2284b77897a12ec079c06f01e52d7e23c846d00ae08045af45198a32173c2984b7581a6016c5b9c51516e317ac27945118bda14425b7c5f10ba92db625e84b916cf01c45b34b6b89d614ca2e1c5ef0b852da6299809909d614325b3c1ad02dd2d9608a813896c706dc04c853f16c317ac282499193222cdc4cd4b5f897a027c1224b5d897a12ec5adc06f01e92d6625f84548a9317bc2a441cb8912072a5abc49904fe0d1a0e5c1cb03d92d5624381cd03d9176619183388b37176423045918a4613be2f3859086930d7c2d184ef0b360d225a9c483080212da5a8c3f708a52d3e2138b4d880211525a5c35f042a2d262d485af0ac12d1e200844c968b16342d0c5f10b4116662f88598968707945a0c54f09e313c42ca83388a97179c2a54b3f864a0d7a59ec1ad02d52cee0d5816c96730c8419b4b3780e60c0412982c483d7122411781ea966b06ec599c52d0bd614fa113c4bd045a089a598c4bd044d2cbe11884d08ae315c4596c5cf0a31047604e80a10069046e08d811d09012cae02c830105112ca6250838e964f0c2c0524b258ad617ac2c34b2380b209341454b21835e05ba2d9c5ef0b650cae194832b00692c7e08f81ab02952c761bf832506b9) (q (ReplayFast.packedGroup 6 0x66448e803d00be13dc2f08543038115ae051804f12ae247c125803d00be13cc2f5856b050223c61a288f092f312e4051809d097a0bec0b78175009e026428485e10a5e2d8c472c0a3097a09140f8809d177224aa17dc04f127e24a40cc8bd081cf0c2c051809d0532008403384bb097a0bec4bc80e7129208443e842fb8146027414c8067009e12e425e82fb11ca05cc08c896f125a253c490819916bd25be14c8067009e249c04c85050bd6161c1cb831c85f70c1404e829900ce013c5d780990a0a17ac2c3831d0632300c1638973129e0b2c1648b6311ba0bec4b748e580ce013c49f89410336026428285eb09e6017c01d88e4982b0c244c64c138616267a008c2810022092c06b88fa981b12ec25e87e90fc60e0c3ef4bf992e2250c5fc898e9817040c08289789807008425d84bd124608441c187e897ff067c5b24bf9842213543f44bc98bda15e2160c07305812da625d84b905e20bb45b44ba7809e026428285eb09e6017c00284e09247013c28385090bda1784290856f0502040c01080670022092c07582111245258604c8ba701a904f602784bf097212f40da8245089207c422a83c707d20f544b0813d12612ef625f84b91779008625d802117920e425fbc4bb09722f7e03982c4979300841858b78978712fc25c82f3177a26425bac1b316e92f060278c22800f013c003805e977b06cc22483d708a92e2e18589a497030aa45f18b7d85de251a476c34b0729237e0818067009e0c2c46f8bf303662dd44a1898711da15bc2f0850917ee026246fc4bb06160e5449388df0696261a592c1f70271261e4c3898905da26324c3c2f505de2652493c19b034a24aa46fc30b0206019c02784b9013214242f0856f0a5e23b446f8943124e06bc5fc48df89760c2c1ca83430206019c4c1892911be23ba4c1c4bf097206bc22483d508a9249e02784b9097a24c44a18071035e2f0a476c4bb06160e541a1804f0972248c125828705020f1c14c8c1f0891237e05c81f7175514d614c8073009e12ec25c8534919b026428285eb0b0e14242f0856f00e612ec25c8299063a0c641bf82c705020924161453582ca0a14124837f18260b0a260c0ad17810c5e01c807c804300845bc40e5809e2d92010c4bb097203940108073166e0c1416082c5131e0b1c124824f130e00fc14a899f00ce013c05782ef062e06540da897902062d8218bc2ef015e12e422483c706322c940b2402181ca2664033804f133e02bc1768021032a06d44ae897902062f42010c0211199058e176804f0496058a0b2c04f02c70a6414140e1889212fc0b1402181ca26644cf809d0612263c1258299062e25e4070894917360a640728999015e0084033804f09820bb40b244c1832e2572070c4bd048a07c44cf80af00ce013c25c8b8d02e624e40878119124e00f402f84f30bd6137c00a80e117bd0c5e0728309131e0a6404e82ed015e0084033804f0206039c4a481a102cb026428285070bd617b42c3853506320b1c15582c9059605944c388e305f705d45e440e7809e12e425e8b8d02e624e408c81a516be249a072c0e5032a028c04d835b020a019c02784bb0972039c59b82c1058a0b1c124824f062e256c4c68983015a0bec6064317820a019c02780af05e2307404c897f0a0a0a7c0b0c5eb0b0e0c62073c04f132a255c05782f117a1039646680e501ce0d6c0828067097a0bac1848305131225cc4ca8245183202bc0f880b9068a2eac0cb895681cf0d6c0828067097612fc25c80e70892058403982c1184e0b14163894717c6092460e8455127e0f5c459416192e626544a280af05e201c45c6893317c2255a073c067097212f404e82eb060a26545c5894481cb305407281a106b604140108067009e12e460c8995017202bc17880990a0a141c28485eb0bda178427985870a4214d42b7852f01ce058422483c711be26245ba893303ee045409f4161932a02bc04e830913120a64260831702c103961ad810500ce12ec25c80e511da01cc18280270589237e17880af009e0a6418e837f050913060278c02862f130425f8175062e01fc042804905c10c5e4ca82f1098212fc25e82e511be01dc3ee8381062d23b61ad810500ce03946138bbd17c5039625c84bd132a25141788071171a05cc491810f1849008607180e500422df40da88ed12f12df648084bd11da25e412281f117fe2fcc4ae8949015a065c5c085458b5a15140df40218042019c25d84b9181601cc18282c1058a0b1c1248c21032a06d44bb8b7d182d30866058c15860a2332605c02106b6038c03384bd183225cc4ca81b5048a0bc40f88bd517e6255c4a2809f832e139a010c35b097612e425e8211182a00940108027013e02840b98c0a97bf267c03382ed18422f7c4a44c21933e0bb40338be112b923b603384b9097a08444a48071171a06bc6138173127226640878119034a249c01e899f009e12e405782ed09c202641e38507089217b418484e311da263a5efc19f17bd2e2e5c6816f015e24cc0ba8b8b12ad30561ad80e300ce12e425e8211184230540388b8d035e05cc0878c25184f12f403884b9035e05cc01984bb060a0b12612c04f097226244ca8933061202bc17881a50892308e1e384e0984308440718bbd85f60d6c03384bb0972248c039830505820b14163803304922ef460e80a5183f) (ReplayFast.packedGroup 6 0x2645fb824f12220a545d384eb001604ea04cc01112360bf41548bd3121212e425d8b3708da11d41f38303017a245c108868c80bf12e425d8b370022013c1828c2717ee00c41278b5d122224344898b97007e0a54056805f09e617ac282809905de245a03fc07f16f102f6038804f097212f40518173021e138409d80e109d60a64081407f80fe2ef403f80bd16ee0bea186cb2511f10bee49380110976245448988ed002201ac48680ad009e038448c8bb117a102f65bb80bc856312ec1c880e0817b01fc00889150022243425d839105ea01ac0cd80ad009e03845e8407f96ee004418580e109820c2417580a3013a013c4868915122e244c0cd806b017a01fc16382c905960f1c48888db0092020c0ba850a82c300445ac411380d22eaa081c0a3013a004408984bb097212f45c58303122e265407a8405005e05cc4a340e5897a028c25c809d097603d4017817301660044089847908da08140b0830301ca041c48288fb080a23ba072c533015e0bac0088113009e040c1588069013214242f0851701ca013c1e7890503ee034a081c27b08da11d41f380af05d6028c04e804f00fe266c499810311f6045403482fa82c311e4236820504f612f405184b9013a12ec07a802f02e614cc0598031053202bc175804f01c20c3416182c7080e058460d80690175101e070827b08da11d41f38533009e269c4a48939120201a41e7811505f707dc21a87c882c314cc057804f02c20ac403488cc856325341e7892882c309ec236847507ce14cc057804f056201a40b042b1929a24a447784d703ee1f22108c011123624241e7827b08da11d41f381a9015e0bac02780e1061a246426b86b502c3026428285090bd617842c3856f0a6904f65bf84f28207004425d84b9097a24544a28bbb01e90386083810b120102f60358299009e02ee04c81610a0901fe027806b09da058a010cb850ad900462608b7900fe004425c82eb036a0382008c0bd017601fc1758011004212ec23c846d097a25dc5de8211126e23fc0fb82050f4902ee05d80bd80fe004425d84b9134a0bf417c898d166e265205dc07f017625045be8be305520bdc46f894881770bac6138983130d01fe5bc807f0176004425e81b5048a02f40cb810303e2019c49b8bbd11fe305460980b902023022081c0bb017a065c03f84bd036a09140f880e7809e14b205ec07f036a02ec00884bd048a07c402784b9128e01c45c68b6d02e624dc0ba810f03322cca03fc07f17e6004405e8067009e300405d40e597b224f203fc01100fe02f4033804f12f6026428285eb0a7e06fc05d407f802201fc05ec10312ed01fe03f8baf01ce02ea03fc0bb002212e425e8937128e25dc0d28071035e05bc081817500fd02ee4ad8011804212ec23c846d097212f400882eb012e0bbc17982ed16d226445e1813d017a2cdc4b989330176237a05ec2f305de0bb44c882eb004212ec25c84bd12e2262403982c5184e2e04127821112fe0a7c3e840bb840a23ec10881f70f49027e25d84b9176d004625f801108a101fe033804f16c50046008806701b212f403f81b5048a07c405d80bd17e62ef41858309173a23e404f8942817b02ec05e813d116606644c18930817b12f40da824503e2019c027830b061224c44c78199020a2f8404c8ba5128502ee4a9830913062dd409e84f7127d01fe0088021097612f403f8bf3177a0c2c1848bf880ff01fc081810111e501fe00880bb017a019c02784b901ca25c449689830332250408a8bc10892026c5b1817502f205dc46e8921008e01fa072c0110176066c07340bd80ce013c1858309181624c44b881a517a102ee218802100ce013c25d84bf097212f44a7895302062cdc184898312ae2dd449f8bf51256249c08a87e70fd22f0404c84070fca141c22a84930bda0fa41e885210b7e03ac2f780bd0176175a008c4bf08a2004414c8021097612fc25c80e5036a112422a83f7102e136440a40e580222ef425d80e50722302a072c29900ce013c0728baf00c3026428285eb09e60182072c0e50562249c0cc892c85630394073c067009e2f42072c94f127e309c46f896f12b9004625f845106162e6c182830b01ca2fcc051829904f6008402784bb08da12e425e847701ce09140f8834d05f600440cb852f10ce057c3ef40118532019c02780990a1217842b78517002214bc15884e712010ac61588c0e8a5f23c44ae42fb84f625244a288ef049623441a2851d0aea0a02073c3050616027414c8067009e0bec5d780990a0a17ac279858718220c7418c82c701ce2664165808111c5039e28485e10ade0a64010804f0976300c4b9824b01ce0a0217dc305061603945f982990042019c02784bb1282252449f819b0132141449185eb0b0e0c74073c383102d039625f84510146013c25e830b01ca024c0828c0b1272257412281f101ce14b44a440e78146027425c84bd02e605bc08781751665039618580a300ce013c25e80e7048a07c4072893912ba066404c8ba512f1039617d815901ca22cc27bc19f1255039617d80a3097a039c12281f1060a019c02780990a12178429788e50562039449942b180ce013c04c85090bc215bc28385ed0af20a64010824b02c60ac414083c70686142c0ae8c0c85f712f405180e7060a027414c8067009e12e417d817302de04640ba89790ad6))) (q (q (ReplayFast.packedGroup 6 0xe0c34846a786fe0e24353492d81be24ae55f8a9703ea2aea1fdc09b00560fec0a542e380e601b4016801907fa09d4171463f86862d4c18dc09d00e601bc2388393063518ee31d84db0c7d24a626e84d90d4d138e27189278a420cda491c52109c524861228246923f10f4227491d876e246e283854c920b08c44824919838a079248bc4d90cad173e2e78bce922b15245f24913873a0eda488c06d00e201bc06f8077121228ac0bb8a28921b0aac1ae46bb80e601bc1bb86ba921714bc2cb490980da01c40378a25156e05e455c490580da01c448246bb864e0dca350c6a109b61aea482c42903212406285855e91ff141c1da46358d2208ec31a48fb80da01c40c847a589121e9247cc049010504860908123090112de03481970a1904460298111096d23ce03582f70a7923c6184828e91df0e741dc48ed91ca02940378b3085970b2c1648a0691d70f840a54439880a10e2472c071035a0292471c0ad00b5237e028896087570eac253848091bb0bf41e4828291b70d2c183828e91670c0445948d1843e106a466c23f03a60882460c39b076d22d619083388d6b13fc2d846998d321ad2459c25305151a6626d869890cf15442e245eb884a115213cc5eb05a509be137801f04f1205612782708fd314bc0f145098a120b4a3f3c1cd16610d8e1c483628fcb0c9c1a047df89520d323e8c22f0f9304d40f747b989de0cf23d2c22f09a11a3611781ec8a6f141429b45f1895207fa2f7c3a5074d17b61bc82b906d917ae282857c8bcf0c9c1b645e1845a13422efc51701fb032407e45dd8a5a06022edc5090b4d175e0e382168bab01ac03485d3873a1032292c32306c10b4616885090a4917460298573178a2dac5e3800b00bd173e03582f90a79173603680a48b8f0de41b945c1849a0a222dec049010104f6141813d00b9167602883450ace15c406b42a1807e02b4150805c886f0ea41d3438b94f20f3c538432d87160cb41b643af879210da148c4210b39095e1d7829084ab095c12a84808b6f2dc402f451b83ee146a2dac423082d16be20f84d08a3702d4069851b16d611da2d6c0a70072016a2d4c43f0149167e0da8b268b3b0e9420b459b883e105a108c19904211656126834b060e0a220c7c18f08ed162e0e382128b0f0b3403d4583858e09c22c0c03304e515ee24184d08af30d1406b4577980a01722b7c37b09a1046e08d81368a832f6c02e41618a7a05820dcc5410371063e29884e70411062e0c784cd031515ae1df82748a4f0d1c29384e28ad3145405c4189980a016a0c3c189030d080e02d8b73017106fe0cb81be83f707ec239820281c3014c07044e180a61382073c19901cd13ae02a84ea8acf0bdc5df416585de059218bc065062d016e027805a80bb013c02e407d80ca01f2074c06701d103ae03380ea85070154141407980ca01e2157c06b055d0a0602a8280850f0154143428580aa0a1209fc053027d035e02880d681ab014406a40d380a2034a156c06b055901ee032807a8ac7179c2cd45578bce16722aac5e70aed15462f385b48a271784289453d8bd6301a25bc5eb096d14d62f585cc821b15a408645338ad2158a297c5690aa114b62b4853c8a5315a4294452b8b5e16a2293c5af0b3d14862d785948a3f16bc2c145178b5e149a285c5d30b8d14262e985808a0f174c2db44c18be21302282c5f10b8113fe2f885bc89ef159c2c544ed8b5a1742274c5ad0aad139e2e78554897f17b425f44618bbe1182271c5dd08c1137e2ed846089831754230410d8a56043200ac4e9002912fe2718014896f137c00a447780a62ffa05cc0b900a22e2221ac22b16a910760388b3a883701c459e408380da020a1e1c48507850afe03982be858701cc1614419897210620a5c057029505ce038817282d701c40b5416d80e205b20b7c07102dd05c60388170844712f4111436f89760dba20bc4b908350dc625d837086e712ec1b9436d89760db2145c059051502060368080810b01b404243c1890a0f021e2c48507890d062438340880f12e420e43a78972105a0f6c48903d907be24481ee86eb120c25b4225897a0892110c4bd044103c603780f081df01bc077431b89760dd2146c05905190a3e02c828e85130164144430d84a62caa17dc057163d004600888c0858b004445a4187830e1342158c3a704b90a461d68034842330145eb4205846206320b0c587063504ee02c829082730e441c9832d06e5043e2678246820707d409c40f58ace15ea072c4ff0bd6147a070cb6502ba2cd205ec0b1037d027e0388b20813305dc5b1407f835e112202fc05302750046008809f01c100465bb80e117e600445ce809902c1004603f809f00fe01cc25d84b9097a004407a8031058a028c05e401180fe0044484890d0332017c5bc407f81c22fcc03f8b770022242c0cb890c80ff2ddc03f80e1097a06c412281f117e6004448a8161172e23ac48684e705d60bd45ba891281c301fc5c880bd97aa01fa04cc30b177901fe0088be700fe026404fcb79060a2ef204cc07f0132038418182b08133249c25c84bb00fe2cdc1548099013e24c4056830c813301fc493805f097212ec59b807308f211b425e8477013203d41028031058a039418188ff126e26944cf834d03ee135c1a287b88133249c02f82a90022013c48d890d12122f4c17e80ad176a) (ReplayFast.packedGroup 6 0x28c15f4369876610a41b484f5035e103227ac41d058e05b401982bf060a1036212845300ce01ac032806907f2100434c83a1081a172c294852d01f613d426c86048a6f0f3c009451187661074163842901090f9e1b7847f16610da620e806b00ca01a41b443cb80ce01a42eb415387661074035806500d2054c1b4c511084a1aa409381810a76147c16982630cc1054e1d9836902a6107421482c700ca01a4035808514a1054e1d9842904320da4212800b011e01ac03283e7002e296c0a981190a6e04dc0b68a77009606bc4da8a6914f20a841e585b682a714dc0a94583861615ae0d780a48a6f0194035842500d20fe4225869914f20e84219840d0b9614b427a43e7883a0b1c04243698766107421482c7099a019c032806906060afc1608033003e096c129836907ce020c51443e780ce019410c817102da06b40d78083044628dc5178a2708e60f3c1f386988a2310a430b450183020b4c296858489eb0194034861b0d6213ae0938180883b109420e84270cd91076213841c897f17742e5441d885201940348613083e049c33781810a6e17521d9c41f0c52109431385d50b92147c0358065084e188416984290c1a01a42e5852d083a0ecc0c0441d884a189c20f86290baa17142a8839d084e18841da82630c3d039623f82008027004c07243bf84ce23ba1dec499091e12544544335864e0dba16cc24504522cc216bc3d501d1086608f841c8423108c1d682b7074d044601d88e2819f045c0a540cd80922e8203dc37b0681009623484630699005e032806b149100461088657004a270c05a89f105260bbc4f5801102120d144f189c300ae27540138017033202c446f85f90b0617da008c025042227c400884eb009b1a7426c86a2804b0094056821105322bf2012c6570076016c108829b05322c4c27a8687004a195c1088299154e02d432c85110a0200ec0138023002e01ec13882730d060cd419f83bd14c60334026407b80460b1c16c82d705b6298c03d80f7009b1a0455e40258cae084414c8aa7016a015c56b84f50a2213cc01d804d004e005c588806b0496044410c8acb15d615ac1df8335067e09cc06781df097e0094172468784220a5414c8b0a8d03187407742118422016457d42118d02195c02c8b0d015e015c1088ad48d07005c04041a5820e0692340c05913d912fe00b8185174108660348115097d033602080f7019902ae011821901dd011602280aa8cfb0a4c4e5467b93b2275c14989dc80fb05f403e467587460f02334c47f08e60d3229ec0ad033214f446f84f30006016a270c11509c1196e11881928cb3009c00b8487090a09d232bc65700b22a2232bc9bd05322a2a227c43107d2113a0d2c1a51649194e26d86b68c9f00e45c9464d852a2c2a2b5c027002e15aa324c03b00b5191615c83a680230a6414b89f505260a6400889ea862b028401386468023009c00b801107fe09d2187c127077500461498299090e0c3c188831500ae01340118017002227544e189eb067e26f42fb86450c9218742688231174203bc4d989d3008203dc03d8101179519260138017084e0ef41394647884e107c15f45f780ca01ac2fb89b305b627ba2fcc8df06a217e2322c19913c504f62c489ec8027004c002813c8c870e6c1da463786422d5a2c4c299053e2c222c3c3790f490b8e17188c08a3304fc28c80d689d710041ad84eb0c6e136c31e44eb81420d4c1c984eb06ea127c321858704fe1622321c68309b619f22c4c6b309b61a5a2c3c66309b6196a275c05900ae2c3c55981f515c50d6e2518374804b005c012842b085e04da072c4eb00bd02de0b9816d03a608b411140ab8156041407b835b0b0e039405b45418a821622320c11d051503a6184828a816f02dc07b80e881d70d6c075432f865e18ee12d8480865b0de4159832c8b4f142c2d346338452233230ec4bd0452134230ac2650c1f0e741da460b88b2116c5a145ff84c60fc41da45fb87da0e6c1da82cf0be7147c2dc45c787860f04025881489d30e041ae43fb8a0a10221c6c39d06370edc171c7e90b75062e096818a841b241400a40c78b6e017200ac2e3002a031648b8652802b0b8c1fd801516a618cc04e809b0942127c18d85ff1652191432682450cae1a2c327844908661a440f98b14802b0b8c00a83530c8900561aa82e30bf618cc1a183fb095a183c04e802d0c860a240368071002a27dc53f8179150100561a186490be60274039806d00c601c403780c70192031430e822f03da11fc00a807701ee19042e38647071a0dfc49540159432287450b8a2114460454125801509d208322ffc07300e211bc2cd42e392520b8c350437183e62d2a1a7c62d0192181a171c3710c160fec31d82e30d760d3c30a85fe85c7182c17185ff0c7f12845a942e386e2182c1fd863b05c60d4c30ac09d00de19ec1c6892c85c70fec036802d00320d4c18d86150cea0dd432c82e30cd201dc13082710c7d0b8e1bc82e28c7f287c53081f5148d0dc6305807300da00b400c806f06fa18fc35d835306e2185434085ff0cea0de413886690cb201dc130831114d518fe3058b53094219ec34083810d0d0fee04d802b02960fec31ac49f06e9182e1a1863b013a026c015806f0c7e0e345a9849f02960914345892b0d2208ec31a80df0c151a465838aa903ea2b62345c6a70d16)) (q (ReplayFast.packedGroup 6 0x2d4c39e46cf87d20dd2366cb530e991ade03f8063097e0aa422784bd0d6e136c114857b0e791aee114857a8d6f01fc3a686b389061872358c0c905a615fc2c284ef0a520cec07e831f01b20dba227c0c909ba1364354844f00ee224c310c12704ce18822efc0d90bbe153a227c8430c660e74093869d0a9a141c285844f076d1aa626c80c90e8a1ca431982670e2e14ec314854e8b972d4c45244bf897e0ffe13882bf060a0ffc2264501874210cc20444bf80fe0aa4330866d073a099c337807705a615fc2be85510a0a0ed4227c44f08110ebe26e83ae881b10c41f2412389b21e6a031c06302460f1637284db0dc5048e031807f078a048c0ac82a9097e14042e5840d10bd19d626d88548b97056415486750ba6172c2968683024e060403b86a79062136c41646838e5a136c3954675881a216a280c2a900fe05641e2812300c612fc206877a897f140425f84d910c112fe26c88310e5a12fc42e450189b21df2031c07f078a048c0ac82a900c61404307c6ff09b61bca280c2d1073a174c2e285510766099c32b83b487671b8426d86de85a31bec26d86ee84f31b5c26d86ce81f313741d9406380fe0f14091806302b20aa413c8675019203e4341836705a2088c34b82670a12136c39d812700ee1402284c74b0c1e01dc284854c8d2f20e426d88488d0708a425e857b0c3a1d2434188468c1f1d2c34b87cc81f303240ac82a901f20d9c11182d10ba617142a585510d46099c30746a38d3a136c3d886970e411a7639487b50d2f049c349c1c503cd135641d84db10950b4603982a90d0e0b4426d86930e7201dc50784d509a6281450982410d230c1405242d191261d1403b8a0f072e0b4407f468b914a136c4484687906a136c42140f982b2187434384690ba60dbc2e580d90a5203e2343c229097a15ec30e874310821a0e03b88d68ceb19d4340c90f0f4119d615486610ba6172428f866d04ce0b4c03b866f8e22136c384466d8ee6136c3b446618f36136c3c5427982b20aa413c866102cd088e11481d3047e088a330c15909ba136444985d30b8a154439f883d024e0efa32fc0d901f109e65f4865f09b21dcc3cd807704ce09e42e9465f8e161c1413385d30b8a1544307c60f0caf0fa422a44bf824e01dc25f85d2881b103415f803317da05b2206c305168d0f1601780310819048e27a812304e3096c12783ff0781048e15f811d02460464116c271078908861f4845280ff088403f822d0cb114862dc85bb0a5e148432b81e68cb306340c880470101195e22f833a8c53148419e4621877e186e2f982d280ff01fc5a6841d883a136c26e886280ff2d3403f84c387fe115203fc07f065f059c10dc8ab02d3136c44d416789ba136444e407f82d2059c110859d057e093c261861700fe032405bc70109b61bd203fc2bf049e0564154861b112220ec44f839d0ba6099c2e28a9109aa134c5468a93043601fc10f8259097a0dbc05b84c70f86071424b8563064221b4252832e8c37136c452884b0ba6099c3dc85c48c2f1e8c26d8790898705a40b381590552137426c8793107a1bdc44982670192174c47385c50bc2152c1b3853b016e1f1224fc33301da0dba1b1c31106c50eae1fb863487170fdc24f42dd8d921b341338b38856712f40e983aa844f094c18082be830f0e2c0c38221871608820c3c22d097a06340c8859d05ba061c5ef846b006203c4113422186f20acc11684bd165e11ac1108241098611422f0c4bd0bc1183606f86f28b6f17142a8860e87170e2c2db860d08a1184e269835c8c23142c2e9460d860a06bc0b9803317bd07962f285490b1e0794302c45f067117ee58e8b45116902de11f80b68bf30fd433a449f893e0f92274c32309d117de19884808bdf0cc43ef45dd91360e0444440bb816202ea2e8c46309a116de0b3859d17be009c2ce8073014916761828450881f0e84219840e8acf099459c453b840e246228dc1c50ac61712288c11f035605ca210c3ff07850046103801087170acc1c5441d90ae136442c43b389b21bda1d7c4d90f250e2e2288455035e0fe42244369891612443a9436384c617ea18bc1090b39041617e83ae81cf041c28d407d815a039a021c04300f903ae08280ea82df0c941b1416580aa159a0a9c1b311d502460538316811f10842f7408d95e62bbc14a89e0810f10a4213808480c713d40414017883e1444033806500d60da4518806914a2054c53a83b30852109410c801700c6028c0b6816f0232087c51e8a67010e01ac032844b08860c2453b8699079a29c2031c1530a220da403184250852019c032806b146201a45288a75076600cc00f816d11a204dc0d78a67147a021e53c84d70d62049c30d406380ca01ac539808714e20164031845307f20a2a043c06500d201ac52884290432005c1d98087001a0244046808f04f6107451e811902da06bc1c589b50ba2059220ec425085201ac032841d1369018e032806b00d22944031856a883b0a642db436986d20ecc288815300ca01a452a841d058e294c2ee801f0a760afa2eec51100ca01a452983b302a610a452a841d058e177429dc301149e26c40438001053214ec02e45dd80ca01a4529842507660afc019824f04a604dc5268a4f14720a4c2dbc65f024e184229dc00d0122019403484f316fe0a041a28a1889eb007400f840d82da) (ReplayFast.packedGroup 6 0x18c0c3821a84f3018c1d78279030e114425e82a908620c145ef825904b609c4330839d081217142e4852b0c2e120c0fe82b309b61d3c3c2849706460d742b1838903861dfc250848085671e243c98b1d06a61e0a13cc0630437167416040fb8a021e1c274878c80c703ec1b380fb078a086c03180fb055209e41ce82b3024e0b4403b840d04c6202426d880485a3109c35342b388521a0a13cc42510ba136c429421b80c610a421380fb084a021c15487070eca1de4365877d0eee01dc1ce826f0eb6098c1698a6d0afa134c1fd40fb80c60aa407d860f084e132c340821b04f20ffc34b4279884e1094265883f00ee1ac4130881e843710a431d40fb855203ec159827905a2049c13383bf05ba16c42dc85050a3e0b3c17484db0a0202dc378821b0c690ba637b83110db90b46031842505a209e407d82b300c6132c15480770d62098417484db084a2062174c063099603ec1598279055201dc3588261084a208a13cc063084e0ecc07d82b300c6109c21282a901920c7c343812705ba099413c83ab09b2200213cc42708520ba40fe87ad0ffe071413c850085d3136421388450a020ba42e2431f884e109442181270dbe0b76064852111dd0ace07d806308520b7415986c709b20eac36242b3863e0ce4133839d00c603ec16e82a901920acc26c83150f721714204843116a10c5621484be85670aa403184cb063e03ec214842705ba127c2128315098a0acc38b836b07561d321b5c0c90d5214ec0ac86110a990ce60318429084e03ec16e872909b20eac393431f80c610a4212874509b61ce216ec42905520b741ce831f04ce0ce436186c70a0217142a883b507da1af219cc2670552032419c8267073a0ed41f487b90b8a1024218845283fb074c319823f094608640fe43398c5216e218fc42708521c9439485010b8a1544367871a85bb109c21284290e461d143608741019214042e284ef0e3a098419e40fb80c6021c154831f05ba03ec36b84d907561b5207dc2a900c6132c2668087084a0c7c16e833906d6099c03b82d30afa161428285290ba605641f380d901f50dae154808705ba109c3b984d907561dc219cc79b09b20eac3cc42dd884e0ce41ce836b04ce129c36b86d30a0217142e4855109de147c1da83f707d20dd425082dc894f099c1ce807705a615fc2be85510a0a0efc2e9840902ee1b8c22fc4d314b90dae19c84270ee61db428085c50aa21b3c3ac4339884e10943b5879b0f2a1b4428080770b92147c19c42b3894e12f403982230c660dac27a8121056600d218fc0630852109c21282a90e161c14388826708be0c7c26c86350e1d117e21484250e160e74349870d081217142a883b507da1c0a1fbc3a107ee099c1da82d307d601dc36a43f7884e1dcc26c877086730b4c130875c863f0fdc26c870e82cf0e74093840910ce059a03fc1c509361302031c07f00c60de425e86bb083901fe031837900fe121430e407f80c60de403f86b3016f03e405b421b873a0fa41fb83b70de216c4282850082cf0e7407fc657076d01fe031837900fe15ec06480ff02ce1b3431d812704361acc1bc87cb0c3a0714234854f03cd086e35b821a85d3152c277860503cd03fe03f80630af603241bc865f0d9a1b9409380ff067a0ce412f831f08be0ba41b781e700ea177a377c26510351b9635984be81ff164c2cb85070a5203fc47746cd86f21acc345465f81920aa426c84dd11260e74366865f024e114421884090dca171232fc3790e2e187429d84690a9f153c1b785170cbd1b361ce84dd09b21cfc09386cd0dcb152c2a881e9096312c41db46cd8552171436640ff81fe097c03a82e88af70ebc1bc84bd045215ec30b46e38f3e1d8c367c3ed0c291b362e981590c651ade2518b528d272e5438846758f2610cc3c6440d85a617cc1dc43ff84ce01dc35842798b8a152c0f3406384f20f1413c806306cf19d4430406384f2018c13882bf060a113c20e406384f2018c03f84bd05520ffc20684db0452214c1ce8683024e10742bd8367166211cc34985c50d6d1a4e2a886cf076d011e0238082881b09e4154807f07fe20c4396885d00ee049c40482630c3623ba1ffc77d09b61dd213cc40d0c1e0ffc03f840d04f20aa434983b305a20e7409383bf0d7f16c428286b788121a8e21884508d271b1c26d86be8a13071410381e2881b10342848271057e0c14227832e8a1301fc031840d0d02032415486970c7601dc28484db0c66223c093826705a615fc3e0854b0d25142606485088c771d2c26d873a8c43096431d4509914618cc1338508881b0ffc20644bf8e9a136c39e444f87fa1132206c4bf0192018c03f82a9089e1adc36684db081a133c1b38b3108e6074c35180770c422d4c44846a389b61a1c35181270a9a141c47782650ff9103603f8063097e1b3435b82a9089e032425e840d00ee18843588261045215ec410440d80c6089c25e82a90dc60e740938633045218742bd846308ce1ecc0e281e70a9a141c28583b70a0210241f4840d10891b8e25e86bb10811b3635b82a900fe018c25f844f01921b342678367166211cc0e9869d00ee18842e5469d90861a74093854d0a0e23bc36fc26510051b3635b82a900fe018c25f844f0d9a01dc31086b311491b36359884a8d6f0aa403f8063097e113c35b84cf06ce2cc423986cd09b6)))) (q (q (q (ReplayFast.packedGroup 6 0x12c116435f96920d7a17fc2f705e20bfc58c453d81620c6229dc04f16c114c61ec8b228a5707d423b451b80e206ac05242f585ea092c1404505821215e219ac3770669013628286530099141626e804c8a03071c260404d809a100402b815489eb16cc2e188c109e30e2c092815903190f7e0408192817b067405e41cd87f20f7a021c0a90085057e11581cc81c301445d1405f82be038202dc29f007e0172002c53109f2016c002805e89d316cc1dd44df864a037c1af44d3884e1152210c42508410b9e036807305cd0f7e2228452874b0f7c240408f884a0e942e3808e889b109426143f384b6113443f43bd877a0fca0bfc15d02fd128613f8876811f1284047422d80e608b225ec15d042507360e681ec845b093c01a408f811e10941d2845f003a00cc116434d86120d32253c1ad02e5076e0ed8372894706d422444a1874a109404784170232117a24fc9e916020a545814491895217da22fc417088205aa227c1cf03a200d2029c0530a7911361c18868881320f4155888087ff1fe421987f687f70c941c48b5687ef12a410043f58fbe0d5a1f9c48d10e90046008862e8483090405243e7955e271414c8aaa87cb093414643c5873a10221dfc26704ca20021d9c26906810e8e11f8246825704ac0998034872f16dc1c54349864a0d22167c5db059d0cee491833a87170e74205436b824e0c3c0c0852d0b750d9e2d3840886c70fb4460433991021364091422384462c7215fc303057d0c6e1308b38862b20f4130881c83b70c0c1c941d983b2076c01a42b3891e12443db40118c7a0044331427987ea18d2111c5570b49018e0318355010e0cba07dc4290bc1021e03183550436021c11182c1060a07f407d412390fe136c44540fb810e088c161801f01f600cc09b82c101060c14091868b09aa02dc25f8077024e29045228279147d096e1c4838110d9048e091821a84470b740314123810e018c16e82b305820c140fe82c30066028c0b6825b006208a459b80f104462cc40e18473078a136426e836711321cfc3e2839d07d6049c09142dd890e109c1bd861c8247081c18d408780c6121c154832706ee18742148087084a109c09183150f321b543b8870f0f460e7403b82dd0ba6102419c82630ec10ce6206817708bd0c5605b812300c60ce42438377062a187219cc06302460ddc243861d08521094213833906c6049c1ce848706ee187421382a909aa01dc20684db04c6206a138c55104e20ee21b1c377090e1874212868a85bb172428f82dc86730aa43a6884b114a049c03b839d081a098c41541238672048c26c86d682470ce40318377090e187421282a9024613641ce842708521dcc38880770ec6098c30d85fe867303e403184d906ee121c30e8427084a10a41548367073a137441e873f00ee049c206826310390c7e21283a307e60f0216ec07705a609c612f834084b3012c1a040fb884a09c2031c063169e03ea031c0fb00c62cdc16082c301460c14019801f04b2096c1c582dd02960c7c0fe81370802054218fc425089d0b7624184bd03a6128c24042b3884a09c416140fb81f610720fec42908a1061e19180ff84ca185449385b881f703fc2148063084e0b0405182c30066007c2128137049e096c1828b3705520dac1c580fb06720d8c0c3869709b607f4133873b112a052c0938ac115a60f3c566418789b6223a07dc06301fe109c161825b05820c1459b836b071610a4051803302da007c2128137049e021c154818701f6136c15981fd05ba049c18f826715a6134c568431f906e1ff4219826515a50ace26d8879111a07f419183a10926140428d87be81f703ec2d884db0cc219bc336867504ce0efc578817b14dd061e21382c304b60b041828b37071610a40518033003e109409b824f0552061c18f81fd02960acc09383b304ce2b345688acf15a62b041cb83cf11310ece34e80c90dc10c7e256831f01921bea1b5c32f01fe10a403184270582028c161803302da10941d9821b09b2136c319868b09aa12fc43f87c3073a099c0938323038a125c1b543c587f20f921d9c2c101460b0c019816d003e04dc127821b06ce18cc1d9889f10961d34133812715a20e5c56743b3873a137439f8881107a1f14093832304ce0714248836b96de23ba1b3c8a502cf137444940ff82ce03fc30743638f2e1e3c3b7879d06c61d7a19cc8a3113a212445383631051059e5a68166866f0c8c174c265066d0ace39f871f0e8e0d8c39440fb8b42141407d41878f261e6c3b9879f06c61d8a0b3c0630566061c0b342d19056136c40d416784360aa435182d1097e059c34542d189b2137444981670e7d09e61cb84d3113d086e1d7861682d3012c13a40ff969a03fc10d84d902d1086e5c180ff80c60acc0c3821b04f203fc5a682d085bb136c39a87130e720c8c0e28497073a137c2b1850b0b4a184c20442d189b612fc34581270dde0b7207fc063030e086c13c80c9055203fc0fe82e9063e0e7409382dd04ca0b44218830508122f7c2e28033003e152c09b81e7150e2a140e283970f890b4622683e9102e0b441db431f8552224c44285fb10e612842e542e985521cdc39f85fb0c7e1cca07fc0c9111612fc3458127073a03fc168c32309e216e210dc27900c6061c10d82b384e216745ef421b89ba1364449873f024e0b74132881c830f) (ReplayFast.packedGroup 6 0x15d406b8bab00d201ac00689ff14160a1c10f83c70a22052c20a81f9090100c606b8a05000a282405989f701a6141428e8575175202544fe8109068a00244fc80bf00a200840178bab09c200344ff828703560f1c018814b142617c426b868481a727dc0f98a02812b02545004031801227e4018802f00d201ac4ff80d3141502564d582f30129034e182841302e603b45ef409593ee008408481031405024e509808b800a034c5044009941a280406b89f70202019c0028a0900a200841778bd0800b27dc028802111b2235c09d8005001227f41f08a13011627e4033810101ae14345cf8b8f1401022e05f80c1012500264fb80e1001100164d5808b012a0bac09d83c713ee0084059803105120d0c06a8b2d000a27f41f080c7142504ee018828b001207c44fb802f0146052c4fe80e183ea280a004c009060e283c4fb82eb0212283405780b300420c04505806b01c10026506803105121504057803105160f1c1448331068627dc01080b311b2235c08482f11756019c00489f913fa02fc04940eb834e283206bc0af1419034e29e8a0c81270f741f184808113001c5064021832a00842768a13005e11ac044843d029502260eb81f109da284c06b8a09004211ac04980890166236446b8a01032e066c4ff8a05082207e424089f7018227e44d580d304062cb401e84f913f62fec0a684f681af11ac07581d702a6281406b803107c204ec19884a50185054e0eb802108d600c446c88d70352068450989ff07c21044248813a81d711ac017815301ad008601080d789da284a04bc0eb01ad00862358195016600bc010830906160c145068a09141e282c04b814b03e210ac4fb83450a0a03ae2b882f4812f00841848a09060a282c125830b141e28342358097016600c400d80230052236446b83c707ae284414b82830ada2e1418b820f03b203ac19980c113f10c5e01083c7060a282c1858a0f061228240ca80b3005e05cc4ff81a1140a09140f8831713ed00860ca802f004205cc21d402180520654011846b0062006c46c88d703b20084224833387b60e92010c031041e11ac0ca80b30666030419889f717be27e45058449078e0f845048021072a283a04cc069013102be05789aa88d711ac4fe45199166282a276c19d140112de185839282770c2409d443b93fe065c50040bd817a2832110c30904410bce0588a0c827f06d416b8309005a0292007ca1305e602c41e38195068627dc0288107001627f40d589ff096e13b421d84d70a81002e083805103ee00245e38bab17ba003c09f40098012002c28c454583620bf44fe45418696283a0dbc197036d14f600389aa894b06c446c88d7005e02fc29e8481092212940a5453d806200bc03781b100ae0f6c0a580e90b3e17ba27bc29b1421096e26c825a89c301a40d08bc688d706645004469821227da232c42b140202c401e805d09e62dfc0038a1306160c145078a0b05ea118e1a289f6887302bc02e442b853226aa18ec06909c10bf64d581a78162069c14c82fc857f0bbc50640c785e62832000c0010016031a142c30700b20f5450880dd088a0292082c0bd07920a5c0ce80b105de150c29f8547178a14d427b88dd050a041421d853d063a0924125838308060b1c50582bf141d001e500819d01620a642158a110a8a15cc27d800711b910ae0ce80b105320bf44fe814d13f600f42bb43c18436032405b4367897e13641aec4dd0e7d0d3e1a7817b02ee286a1a7ca1502f22a6a0b2c32502c90c660578541063109de0248485090e093c13b431985920c620d1c1a308710d3605f80ee83172d040f340a184be028206ec92901b90596155836706b900560b2806d00e2062c00a42d982920552112c07705a9037635083e9013601c4037835b06ea089423982d881b7036c06e8b7a85230fa42f5422b80e601c42cd4225844a15e400a422580e201bc114822482cb01c4037822b0fcd00860b2802101d50776019803103b9028621583c0812301c4039829080bf2fc4048401180be00441a784c9090613142448451014218ac12381b50b3e029418480248143169c0648483016d017e2db80118b96132412384c50022090c32b846308d6080426384650906121c23480a100de00ac00c8029005a01cc04e813907ea19041f083d900be26a2050c46308d6080402b80a10149004626286a30021017e4af89a10162234c3248bfd017900462e584c9048e11ac24484d90022017c037807101360b6202fc4c9048e119c26280a1014a239412081b1036a10644a5893b11aa240c4d1896303ea02bc3d5805f0f99028626284510142118c234859f0699172e241848706ad172605780ad12b1171e16a85f30775170e22e81e284ef0b6c13b405b815e016a2dbc48309121e042418487109a032437345a78906121c20e4581898a11521a7c483090e12241a78676837702c40dd442d838e085e0ae8216878700742c04131826210b41e145a1815a06fa2c5c48709760ddc2684537864a243221bc43d086d0bf617e853682a305240a843b584c60ed22c3c6af0c32049c3164121824205aa2bec0ef04e7006c139457b83920852139c03104e5094e18082530275081621482048af308c4123431985da0c622b1c04b026d113e22781ec8a9f05642c5454d8b3a10fc1d344f1873a141c28584f1076d152e25d8586845b)) (q (ReplayFast.packedGroup 6 0x5e45824041808208bc0f7812d1765010602a812d15fa057c0208119083601e611782468083298c545815f03be2bac02080f7157a03bc05f868c808305e40548a8b00822a9c05a80790a06144c065419d846604b40f7419b80d2065c5e340cd85ca0334170417382e60e6c5b7417387da0e6c1da40c784fe126426685b109fe1a8c06340c383ae030a0b1c3f9123d010e0218bad1731054e06f832306be15ea05ec33d121602f20a1c90b03cd04f626d887682771374440411f87e6222a08bc2f90345044e20f854c8133119c04c410786f60eca076c4ad01d90416214865a82070ddc2f34101883e10da078c41f08bd03b624583bc810f100c04340eb884e1672074c80b102e0e0c40940e5874e105c184856a81c30144083850c81bb11c407240d9827a2c3204cc46f08fa11d404c40d387360fac0698b3881af03641b940d5885e1782069c8ff0b25031e1cd83ed07a10306064833c814f0edc48d80bc809f019402780a70c9d01d603a834f143102f60e381e68177053c0d8814a816708fc0e985f0815f049c2d985490b860eda055c39b0932118204dc3eb05c501d603a834f153205f45504097828a090c0fd409588162404109408b846210a42c54021811600841aa835110ed0086045837b00420d544254021811600841aa882a8043025404583770042025a04cc2550519025e04b8355111622a4155837f064a088c5ab4021812a022c19f8377012e0d54188888b06fe0084131831f1149025e1aa889e812b022c1aa88aa811712b4197837706f6022c26e840881172fbc1bd808b0127137441e408b89ba132c0458893073a0fc435f83b48117132c261408987e6227a037c4230c8901864f18afd053e2be202ec4b90b5d016e22085a880b309b403d4055845e07ba01fc42908a900f6039805703661a42018c07306060292002c00514be290c0bb8a56805311c423f81fe804708a4077402185560b3c29b4013838e049c216815d09d603dc0f3400f8ab2153a006c3f10775002615c85b4800f06d40524005800a2ba40bd8ac8800b05f40bc8ac4800708bc0e54001800a28240008003060e11a45074003800a282400189fd000227dc0838a0500b223944ff800709e62e1c2958a02800f001c5068005141226ac02d85c1140d001e0008005141227dc08485408003283400380051412280400189fd033226ac1798009140e00fc14f853b000201ac1e3851880130014504824d001227fc0388a0d000a282402c8a01001a0a2c47280a5051228140d7800e801b26ac0278a0105e6000c4fe8199000a28241808a0b060e283c4798bce8013283400380051412280400189fd033226ac179804f00d20c745e383c717b6016c503824d01d206ec5094007800e283c1788a0c800f031c509800514120d2c14288f0800b283413d8a01000627f40cc89ab05e6069c014829905de284c00983cd1422001c4ff8071035e02944fb80050bea0022002c107000a2812003c00313fa26ac500819905de0bcc14c8013079a28440d38a1304f600a40038a05001a27dc002c1b5000a236446b8101021227e4507806f014a112c05584d106ca03c2006c00313fa01a417789ab053228040cc82f30013013c0304007800627f403482ef13560a64500819905e6013c030810713ed000e4d580030366284c5068007141a000c0d589ff032a028c50089ab001214c4503803f053e0032004c003140228340d589ff05e626ac50882a30042051c4fd88b30011008601e805d09f62e7c0db4009822e28044d58003035627fc0d98a130146026c02b80051416101400482a1140e012c01a824d04a22824203829b0792051c412400d85e626ac0a6805d13f613ec0bb81bc8007283402b8a011356003450880dd05460294010822114120414509802306160c140a58a0f141607c423489f7068a025c17a80030aea13f402a40219356284450082f3000a00c450483e1060e0c045098a0f1416050c234802080630f1c4d58a0105e604145098305088e282c0b18573173e16840e089ff02ea0862006c00d141228040a689fb135600f402a84fb173e0bcc0db89ff00ae26ac232851a801b280417989ab009e0f640a6800d13f6283c01e82f10062284c0ce84691166282c0358b9280630f641848030806f00fc01b4055853210e201bc29f063100c602c80a5005a0a2a014ca0913fa066402a80af05d60bf450983050616282c507806b049610ac2348bc7178a118c140402394260c2c5078055015e0bac08b811f13f627fc0cb846901310086151804f00d6067417580bb0a760b2c01b824d023900362ca800d0696281c129803f0632282a006c2a314220f6446d400b849a0b5a004c05709f62e7c06e80a50366280405e8a12800b001450482bf004600a40048a0f001600c45008005141202244fe80eb1355002e006808913fa001450489f70042035c0458a13079e002c5028a010a8a2832045c00d011227f44fb8021016606d40d78a0513fe041c0fb8112811326ac04581b3142600140448a088117002450780230052022c018cb271425001e0038a08801b26ac5068009141e0d0c0028a09096e001c5094009801227e4018800d03e200bc04a89fd0362052c46b88d9018202fc1998092801b02544fe8031036227dc084800514120d1400489f9018202fc01080b3005e236446b85050a3a) (ReplayFast.packedGroup 6 0x15e1ff87fa80ab0e6c1e886b5076d01161d68044809f013c42d826104ca2102027c26304ca20ba022c41f01e20e9a020c4d509b2024a01dc4db112d00e60ed836e80430fcc044811f06fe21da00ac05b08a1000e001822f08f207b2001c0030c7e063a001c0030fa208bc0108039039a005412384270a9600ec067804500aa06ac1f4813f024a057c0f682110386074411a804f0082080c02b80ff0839015e1ce89130b62107409183230981013e197820309ba10740c38338808322ac3e585dd02a500e601084270a96063c117807902be010401c4045845e02ea020c0a3072100ee010837b00ad00860c7863f004100e633481ec8043000c1178021048e057c12281b508a21094137815f045e091c0c780a3048a06d422881d1083e06b40b380850362065408c8041007201f41a582270076018405680d1154600dc552403b839e00ec17f80450212013a022ca7d01a22a7454f8045152901f606c810d041201f2020c4cb03be023409c8217043e03a4020408d883e089c06c810d01d207aa03ec10d011a0a6414f8aed00fa2bfa046c08d00fa127a030c03903be01840fa818880c301840cc80ac81a32ad414f8aac80830344020421f937227244e689c5135a26fc02289ca843b13743d84217839e27744dd89cf13b626bc02289d6841b0a7c14c8afe831f00840c7420983ea07ae1f3820d03d5073e0e78ae483d719f44e341cf93be0a7c56f418f831e08bc0f6847306ea0d5a0c7c40106ad02ee0f581cf017503a60fa80e88313063c10484e709f216b4526829f14a502b60568188838323c412e410d821a19ea0a9c6fd10be1fe40a9888881d308240c78553138215a44e840cb838203a4065881c821b043414f829915b504360868ae08077292c14f8a46807300ec01c80008427279414989e6841b0a7c14a8ab0817702ec12340d981b2083432689f0841b162414989ea8147028c12240d384ca034a06ac37b090e03520f1c1e308b612ca101c1430d1500861178020820f0ca408340218f92008207fc45901fd07fe13282630fad04ce0e4821680ab04cc02a401d803a04a41ef41678462055e2148658819f055c0aa8167019d046608c81ec83f310bc05f41f7838e062a0f7c29103dd07ce26c84dd0f8903060e380c0839b057c03c81cd048907be0a183f1039507a61f4803e83af0a440eb41e784520e8a0ebc1d703ce136441183ef1141079e1f583f109b2209a0ecc04b0afa0cd20ebc3e905b1074e0eb820083170c84064818a83a30b440e5c4d917dd070607483810712203206bc2a901ad06f60ae85d2825b0ee422e80c0809b013409640f7809a03da072c04d01c900c6026803080b7013402d413f809a04fa003c04d000d06ae026844e8353013412041a7809a23b20cec04d0b99066e026859e814b01340524181951e2a441a28a8282b70c8424c839b09c5051e09380c90bb2164c2cb85070a5e079c0f4845d096104d647c83408257201c1df88208243013412b410d852a2b72080c427017d036e16482cd14ed03464de89d3136627ac4f7804513e5015e21387a4809b015c026840102a9012e1bb87e4806b10bc0c940278b260e6c47f40138b6216ec2ac852d0a5e004a010c68d00aa04040e88355004201340954021845e072c0d5802107d2048411781cb086a091c0aa8147048900860ce805502661a3423f8107010609241a88355024a07440e1822f039600d421a80210096009c3e386ab0d5a224442088710e86208437c80770002034412f834106ee2d6c441832501be0dfc1a483711459034603b831105aa15fc2c285550a5a0a9c1528183030200ec088827d032e02b40ad8bdb0336036c1c2823901a20432013c035033a0d5402a868d08fe041c0138351024a07440e1822f0396040421a81a70352135413184bf016e01dc12385c701de001c1c9831108a20cd409a41a9814624820d3c35505a1012e22b804b076e16e428f81a70f5e127440741a78352127437387311066069c43641a98e2a1f0c3d986d9034f01dc188826305a9012e3e3849d10e100861a8822f0396008426e82b280430674346847f020e11f41178101035610d4025824f06820ddc01381a7057600820d3c4cb0582091c07b841b083104d620f8247046a04d2025c487086a1a3423f847908e611f40ce81a70996012c010c4d90041069e24384350d1a11fc0ce80550266009c1a88035024a07440e1822f020206ac07781a706e6097c26c84dd00ba091c11a8893026b0eec2d88559042a084c09a860d10f904d61ce815d09821cbc192873482430fa40d48154820308bc0e5801480970e9c20b81af024100d6346835508fe015421a81bd006a01ec0ce81350266020c02587f50faa1f6c36d871904c60c4403b8a6a806b067401a404b89ba06f201ac055009606f421a822f0396083434681d1035604040e080350fa2192a0e0c355086a09ac26e87f482030154025825f037a10d411781cb041a1a341aa812503a211fc0d584dd0e32194411680350faa041c3ed86db062201dc2e382d507da15fc3fb8551020223bc3fc41bd886a0d540ddc7f109b21fca0d5c1cf0d1906a60a581678366114a0a1c4d902cd030606080c90285069e195834083470b7c2de412d80e2160a08cc21d069903de003810e81970e041bf8810817f121c2b7406380c6040a05acaf514f6))) (q (q (ReplayFast.packedGroup 6 0x1b4038835306aa19fc32e8029002e1acc1bc86010cd603f42c8831a80db01a4001806d09b61822036c229002e1acc2c5837901d601b426d867880db019c03280c901fa148c277833d116a0d4c036866680d301bc001806b00d2037403886a500121a6c1e5855f0a16103c2ea869904f21a5206ec0dd09b61952075c4db0c610376033806509b618c430483cb0ac2145c1aa80fd0cf1034e35c84db0d3d02be26e800300e201fc093800d03ae02bc2f280cf83ae000425981e308ae2472066c243014902f61cd80bc81870034101403584de09d4024803481431234061408f867e09ba038c0710f1a0ebc1d5879080e30f1c1d7879100e20ebc35b879080ff0004006400983760d4c00484b516a500263f083550052000c3aa87d306b618d41ba87a70fda11c423780090b1a159c18d8b390fd602843ec40098fe61f8401483210fa6166403f83fb07360e843f187eb0fde0024098808e817702ec37340cb83ce0032036c26100d9031e34084330f45030e249849910ed02f624a8321067502e6019801f026d00a6014841d01670eac038407d82ba072403e4097891a025a053c30b0945017e0be805e8137028c2518b78812f126c24987ce812b0d641c7407d8476025203ac5e5024a2452036c06d102101c620080ce80df107c5a6406d89b6203202cc30d07ca0b82025c3d511e1006e017801b026d000635b844d0002080a023c17b15cd00f618080e480730ad4066402787f2134a009c2650ec9000635b809703e2082c2a98515000201b400c80710056000c1d889050b0e04dc30c8909017201d2007c1270025000604b800100061adc0f380b3005200e411884290af207a411a821b016e03241688265004e225c3f8803d0c8604942d8800f0319009e13284db1152009c19e4039843602dc25f80c9024e00f426d882b04ca00e201ec8970fe201f41cd80a68073136c05e87fa80531adc20e4001812e07c410584e709f20ec403781e700020dec2138029046200fc0fc809b02520482014c37b03ce00e4079803d048600a201ec427014a03ac0664039884e0dec1a8811900060c9c2c5803902060164011802f08a204dc01e814e8003000411884290af2059c00e80fe8003000c1aa81e70762011c1a884cb00960e3c000404b809615f401c40b382920fe40aa406f883e0052023c3b10006079c1aa835102320764000c021097e086c05b84d5024e01dc037804714ba000408889b680df0214520404d865203c201dc03b115100262f6806f009a0022046c08d115100e6193803880fb01f440d40979252000c04b40ab8712137a04bc4d90156034c04b84ad09ba0ce410d841d01f2051c39f40978156034c0eb84ad018602cc06e809702d6137410d841d01f21cfc3f980c9024e02f4053826707320e7441e8009065d030e05580d303ce1374256821b083a03e439f886f0fe6049c0fb40ab89b212b410d81e701a6031c1ae80d306a2075c25684af09ba0ce407c886f0fe6037c19281c701e6032c0558029820e07ec014814502820164061811d014902ae2138235042a14cc22a80ab07f22262065c38f0102011c41e8077146a28cc1fc80cb02e62262063c351095a086c1ae832706ee12ec0eb83b109ba21bc0f3803901de072c017801b009604dc12f827302a20c3c08080c7113103760ea814107ed034e01f80d30af2090c482842903ce08c42568351014a04141968451027e139402d83f502520372082c4290102007408240d3822e057c2178231095a079c482845100b604a409784d909ba10740e5889901a621ba097c42f06f607e404d8120825305342888204824311e41004117810204a4082c12f029a08c40f384290af2241432c8243014a129c089846f03a60482078c26904220adc0e0409b88da1742006c003020a07bc00184d9001a034404d842f04620b74006837b090e137407c84d10b161fcc5bb888101be0b12068c4ad075e107407480f881370ebc26c835d024e03c2006c00303de045c0068081024a04e40e282070136034404984dd071a20e209cc00d0439004e0098912822f04e4006c1ef001a04161d7820703e5003626c8081001a0494078c4dd095a07cc0e2809b071a2264049832e81b30f0c2b1400d89b21d8c040812504c6003428385e906d212ca060c38902c90206226814303de0202049c41f02c5020626c809301b213640c480c109ba10a4082803f01e2207404083f904c60d4400f889910de0464146827f03022c240f08acc81b3136404984d9031212b426e80b70e7e049c03b881d04c60c3c1b585c70b6216e42dd831309fe147c296852f05a6060c28481bf03e6150c29f815117ba14d444c8477022e123403040c1889a12b4101818901b2079c26c80c1024e0d742148905040a08c42bc801d030d030626c84ad09ba02dc20e831501821fca06cc1ef0312000c26c84ad09ba02dc20e80d901d106262568003043505461fc8150830f129c02d81fc82bf0fe401f411b8006046a0a9c07103522d9a09cc4d90ee504ae0ee8620823f0c94280411987260436185845081ff08fc25340f1846216f40c940e98192182c0f284b281b31e4c10387c480bf017c2d640d189ba20da05dc73100ee20ca056c49f041a084a046c4a11055013e027812a811301dc2e3407d87da225a03cc019005a09d4173406187360f4a022c0330089) (ReplayFast.packedGroup 6 0x18400e839704ca107200ec231085205d40ac8115033e06445f581a3179a06e405640158af2241421480cd021a10a4003890506ae12a42bc81e7007e114400a813f025219a41004007812208c448284290116001c000835100420e3c2bc815f12da00ec0fc8157003a03fc0158b0f011a09fc019c4db0135001e0fe81e90af20244226820304622414218800700b60cbc05180330132055c26d815900de098c1cb409985ba0cbc22682030132022c00882ab073a10a404880bd0b8a1a8c1e240bd8aa207a41da406386fa018c0104009801204f2036c00900d902ee00480ba81630024063403b801200ea046c00901190086004802080af002402b40af801219c2055c0090c05029e0048606813700244364099801220ea040c0090de901fe004875680f300243a8407580121862037c009109501ae004887680d3002444f406780121ea202fc0090f450146004870080970024387403580121b62009c3ed012100361938010801300242268142801301fc0048081024a004c00681d7019e17942d980170775004e06580090026017c0458003006a13643ee40358022003406785e50b46004c1a88009006a1dcc3b380ab0d9100d6004800d010201d40674013801a024406785e50a92075c00480030102049406584e900262f940ff4009801a075c03381df01a2017c06a800906f2017c21784bb009500260348067001a033c2f285a30ab6178c0f882c70022002401a8051064a0e741cf84d90dfe037c59f85d7120e0d841c3810b034208f41578bc90ac900d60048011006a0d4403584d90dd101ae0068067019e17942ad80df120e08d42bc805e806b003406785e50b1e024400883370762136401a884e80131374004406980be10bc482801480cf003406785e903ae017c118842f11f6000c228843100b613c4340405f89b202bc1ae405d86da0042029c33500210146247811e806b038401a4043884e010a005c00b0255013e00580fa8097002c597404980161872021c00b09a100de0058259023500d625680c28067002c1bd842f04620b742bc815f00ba026c05f401784c60242008c0110d6e005a014c363012100460088122804b099404840178022048c035835506a6024400180710dd61eec0148865038a03241d5887b01d621e413280bd00cd004626c8068801702440088025118e002c46282931195002e00888b1002222f426280330b0200d413b8451119602c401b800b0332065c45c88bb01a60bea005c8b711920bb445e800b08ce131402188bb082e06dc0538b9f002e230a021c00b061606bc0ce4037890e12140248275098a09bc22884c700f2002c24480b9029a061445c819b1176230c07388ae806b00442628451115a1214243826f058e22f426384c9098a0b941278169006a22dc0218199032e22e404c88ba80670fe42c040118022009600584c50b0211441a5804a80230244008803301221214243826f009d00460488011004a00ce14f829513150096027809080230094243848306ae0d0c008898a804b121c242809105320b1c4ac88fd004a264c127827702d2238402f8924804b024414c84c508a2121424384c700f2002c15482e5009209d401980250b9203b449a81a5033625d2012c00b06161114052400b806e22c40288037098a11442c088fd004a0244005829f11e9014601b84c508a2160402588b1012223f414c88f6809f25f44c08299118900de2e5858107f2009445980e500a2013c084899d119e00dc4cb405192b222f401b8954809f121c26284c70b020fe401288b308a2002c17084850906039402782d7049200cc1a1809100a2014c46588cf119202c4164806f032a066445c814b01a7000445f406f85e201bc06980dd01ea0ab405783811085014e14f899d13260bdc0768053126903b60d9814b000225aa072c4c508a2160401282d70066002c1a183f9130223144a8898505e20424029892f0366052c00089648163172405888bc8133104c10c401181220a644b3801111d1024604880b303a1024635b81d080570c3407283a9013100660158019012204da01ac169006903ae1fe85ea81d30ca415840cf819e038626e81d7000213641a88029000601c407486f6819f00040eb80e109b212cc24780ed00061e0c067812502a1038622684d910e6123c2594017802e0382029c01700a5037600b816081a7005c287406f802e2d8a036c8470e4e05743ed401384c6004a035c4db00d3205c033c13b111601a4033888480d304ec44580030f120d5435b8353075621443de886b110e09940e2815a80cf0d4c43580030f120d5435b8b5310a21ef423781c5084204940c586ec80cb05e40be8ac2802f005c26c84dd0d49005e00b806900ca136c35c40658006019426d868e80cb0d541a9806700ca01ac2d5852900da01bc33980fd0bf901be1bf832506a60d5403585a50aae0eac34c8b5709b61992036c06b0b4a155c27786250c3e188c192837f05d218dc31382790d3101ae033806b0a4a2c74339401780d2019c035869f0d120d4c33f832500da000c038801706c21acc2d580090a660f2a036c3530cfe0c94033806b00060d8403885ab0a660f2c00486a503ce18e403683530cfd01b624b84cb00ce01ac192838902de1694277855706aa0d1c32e802904fe2ce42b3869904be17e434a406980ce019406980690006)) (q (ReplayFast.packedGroup 5 0xcbc1fc844d00ce0094003800306a2110c2228009000a08a40318085048e054c0d484b7003a02d405780db162d0016033844d0002110c04983f900060094003809f004a021422a8005003602e4323805b001a0042004c00107f2024c0128007000603641e1816d11f20012000c44d000600ec0058025003e080c1a880a1065e01b40008433040600ec009807c800301a40008041040600940038003002600840374001804a0d440048025000e002c1a8844d0026000c10182dd0076028419783a100560054000804b06ce049c007805700a9005601d802b004a0d44226837b084e016416e80030016001c4b4804302322c3c032800d00a60174011807b005e006c16d817100520d9a005c41f002a0094003837b00720d44005828d007600640328095005a00040198b0e805b000c10d8025002a001c1bd82dd0072006400f8325007600ac1a88065089a080c1cd80a1007e149a00fc02506a2002200cc3510726013c02e4015889a0054039859d003e114200ac015087e114200ac02d08de11f423d80250972001c00a84510882006200ac025000e0d4409a8393006e005402e4019800600942678047021e03dc0d380c500ea00640538911015d00b61158113074e007e22080a4801700941a88329075a002c01a801f00620974047841f000e0124022401f804a0d44147841f007900460238010802b000c101802506a2019404a806d00f22902005c015004a0d4415b804d012a019415d8253003e00b425c803b0006020c03580010956002c20f804901ee1142019c08d005600ca035c02506a22c3c532802b0175016e197802506a2016c0328095163601ac57b405d801a017203ec02b00a901e61b380b700ee0102012c41d089a080c01280030782000c10d806d016e1484096401181de0042037c367008201b405b8017011101b610d812700cd012e19780790096017c03f80b100f901ae155806c80cf00541b3403d813a00f202ec04700b90026004809a802700ec009820280cb096c034837f00d5018614e809080b70d64161401186e60042027c2b90021013615e8010808f0ddc0084039884600e201ac3ad009900c613580e8805300c40148a4f02ee2962014c065008d003e101800f015600d410181270742013c008805b0aa200a202dc12702ba071c29c855d0b8a13ac0bf8133097a0e2c0de80a901c608dc2e7404f824e0c9c1bb82710aba171409980d7037900fe0e381c500cd00c65618a3b02f22b1a015c27f012100861888090803b00c40434015800e0244226820304622414214857903d200fc0af803b002a114421881b5027e016c1978097048a13d4107804f0b7e) (ReplayFast.packedGroup 2 0x10d6e02cc000c003004e0002001c00101260fe4002832f0006113410180670002001c03084530862110c020839d004a0d44010807100d2026c0408127018201dc20682a907260172003c32f0082005c00484db00be001c028400980e20204003c127044a17cc477400580020fe422980010126)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17520 : (runProg 6 (evenMask 217) (s17520,get4 s17520 0) p17520).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  intro h64 h76 h80 h84 h96 h100 h104 h108 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u75 := (R u108 (R u80 (R u76 Z579 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z585 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z590 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z591 76) 80) 108)
  have u16 := (R u80 Z758 80)
  have u79 := (R u96 (R u80 (R u76 Z790 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z796 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z801 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z803 76) 80) 96)
  have u20 := (R u84 Z970 84)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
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
  have good : Claims4 f s17520 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5661 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1391 u75 75) u92 92),(R (R Z6890 u74 74) u88 88),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,(R u120 (R u84 Z2710 84) 120),(R (R Z4095 u78 78) u112 112)⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z5822 u112 112) u127 127),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1787,(R (R (R Z7042 u74 74) u75 75) u88 88),Z1787,Z1787⟩,(R u121 Z2964 121),(R Z4596 u112 112)⟩,⟨⟨(R u7 Z716 7),(R Z6224 u75 75),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u71 Z2016 71),(R (R Z7707 u88 88) u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3373,(R (R Z5056 u78 78) u127 127)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z6610 u104 104),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2404,Z3675,Z5388⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z5696 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1495,(R Z6910 u75 75),Z1495,Z1495⟩,(R u126 Z2803 126),Z4271⟩,⟨⟨(R u71 Z329 71),(R Z5856 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1834,(R (R Z7227 u75 75) u88 88),Z1834,Z1834⟩,(R u121 Z3047 121),(R Z4668 u112 112)⟩,⟨⟨(R u65 Z854 65),Z6368,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u57 Z2086 57),Z3443,(R Z5261 u112 112)⟩,⟨⟨(R u7 Z1143 7),(R Z6682 u104 104),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u57 Z2518 57),Z3733,(R Z5414 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5741,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 Z1581 96),Z6956,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u120 Z2855 120),Z4380⟩,⟨⟨(R u65 Z431 65),(R (R Z5992 u68 68) u92 92),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1921,Z7493,Z1921,Z1921⟩,(R u126 Z3198 126),(R Z4931 u78 78)⟩,⟨⟨(R u84 Z945 84),Z6460,(R u84 Z945 84),(R u84 Z945 84)⟩,(R Z2187 u74 74),Z3546,Z5298⟩,⟨⟨(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R Z6752 u68 68) u75 75),(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z1208 u20 20) u32 32) u56 56)⟩,Z2607,Z3801,(R Z5490 u112 112)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z5785 u127 127),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1723,(R Z6993 u92 92),Z1723,Z1723⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4499 u100 100)⟩,⟨⟨Z612,(R Z6082 u104 104),Z612,Z612⟩,⟨(R Z1971 u104 104),(R Z7613 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z3318,(R (R Z5011 u78 78) u127 127)⟩,⟨⟨Z1044,(R Z6528 u88 88),Z1044,Z1044⟩,(R (R Z2320 u46 46) u61 61),Z3595,(R Z5361 u100 100)⟩,⟨⟨Z1302,(R (R Z6824 u68 68) u104 104),Z1302,Z1302⟩,Z2658,Z3854,(R Z5552 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5671 u100 100) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z1415 u12 12) u20 20) u32 32),(R Z6894 u74 74),(R (R (R Z1415 u12 12) u20 20) u32 32),(R (R (R Z1415 u12 12) u20 20) u32 32)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4119 u78 78) u127 127)⟩,⟨⟨(R u7 Z305 7),Z5833,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1813 u100 100),(R (R Z7130 u74 74) u92 92),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u126 (R u121 Z2998 121) 126),(R Z4623 u112 112)⟩,⟨⟨(R u7 Z723 7),Z6244,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u71 Z2022 71),(R Z7741 u92 92),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3385,(R Z5201 u112 112)⟩,⟨⟨Z1121,Z6632,Z1121,Z1121⟩,Z2413,Z3691,(R Z5396 u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5704 u100 100) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z6920,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,(R u126 (R u120 Z2813 120) 126),Z4299⟩,⟨⟨(R u7 Z337 7),(R Z5868 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1871,(R Z7262 u75 75),Z1871,Z1871⟩,(R u121 Z3060 121),Z4679⟩,⟨⟨(R u84 Z891 84),Z6404,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u121 Z2117 121),Z3458,(R Z5267 u127 127)⟩,⟨⟨(R u7 Z1149 7),Z6710,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2544 121),Z3739,Z5429⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5749 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1659,Z6965,Z1659,Z1659⟩,(R Z2877 u127 127),(R Z4396 u112 112)⟩,⟨⟨Z459,(R Z6006 u68 68),Z459,Z459⟩,⟨Z1925,(R Z7520 u88 88),Z1925,Z1925⟩,(R u126 Z3206 126),(R Z4941 u78 78)⟩,⟨⟨(R u84 Z952 84),Z6484,(R u84 Z952 84),(R u84 Z952 84)⟩,(R Z2212 u44 44),Z3564,Z5308⟩,⟨⟨(R u57 Z1248 57),(R (R Z6758 u68 68) u75 75),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2619,Z3808,(R Z5502 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5794,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1743,Z7010,Z1743,Z1743⟩,(R u121 Z2952 121),Z4520⟩,⟨⟨Z621,(R Z6142 u74 74),Z621,Z621⟩,⟨(R Z1976 u104 104),(R Z7641 u88 88),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3325,(R (R Z5028 u78 78) u127 127)⟩,⟨⟨Z1054,(R Z6544 u92 92),Z1054,Z1054⟩,Z2336,Z3620,(R Z5366 u112 112)⟩,⟨⟨(R (R Z1314 u30 30) u58 58),(R (R (R Z6834 u68 68) u88 88) u104 104),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2666,Z3862,(R Z5565 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5679 u100 100) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1461,(R Z6899 u74 74),Z1461,Z1461⟩,Z2758,(R Z4207 u100 100)⟩,⟨⟨(R u7 Z310 7),(R Z5841 u112 112),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1817,(R Z7149 u74 74),Z1817,Z1817⟩,(R u57 Z3022 57),(R Z4648 u127 127)⟩,⟨⟨(R u1 Z814 1),Z6264,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2041,(R (R Z7754 u92 92) u104 104),Z2041,Z2041⟩,Z3413,(R Z5207 u127 127)⟩,⟨⟨(R Z1126 u88 88),Z6652,(R Z1126 u88 88),(R Z1126 u88 88)⟩,(R (R (R Z2451 u79 79) u112 112) u127 127),Z3710,(R Z5401 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5716 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z6926,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,Z2825,(R Z4311 u127 127)⟩,⟨⟨(R u7 Z344 7),(R (R Z5962 u68 68) u75 75),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1897,(R (R Z7273 u75 75) u104 104),Z1897,Z1897⟩,(R u64 Z3089 64),(R Z4691 u127 127)⟩,⟨⟨(R u84 Z903 84),Z6424,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u121 Z2125 121),Z3503,Z5283⟩,⟨⟨(R u71 Z1172 71),(R Z6719 u68 68),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2560,Z3775,(R Z5457 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5767 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z1695 65),Z6976,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R u120 (R (R Z2928 u88 88) u104 104) 120) u128 128),Z4414⟩,⟨⟨Z512,(R Z6020 u68 68),Z512,Z512⟩,⟨(R (R Z1948 u46 46) u54 54),Z7543,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R u126 Z3210 126) u128 128),(R Z4946 u78 78)⟩,⟨⟨(R (R (R u84 Z1018 84) u88 88) u92 92),(R Z6502 u88 88),(R (R (R u84 Z1018 84) u88 88) u92 92),(R (R (R u84 Z1018 84) u88 88) u92 92)⟩,(R u108 (R u76 Z2272 76) 108),Z3570,Z5325⟩,⟨⟨(R u121 Z1271 121),(R Z6767 u68 68),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2634,Z3824,(R Z5524 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5805,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1760 u100 100),Z7016,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u121 Z2956 121),Z4548⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z6192 u75 75) u88 88),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u7 Z1986 7),Z7666,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3337,(R (R Z5037 u78 78) u112 112)⟩,⟨⟨Z1074,Z6576,Z1074,Z1074⟩,Z2345,Z3647,Z5371⟩,⟨⟨Z1341,(R (R (R Z6843 u68 68) u92 92) u104 104),Z1341,Z1341⟩,Z2680,Z3881,(R Z5570 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5687 u100 100) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1476,(R Z6905 u75 75),Z1476,Z1476⟩,Z2767,Z4248⟩,⟨⟨(R u7 Z317 7),(R (R Z5846 u112 112) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1825,(R Z7203 u75 75),Z1825,Z1825⟩,(R u57 Z3032 57),(R Z4655 u112 112)⟩,⟨⟨(R u65 Z843 65),Z6284,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2053 u56 56),(R Z7836 u104 104),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3427,Z5233⟩,⟨⟨(R u7 Z1135 7),Z6664,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2507,Z3716,Z5406⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5734 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1565,Z6947,Z1565,Z1565⟩,(R Z2849 u56 56),(R Z4343 u112 112)⟩,⟨⟨(R u1 Z398 1),(R Z5978 u68 68),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1905,(R Z7309 u88 88),Z1905,Z1905⟩,(R u126 (R u121 Z3155 121) 126),(R Z4731 u127 127)⟩,⟨⟨(R Z938 u20 20),Z6440,(R Z938 u20 20),(R Z938 u20 20)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3530,(R Z5292 u112 112)⟩,⟨⟨(R (R (R Z1204 u20 20) u32 32) u56 56),(R (R (R Z6731 u68 68) u74 74) u75 75),(R (R (R Z1204 u20 20) u32 32) u56 56),(R (R (R Z1204 u20 20) u32 32) u56 56)⟩,(R (R Z2585 u54 54) u58 58),Z3782,(R Z5480 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5773 u112 112) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z1703 65),(R Z6985 u88 88),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2940 57),(R Z4480 u100 100)⟩,⟨⟨Z599,(R Z6032 u74 74),Z599,Z599⟩,⟨Z1956,Z7602,Z1956,Z1956⟩,(R u64 (R u62 Z3265 62) 64),(R Z4964 u78 78)⟩,⟨⟨Z1023,(R (R Z6514 u88 88) u104 104),Z1023,Z1023⟩,Z2295,Z3589,(R Z5352 u100 100)⟩,⟨⟨(R u121 Z1279 121),(R Z6811 u68 68),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2649,Z3837,(R Z5535 u112 112)⟩⟩,⟨⟨⟨Z268,(R Z5817 u112 112),Z268,Z268⟩,⟨(R Z1764 u100 100),Z7026,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u121 Z2960 121),(R Z4587 u127 127)⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z6208 u75 75),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u7 Z1993 7),(R (R Z7689 u88 88) u92 92),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3355,(R Z5045 u78 78)⟩,⟨⟨Z1079,Z6592,Z1079,Z1079⟩,(R u126 Z2382 126),Z3663,Z5378⟩,⟨⟨Z1385,(R Z6885 u74 74),Z1385,Z1385⟩,(R u120 (R u84 Z2699 84) 120),Z3939,Z5582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5662 u100 100) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1392 u75 75) u92 92),(R (R Z6891 u74 74) u92 92),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,Z2719,(R Z4113 u78 78)⟩,⟨⟨(R Z296 u72 72),Z5826,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1788,(R (R Z7045 u74 74) u75 75),Z1788,Z1788⟩,(R u126 (R u121 Z2992 121) 126),(R Z4618 u127 127)⟩,⟨⟨(R u7 Z719 7),(R Z6230 u75 75),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u71 Z2018 71),(R (R Z7713 u88 88) u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3375,(R Z5196 u100 100)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z6612 u104 104),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2407,Z3677,(R Z5389 u127 127)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5697 u100 100) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1496,(R Z6911 u75 75),Z1496,Z1496⟩,(R u126 Z2806 126),Z4275⟩,⟨⟨(R u71 Z332 71),(R Z5859 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1837,(R (R Z7240 u75 75) u88 88),Z1837,Z1837⟩,(R u121 Z3048 121),(R (R Z4670 u112 112) u127 127)⟩,⟨⟨(R u65 Z856 65),Z6380,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u57 Z2089 57),Z3454,Z5262⟩,⟨⟨(R u7 Z1145 7),(R Z6686 u104 104),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2535 121),Z3735,(R Z5417 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5742 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1584 96),Z6957,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R u120 Z2857 120),Z4384⟩,⟨⟨(R (R Z436 u74 74) u75 75),(R Z5994 u68 68),(R (R Z436 u74 74) u75 75),(R (R Z436 u74 74) u75 75)⟩,⟨Z1922,Z7505,Z1922,Z1922⟩,(R u126 Z3199 126),(R Z4932 u78 78)⟩,⟨⟨(R u84 Z947 84),Z6468,(R u84 Z947 84),(R u84 Z947 84)⟩,Z2189,Z3547,Z5301⟩,⟨⟨Z1235,(R (R (R Z6754 u68 68) u75 75) u92 92),Z1235,Z1235⟩,Z2608,Z3803,(R Z5492 u112 112)⟩⟩,⟨⟨⟨Z194,(R Z5788 u127 127),Z194,Z194⟩,⟨Z1724,(R (R Z6996 u92 92) u104 104),Z1724,Z1724⟩,(R u121 Z2949 121),(R (R Z4510 u100 100) u127 127)⟩,⟨⟨Z615,Z6092,Z615,Z615⟩,⟨(R Z1972 u104 104),Z7615,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3319,(R (R Z5014 u78 78) u112 112)⟩,⟨⟨Z1046,(R Z6530 u88 88),Z1046,Z1046⟩,(R Z2321 u61 61),Z3596,(R (R Z5362 u100 100) u127 127)⟩,⟨⟨(R (R Z1310 u30 30) u58 58),(R (R (R Z6829 u68 68) u88 88) u92 92),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2659,Z3858,(R Z5559 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5672 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z1419 u12 12) u20 20) u32 32),(R Z6895 u74 74),(R (R (R Z1419 u12 12) u20 20) u32 32),(R (R (R Z1419 u12 12) u20 20) u32 32)⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4120 u78 78) u127 127)⟩,⟨⟨(R u7 Z306 7),(R Z5837 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1814 u100 100),(R (R (R Z7132 u74 74) u92 92) u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u57 Z3019 57),(R Z4624 u112 112)⟩,⟨⟨(R u7 Z725 7),Z6248,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u71 Z2023 71),(R (R Z7743 u92 92) u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3386,Z5202⟩,⟨⟨(R Z1123 u88 88),(R Z6634 u104 104),(R Z1123 u88 88),(R Z1123 u88 88)⟩,Z2438,Z3696,(R Z5397 u112 112)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5707 u100 100) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u126 Z1533 126),(R Z6921 u88 88),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u126 Z2815 126),Z4306⟩,⟨⟨(R u7 Z338 7),(R Z5871 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1879,(R Z7265 u75 75),Z1879,Z1879⟩,(R Z3069 u127 127),Z4685⟩,⟨⟨(R u84 Z892 84),(R Z6408 u88 88),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u121 Z2119 121),Z3467,(R Z5270 u112 112)⟩,⟨⟨(R u71 Z1167 71),(R (R Z6713 u68 68) u74 74),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2547 121),Z3741,(R Z5430 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5752 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u1 Z1672 1),(R Z6966 u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u120 Z2905 120),Z4398⟩,⟨⟨(R Z461 u12 12),(R (R Z6010 u68 68) u104 104),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1928,(R (R Z7526 u92 92) u104 104),Z1928,Z1928⟩,(R u126 Z3207 126),(R Z4942 u78 78)⟩,⟨⟨Z969,Z6490,Z969,Z969⟩,(R u108 Z2220 108),Z3566,(R Z5309 u127 127)⟩,⟨⟨(R u121 Z1265 121),(R (R (R Z6759 u68 68) u75 75) u104 104),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2620,Z3809,Z5504⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5795 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1746,(R Z7011 u104 104),Z1746,Z1746⟩,(R u121 Z2953 121),(R Z4527 u112 112)⟩,⟨⟨Z625,(R Z6172 u75 75),Z625,Z625⟩,⟨Z1977,(R (R Z7647 u92 92) u104 104),Z1977,Z1977⟩,Z3326,(R (R Z5029 u78 78) u112 112)⟩,⟨⟨Z1070,(R (R Z6550 u92 92) u104 104),Z1070,Z1070⟩,Z2339,Z3642,Z5367⟩,⟨⟨(R Z1336 u92 92),(R (R Z6840 u68 68) u92 92),(R Z1336 u92 92),(R Z1336 u92 92)⟩,Z2668,Z3866,(R Z5566 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5680 u100 100) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6900 u74 74),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2761,Z4211⟩,⟨⟨(R u7 Z314 7),(R (R Z5842 u112 112) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1819,(R Z7151 u74 74),Z1819,Z1819⟩,(R u57 Z3029 57),(R Z4650 u112 112)⟩,⟨⟨(R u1 Z817 1),Z6268,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2043,(R (R Z7761 u92 92) u104 104),Z2043,Z2043⟩,Z3415,(R Z5215 u112 112)⟩,⟨⟨(R Z1128 u88 88),(R Z6654 u104 104),(R Z1128 u88 88),(R Z1128 u88 88)⟩,(R (R (R Z2452 u79 79) u112 112) u127 127),Z3712,(R (R Z5402 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5723,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u126 Z1544 126),Z6929,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2836,Z4316⟩,⟨⟨Z387,(R (R Z5964 u68 68) u75 75),Z387,Z387⟩,⟨Z1899,(R Z7275 u75 75),Z1899,Z1899⟩,(R (R Z3095 u44 44) u58 58),(R Z4706 u127 127)⟩,⟨⟨(R u84 Z904 84),Z6428,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u121 Z2128 121),Z3505,(R Z5284 u127 127)⟩,⟨⟨(R u71 Z1174 71),(R (R Z6721 u68 68) u92 92),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2576,Z3776,Z5462⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5768 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z1698 65),(R Z6977 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R u120 (R (R Z2929 u88 88) u104 104) 120) u128 128),Z4416⟩,⟨⟨(R Z514 u12 12),(R Z6022 u68 68),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7545,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u64 Z3219 64),(R Z4947 u78 78)⟩,⟨⟨(R (R u84 (R Z1019 u68 68) 84) u88 88),(R Z6508 u88 88),(R (R u84 (R Z1019 u68 68) 84) u88 88),(R (R u84 (R Z1019 u68 68) 84) u88 88)⟩,(R u108 (R u76 Z2278 76) 108),Z3581,(R Z5326 u127 127)⟩,⟨⟨(R u121 Z1274 121),(R (R Z6769 u68 68) u92 92),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2635,Z3830,(R (R Z5525 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5806 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1761 u100 100),(R Z7022 u104 104),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u121 Z2957 121),Z4555⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z6200 u75 75),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u7 Z1987 7),(R Z7668 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3351,(R (R Z5038 u78 78) u112 112)⟩,⟨⟨Z1075,Z6580,Z1075,Z1075⟩,Z2346,Z3649,(R Z5372 u127 127)⟩,⟨⟨Z1347,(R (R Z6845 u68 68) u92 92),Z1347,Z1347⟩,(R u120 Z2693 120),Z3918,(R (R Z5571 u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5691 u100 100) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1484,(R (R Z6906 u75 75) u88 88),Z1484,Z1484⟩,Z2770,(R Z4251 u127 127)⟩,⟨⟨(R u71 Z325 71),(R Z5848 u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1828,(R (R Z7204 u75 75) u88 88),Z1828,Z1828⟩,(R u57 Z3033 57),(R Z4659 u112 112)⟩,⟨⟨(R u65 Z845 65),Z6292,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2054 u56 56),Z7840,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3428,(R Z5247 u100 100)⟩,⟨⟨(R u7 Z1137 7),Z6672,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u57 Z2509 57),Z3718,(R Z5407 u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5736 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1566,Z6952,Z1566,Z1566⟩,(R Z2850 u56 56),(R Z4344 u112 112)⟩,⟨⟨(R u1 Z404 1),(R Z5982 u68 68),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1909,Z7329,Z1909,Z1909⟩,(R u126 (R u121 Z3156 121) 126),(R Z4732 u127 127)⟩,⟨⟨(R Z940 u20 20),Z6446,(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R Z2161 u46 46) u58 58),Z3533,(R Z5294 u112 112)⟩,⟨⟨(R (R Z1205 u20 20) u56 56),(R (R Z6735 u68 68) u74 74),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,(R (R Z2586 u54 54) u58 58),Z3783,(R Z5481 u112 112)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5777,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u65 Z1704 65),(R Z6986 u88 88),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2941 57),(R (R Z4486 u100 100) u112 112)⟩,⟨⟨Z602,Z6040,Z602,Z602⟩,⟨Z1957,Z7605,Z1957,Z1957⟩,(R u64 (R u62 Z3267 62) 64),(R Z4977 u78 78)⟩,⟨⟨Z1028,(R (R Z6516 u88 88) u104 104),Z1028,Z1028⟩,Z2310,Z3591,(R Z5353 u100 100)⟩,⟨⟨(R u121 Z1280 121),(R Z6812 u68 68),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2652,Z3839,Z5540⟩⟩,⟨⟨⟨Z269,(R Z5818 u112 112),Z269,Z269⟩,⟨Z1765,(R Z7029 u104 104),Z1765,Z1765⟩,(R u121 Z2961 121),Z4592⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z6212 u75 75),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u7 Z1995 7),(R (R Z7690 u88 88) u92 92),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3357,(R (R Z5046 u78 78) u127 127)⟩,⟨⟨Z1082,Z6600,Z1082,Z1082⟩,(R u126 Z2391 126),Z3670,Z5380⟩,⟨⟨(R (R Z1388 u75 75) u92 92),(R Z6887 u74 74),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,(R u84 Z2701 84),(R Z4068 u78 78),(R Z5586 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5665 u100 100) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1393 u75 75),(R Z6892 u74 74),(R Z1393 u75 75),(R Z1393 u75 75)⟩,Z2735,(R Z4115 u78 78)⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z5827 u127 127),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1790,(R (R Z7090 u74 74) u104 104),Z1790,Z1790⟩,(R u126 (R u121 Z2996 121) 126),(R Z4619 u127 127)⟩,⟨⟨(R u7 Z720 7),(R Z6232 u75 75),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u71 Z2019 71),(R (R Z7725 u88 88) u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3382,Z5197⟩,⟨⟨Z1108,Z6618,Z1108,Z1108⟩,Z2408,Z3679,(R Z5390 u112 112)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5698 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1497,Z6918,Z1497,Z1497⟩,(R u126 (R u120 Z2809 120) 126),Z4279⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),(R Z5862 u127 127),(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨(R Z1839 u44 44),(R (R (R Z7243 u75 75) u88 88) u104 104),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u121 Z3058 121),(R (R Z4671 u112 112) u127 127)⟩,⟨⟨Z864,(R Z6382 u104 104),Z864,Z864⟩,(R u57 Z2095 57),Z3455,Z5263⟩,⟨⟨(R u7 Z1146 7),(R Z6688 u104 104),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2538 121),Z3737,Z5423⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5745,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1605 u79 79) u127 127),Z6958,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,(R u120 Z2858 120),Z4388⟩,⟨⟨Z447,(R Z5998 u68 68),Z447,Z447⟩,⟨Z1923,Z7510,Z1923,Z1923⟩,(R u126 Z3204 126),(R Z4935 u78 78)⟩,⟨⟨(R u84 Z948 84),Z6472,(R u84 Z948 84),(R u84 Z948 84)⟩,Z2207,Z3550,(R Z5302 u127 127)⟩,⟨⟨(R u57 Z1239 57),(R (R Z6756 u68 68) u75 75),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2611,Z3805,(R (R Z5493 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5789 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1726,(R Z6998 u92 92),Z1726,Z1726⟩,(R u121 Z2950 121),(R (R Z4511 u100 100) u127 127)⟩,⟨⟨Z618,(R Z6124 u74 74),Z618,Z618⟩,⟨(R Z1974 u104 104),(R Z7624 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3321,(R (R Z5020 u78 78) u127 127)⟩,⟨⟨Z1047,(R Z6538 u92 92),Z1047,Z1047⟩,Z2325,Z3608,Z5363⟩,⟨⟨(R (R Z1311 u30 30) u58 58),(R (R Z6831 u68 68) u88 88),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2660,Z3859,Z5561⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5673 u100 100) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z1420 u12 12) u20 20) u32 32),(R (R Z6896 u74 74) u104 104),(R (R (R Z1420 u12 12) u20 20) u32 32),(R (R (R Z1420 u12 12) u20 20) u32 32)⟩,(R (R Z2744 u54 54) u61 61),Z4191⟩,⟨⟨(R u7 Z308 7),(R Z5838 u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1815 u100 100),(R Z7137 u74 74),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u57 Z3020 57),Z4631⟩,⟨⟨(R Z728 u16 16),(R Z6252 u88 88),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨(R Z2024 u104 104),(R (R Z7749 u92 92) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3388,Z5203⟩,⟨⟨(R Z1124 u88 88),(R Z6636 u104 104),(R Z1124 u88 88),(R Z1124 u88 88)⟩,(R (R Z2449 u79 79) u112 112),Z3707,(R Z5398 u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5710 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u126 Z1535 126),(R Z6922 u92 92),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u126 Z2816 126),Z4308⟩,⟨⟨(R u7 Z340 7),(R Z5954 u68 68),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1893,(R Z7266 u75 75),Z1893,Z1893⟩,Z3071,Z4687⟩,⟨⟨(R u84 Z901 84),Z6416,(R u84 Z901 84),(R u84 Z901 84)⟩,(R u121 Z2121 121),Z3498,(R Z5276 u127 127)⟩,⟨⟨(R u71 Z1169 71),(R (R Z6714 u68 68) u75 75),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2550 121),Z3756,(R Z5443 u100 100)⟩⟩,⟨⟨⟨Z88,Z5759,Z88,Z88⟩,⟨(R u65 Z1689 65),Z6974,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R u120 (R Z2925 u104 104) 120) u128 128),Z4404⟩,⟨⟨(R Z462 u12 12),(R (R Z6012 u68 68) u104 104),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1937,Z7539,Z1937,Z1937⟩,(R u126 Z3208 126),(R Z4943 u78 78)⟩,⟨⟨(R u84 Z1000 84),Z6492,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R Z2241 u75 75),Z3568,(R Z5312 u127 127)⟩,⟨⟨(R u121 Z1268 121),(R (R Z6761 u68 68) u75 75),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2623,Z3818,(R Z5505 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5800 u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1756,Z7013,Z1756,Z1756⟩,(R u121 Z2954 121),Z4531⟩,⟨⟨Z644,(R Z6180 u75 75),Z644,Z644⟩,⟨(R u7 Z1981 7),Z7660,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3328,(R (R Z5035 u78 78) u127 127)⟩,⟨⟨Z1072,(R Z6560 u92 92),Z1072,Z1072⟩,Z2342,Z3644,Z5368⟩,⟨⟨(R (R Z1337 u74 74) u92 92),(R (R Z6841 u68 68) u92 92),(R (R Z1337 u74 74) u92 92),(R (R Z1337 u74 74) u92 92)⟩,Z2669,Z3868,(R Z5567 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5685 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6903 u75 75),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2764,Z4220⟩,⟨⟨(R u7 Z315 7),(R Z5843 u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1822,(R Z7175 u75 75),Z1822,Z1822⟩,(R u57 Z3030 57),(R Z4651 u112 112)⟩,⟨⟨(R u1 Z823 1),Z6272,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2048,(R Z7767 u92 92),Z2048,Z2048⟩,Z3422,Z5220⟩,⟨⟨Z1129,(R Z6656 u104 104),Z1129,Z1129⟩,(R (R Z2453 u79 79) u127 127),Z3713,Z5403⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5732 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1553,Z6930,Z1553,Z1553⟩,Z2842,Z4340⟩,⟨⟨(R u1 Z389 1),(R Z5968 u68 68),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1900,(R (R Z7278 u75 75) u104 104),Z1900,Z1900⟩,(R u108 Z3105 108),(R Z4707 u127 127)⟩,⟨⟨(R u84 Z905 84),(R Z6430 u104 104),(R u84 Z905 84),(R u84 Z905 84)⟩,Z2136,Z3519,(R Z5285 u112 112)⟩,⟨⟨(R u71 Z1175 71),(R Z6725 u68 68),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2581 u54 54) u58 58),Z3778,(R Z5463 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5770 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z1700 65),Z6979,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R u120 (R (R Z2930 u88 88) u104 104) 120) u128 128),(R Z4419 u127 127)⟩,⟨⟨(R Z515 u12 12),(R Z6026 u68 68),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7590 u92 92),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u64 Z3221 64),(R Z4950 u78 78)⟩,⟨⟨(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u92 92),(R Z6510 u88 88),(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u92 92),(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u92 92)⟩,(R u108 (R u76 Z2284 76) 108),Z3585,(R Z5333 u112 112)⟩,⟨⟨(R u121 Z1276 121),(R (R Z6808 u68 68) u92 92),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2645,Z3833,(R Z5530 u100 100)⟩⟩,⟨⟨⟨Z247,(R Z5810 u127 127),Z247,Z247⟩,⟨(R Z1762 u100 100),Z7024,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u121 Z2958 121),Z4556⟩,⟨⟨(R Z651 u79 79),(R Z6202 u75 75),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u7 Z1990 7),(R Z7680 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3352,(R (R Z5040 u78 78) u112 112)⟩,⟨⟨Z1076,(R Z6582 u104 104),Z1076,Z1076⟩,Z2347,Z3651,(R Z5375 u112 112)⟩,⟨⟨Z1349,(R (R Z6846 u68 68) u92 92),Z1349,Z1349⟩,Z2694,(R Z3927 u100 100),Z5575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5692 u100 100) u112 112) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1485,(R (R Z6907 u75 75) u92 92),Z1485,Z1485⟩,Z2771,Z4260⟩,⟨⟨(R u71 Z326 71),(R (R Z5849 u112 112) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1830,(R Z7219 u75 75),Z1830,Z1830⟩,(R u57 Z3034 57),(R Z4666 u112 112)⟩,⟨⟨(R u65 Z847 65),Z6352,(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z2055 u56 56),Z3430,(R Z5252 u100 100)⟩,⟨⟨(R u7 Z1139 7),(R Z6678 u104 104),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u57 Z2512 57),Z3719,Z5408⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5737 u112 112) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1578 u32 32),Z6953,(R Z1578 u32 32),(R Z1578 u32 32)⟩,(R u120 Z2852 120),(R Z4366 u127 127)⟩,⟨⟨(R u1 Z405 1),(R (R Z5986 u68 68) u88 88),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1914,(R (R Z7357 u92 92) u104 104),Z1914,Z1914⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z4925 u78 78) u100 100)⟩,⟨⟨(R Z942 u20 20),Z6448,(R Z942 u20 20),(R Z942 u20 20)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3534,(R Z5296 u112 112)⟩,⟨⟨(R (R Z1206 u32 32) u56 56),(R (R (R Z6738 u68 68) u74 74) u92 92),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,Z2598,Z3784,(R Z5487 u127 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5778 u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1706,(R Z6989 u88 88),Z1706,Z1706⟩,(R u57 Z2946 57),(R (R Z4487 u100 100) u112 112)⟩,⟨⟨Z605,Z6068,Z605,Z605⟩,⟨Z1959,(R Z7607 u104 104),Z1959,Z1959⟩,(R u64 (R u62 Z3276 62) 64),(R (R (R Z5001 u78 78) u100 100) u127 127)⟩,⟨⟨Z1032,(R Z6524 u88 88),Z1032,Z1032⟩,(R (R Z2316 u46 46) u61 61),Z3593,(R Z5357 u100 100)⟩,⟨⟨Z1282,(R (R Z6813 u68 68) u104 104),Z1282,Z1282⟩,Z2655,Z3840,(R Z5541 u127 127)⟩⟩,⟨⟨⟨Z270,(R Z5819 u112 112),Z270,Z270⟩,⟨Z1770,(R (R Z7040 u74 74) u75 75),Z1770,Z1770⟩,(R u121 Z2962 121),(R Z4594 u112 112)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z6214 u75 75) u104 104),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u7 Z1996 7),(R (R (R Z7692 u88 88) u92 92) u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3359,(R Z5052 u78 78)⟩,⟨⟨Z1088,Z6602,Z1088,Z1088⟩,Z2401,Z3671,(R Z5381 u127 127)⟩,⟨⟨(R Z1389 u92 92),(R Z6888 u74 74),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u120 Z2703 120),(R Z4087 u78 78),(R (R Z5656 u100 100) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5670 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1398,(R Z6893 u74 74),Z1398,Z1398⟩,Z2738,(R Z4116 u78 78)⟩,⟨⟨(R u7 Z302 7),(R Z5831 u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1791,(R Z7092 u74 74),Z1791,Z1791⟩,(R u126 (R u121 Z2997 121) 126),(R Z4620 u127 127)⟩,⟨⟨(R u7 Z722 7),Z6240,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u71 Z2021 71),(R Z7738 u92 92),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3384,Z5198⟩,⟨⟨Z1119,Z6620,Z1119,Z1119⟩,Z2412,Z3689,Z5392⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5701 u100 100) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1498,Z6919,Z1498,Z1498⟩,(R u126 (R u120 Z2812 120) 126),Z4291⟩,⟨⟨(R u7 Z335 7),(R Z5865 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1844 u44 44),(R (R (R Z7252 u75 75) u92 92) u104 104),(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u121 Z3059 121),(R (R Z4672 u112 112) u127 127)⟩,⟨⟨Z882,Z6392,Z882,Z882⟩,(R u121 Z2115 121),Z3456,Z5266⟩,⟨⟨(R u7 Z1148 7),Z6708,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2541 121),Z3738,(R Z5424 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5748,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u96 (R (R Z1654 u88 88) u92 92) 96) u128 128),Z6963,(R (R u96 (R (R Z1654 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u92 92) 96) u128 128)⟩,Z2863,Z4392⟩,⟨⟨Z458,(R Z6002 u68 68),Z458,Z458⟩,⟨Z1924,(R Z7515 u88 88),Z1924,Z1924⟩,(R u126 Z3205 126),(R (R Z4936 u78 78) u127 127)⟩,⟨⟨(R u84 Z950 84),(R Z6476 u104 104),(R u84 Z950 84),(R u84 Z950 84)⟩,(R Z2210 u44 44),Z3551,(R Z5306 u127 127)⟩,⟨⟨(R u57 Z1242 57),(R (R Z6757 u68 68) u75 75),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2613,Z3806,Z5497⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5792,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1729,Z7003,Z1729,Z1729⟩,(R u121 Z2951 121),Z4519⟩,⟨⟨Z620,(R Z6138 u74 74),Z620,Z620⟩,⟨Z1975,(R Z7636 u88 88),Z1975,Z1975⟩,Z3322,(R Z5027 u78 78)⟩,⟨⟨Z1051,(R Z6542 u92 92),Z1051,Z1051⟩,Z2330,Z3613,Z5364⟩,⟨⟨(R (R Z1313 u30 30) u58 58),(R (R Z6832 u68 68) u88 88),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2665,Z3861,Z5562⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5678 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1447,(R Z6898 u74 74),Z1447,Z1447⟩,(R Z2745 u61 61),Z4200⟩,⟨⟨(R u7 Z309 7),(R Z5839 u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1816 u100 100),(R Z7145 u74 74),(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u57 Z3021 57),(R Z4647 u127 127)⟩,⟨⟨Z811,Z6260,Z811,Z811⟩,⟨Z2035,(R Z7751 u92 92),Z2035,Z2035⟩,Z3390,Z5206⟩,⟨⟨(R Z1125 u88 88),Z6644,(R Z1125 u88 88),(R Z1125 u88 88)⟩,(R (R (R Z2450 u79 79) u112 112) u127 127),Z3708,(R Z5399 u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5715,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z6925,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,(R u126 Z2818 126),(R Z4310 u127 127)⟩,⟨⟨(R u7 Z341 7),(R (R Z5958 u68 68) u74 74),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1894,(R (R Z7267 u75 75) u104 104),Z1894,Z1894⟩,(R u64 Z3078 64),Z4688⟩,⟨⟨(R u84 Z902 84),Z6418,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u121 Z2123 121),Z3501,(R Z5278 u112 112)⟩,⟨⟨(R u71 Z1171 71),(R Z6718 u68 68),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2551 121),Z3763,(R Z5452 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5760 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z1692 65),Z6975,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R u120 (R Z2926 u88 88) 120) u128 128),Z4408⟩,⟨⟨(R Z464 u12 12),(R Z6018 u68 68),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7541 u104 104),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u126 Z3209 126),(R (R Z4945 u78 78) u112 112)⟩,⟨⟨(R (R (R u84 (R Z1017 u68 68) 84) u88 88) u92 92),(R Z6500 u88 88),(R (R (R u84 (R Z1017 u68 68) 84) u88 88) u92 92),(R (R (R u84 (R Z1017 u68 68) 84) u88 88) u92 92)⟩,(R u108 Z2271 108),Z3569,(R Z5320 u112 112)⟩,⟨⟨(R u121 Z1270 121),(R Z6766 u68 68),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2632,Z3823,(R Z5508 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5801 u112 112) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1759 u100 100),Z7015,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u121 Z2955 121),Z4539⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z6188 u75 75),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u7 Z1984 7),(R Z7662 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3331,(R (R Z5036 u78 78) u112 112)⟩,⟨⟨Z1073,Z6572,Z1073,Z1073⟩,Z2344,Z3645,Z5369⟩,⟨⟨(R (R Z1340 u74 74) u92 92),(R (R Z6842 u68 68) u92 92),(R (R Z1340 u74 74) u92 92),(R (R Z1340 u74 74) u92 92)⟩,Z2674,Z3875,(R Z5568 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5686 u100 100) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6904 u75 75),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2766,Z4239⟩,⟨⟨(R u7 Z316 7),(R Z5845 u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1824,(R Z7185 u75 75),Z1824,Z1824⟩,(R u57 Z3031 57),(R Z4654 u112 112)⟩,⟨⟨(R u65 Z840 65),(R Z6276 u104 104),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2052,Z7815,Z2052,Z2052⟩,Z3425,(R Z5221 u127 127)⟩,⟨⟨(R u7 Z1132 7),Z6662,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u64 Z2462 64),Z3715,Z5404⟩⟩,⟨⟨⟨Z35,(R Z5733 u112 112),Z35,Z35⟩,⟨Z1564,Z6931,Z1564,Z1564⟩,(R Z2848 u56 56),(R Z4342 u112 112)⟩,⟨⟨(R u1 Z392 1),(R Z5974 u68 68),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1903,Z7308,Z1903,Z1903⟩,(R (R Z3119 u92 92) u128 128),(R Z4730 u127 127)⟩,⟨⟨Z915,(R Z6432 u104 104),Z915,Z915⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3527,(R Z5291 u127 127)⟩,⟨⟨(R (R Z1203 u20 20) u32 32),(R Z6728 u68 68),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,(R (R Z2582 u54 54) u58 58),Z3780,(R Z5474 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5772 u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z1701 65),Z6980,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z2939 57),(R Z4420 u127 127)⟩,⟨⟨Z519,(R Z6030 u74 74),Z519,Z519⟩,⟨Z1955,(R (R Z7592 u92 92) u104 104),Z1955,Z1955⟩,Z3231,(R (R Z4951 u78 78) u127 127)⟩,⟨⟨(R (R (R u84 (R Z1022 u68 68) 84) u88 88) u92 92),(R Z6512 u88 88),(R (R (R u84 (R Z1022 u68 68) 84) u88 88) u92 92),(R (R (R u84 (R Z1022 u68 68) 84) u88 88) u92 92)⟩,(R (R u108 (R Z2289 u100 100) 108) u112 112),Z3586,Z5338⟩,⟨⟨(R u121 Z1277 121),(R Z6810 u68 68),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2646,Z3835,Z5532⟩⟩,⟨⟨⟨Z267,(R Z5816 u127 127),Z267,Z267⟩,⟨Z1763,Z7025,Z1763,Z1763⟩,(R u121 Z2959 121),Z4584⟩,⟨⟨Z657,(R Z6206 u75 75),Z657,Z657⟩,⟨(R u7 Z1992 7),Z7685,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3353,(R (R (R Z5041 u78 78) u112 112) u127 127)⟩,⟨⟨Z1077,(R Z6584 u104 104),Z1077,Z1077⟩,(R u126 Z2380 126),Z3654,Z5376⟩,⟨⟨Z1358,(R (R Z6884 u74 74) u75 75),Z1358,Z1358⟩,(R u120 Z2697 120),Z3931,Z5579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5694 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1487,(R Z6909 u75 75),Z1487,Z1487⟩,(R u126 (R u120 Z2800 120) 126),(R Z4267 u100 100)⟩,⟨⟨(R u71 Z328 71),(R (R Z5852 u112 112) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1831,(R (R Z7222 u75 75) u104 104),Z1831,Z1831⟩,(R u121 Z3046 121),(R Z4667 u112 112)⟩,⟨⟨(R u65 Z849 65),(R Z6360 u88 88),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2083,Z3441,(R (R Z5257 u100 100) u127 127)⟩,⟨⟨(R u7 Z1141 7),(R Z6680 u104 104),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u57 Z2515 57),Z3722,(R Z5411 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5739,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1580 96),(R Z6954 u104 104),(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R u120 Z2854 120),(R Z4368 u127 127)⟩,⟨⟨(R u65 Z430 65),(R (R Z5990 u68 68) u92 92),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1920,(R Z7359 u92 92),Z1920,Z1920⟩,(R u126 Z3197 126),(R (R Z4930 u78 78) u112 112)⟩,⟨⟨Z943,(R Z6452 u88 88),Z943,Z943⟩,(R u108 Z2173 108),Z3545,(R (R Z5297 u112 112) u127 127)⟩,⟨⟨(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R Z6748 u68 68) u75 75),(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,Z2602,Z3786,(R Z5488 u112 112)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5784,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1712,(R Z6990 u88 88),Z1712,Z1712⟩,(R u57 Z2947 57),(R Z4491 u100 100)⟩,⟨⟨Z609,Z6080,Z609,Z609⟩,⟨Z1968,Z7609,Z1968,Z1968⟩,Z3317,(R (R Z5005 u78 78) u112 112)⟩,⟨⟨Z1038,(R Z6526 u88 88),Z1038,Z1038⟩,(R (R Z2318 u46 46) u61 61),Z3594,(R Z5359 u100 100)⟩,⟨⟨Z1288,(R Z6815 u68 68),Z1288,Z1288⟩,Z2657,Z3841,Z5551⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),(R Z5821 u112 112),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1773,(R (R Z7041 u74 74) u75 75),Z1773,Z1773⟩,(R u121 Z2963 121),(R Z4595 u112 112)⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z6216 u75 75) u104 104),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u7 Z1997 7),(R Z7705 u88 88),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3372,(R (R Z5053 u78 78) u127 127)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z6604,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2402,Z3674,(R Z5383 u112 112)⟩,⟨⟨(R (R Z1390 u75 75) u92 92),(R Z6889 u74 74),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,(R u120 (R u84 Z2705 84) 120),(R Z4088 u78 78),(R Z5658 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17520 ok17520)
