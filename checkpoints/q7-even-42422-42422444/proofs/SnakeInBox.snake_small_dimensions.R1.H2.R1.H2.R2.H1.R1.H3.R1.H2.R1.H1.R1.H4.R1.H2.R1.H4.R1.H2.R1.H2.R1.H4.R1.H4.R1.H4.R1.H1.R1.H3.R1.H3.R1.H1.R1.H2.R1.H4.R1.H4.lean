import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s30122 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981886982677020730) (lf 90117) (lf 90117)) (node (lf 3557072901) (lf 137997836746760) (lf 3557072901) (lf 3557072901)) (node (lf 117661570236610) (lf 8781316788803793485836) (lf 117661570236610) (lf 117661570236610)) (node (lf 15906480301) (lf 1071964470836396100) (lf 15906480301) (lf 15906480301))) (node (node (lf 42334217805837) (lf 16107536428) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351104630041640972) (lf 137999044706330) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1695947) (lf 7453367392674450538516) (lf 1695947) (lf 1695947)) (lf 2007277)) (node (node (lf 12013723795) (lf 1035951071812173878) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 1103492972131467326) (lf 12550824099) (lf 12550824099)) (node (lf 1558295504352788506) (lf 7453313352777456877594) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3408169)) (node (node (lf 120407060603027) (lf 16644882534) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107373) (lf 6493992579054663139336) (lf 12685107373) (lf 12685107373)) (node (lf 15369789605) (lf 8781559997477323096102) (lf 15369789605) (lf 15369789605)) (lf 3227993))) (node (node (node (lf 1597579) (lf 2031627) (lf 1597579) (lf 1597579)) (node (lf 6912663591) (lf 1103489670241091596) (lf 6912663591) (lf 6912663591)) (node (lf 50033081294923) (lf 7010510422517748121612) (lf 50033081294923) (lf 50033081294923)) (lf 1076488969238724782)) (node (node (lf 7527046286980976582794) (lf 1080963978207084596) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709976289488486540) (lf 134701180977188) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839151171) (lf 6493992586751244533782) (lf 5839151171) (lf 5839151171)) (lf 3260675)) (node (node (lf 14295408787) (lf 8043699252721969889338) (lf 14295408787) (lf 14295408787)) (node (lf 9002857884217955877012) (lf 1130534361910591562) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832853149) (lf 7453232293481722200100) (lf 14832853149) (lf 14832853149)) (lf 3424565)) (node (node (lf 10537361549) (lf 1117010369022967884) (lf 10537361549) (lf 10537361549)) (node (lf 105015844126878) (lf 7231889363602151653384) (lf 105015844126878) (lf 105015844126878)) (node (lf 1892519) (lf 909820588586516522) (lf 1892519) (lf 1892519)) (lf 3457381))) (node (node (node (lf 9463472261) (lf 1080963976596471836) (lf 9463472261) (lf 9463472261)) (node (lf 3825606693) (lf 1103489670777962516) (lf 3825606693) (lf 3825606693)) (node (lf 129207314768067) (lf 855760900383555596) (lf 129207314768067) (lf 129207314768067)) (lf 2056419)) (node (node (lf 1302667) (lf 1117004869854134324) (lf 1302667) (lf 1302667)) (node (lf 12819243183) (lf 134701315194918) (lf 12819243183) (lf 12819243183)) (node (lf 46734814781461) (lf 8781415873493153955862) (lf 46734814781461) (lf 46734814781461)) (lf 3293453)) (node (node (lf 10256777044238822162438) (lf 15034056780) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015642742935) (lf 8781280757807751200776) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245099727) (lf 855774095059959844) (lf 122610245099727) (lf 122610245099727)) (lf 3244351)) (node (node (lf 1564831) (lf 136354476015706) (lf 1564831) (lf 1564831)) (node (lf 46734412161093) (lf 8191183105831576469512) (lf 46734412161093) (lf 46734412161093)) (node (lf 16712081609) (lf 1071953475720118320) (lf 16712081609) (lf 16712081609)) (lf 3342703))) (node (node (node (lf 13490004101) (lf 98967589650476) (lf 13490004101) (lf 13490004101)) (node (lf 102815948431523) (lf 134700241453078) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886871693) (lf 6493992585651732906004) (lf 130305886871693) (lf 130305886871693)) (lf 7986798647)) (node (node (lf 11879456909) (lf 15033876534) (lf 11879456909) (lf 11879456909)) (node (lf 131953275027628) (lf 1103492971191943216) (lf 131953275027628) (lf 131953275027628)) (node (lf 122609976631447) (lf 6272631660065350516762) (lf 122609976631447) (lf 122609976631447)) (lf 3293463)) (node (node (lf 12416376969) (lf 16644751446) (lf 12416376969) (lf 12416376969)) (node (lf 34638576050203) (lf 6272568599774962565128) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772459235) (lf 7010591501604692099110) (lf 15772459235) (lf 15772459235)) (lf 3457357)) (node (node (lf 2885984291) (lf 1130493675550572552) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 1071931485487497224) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407411765419) (lf 999900278654894136) (lf 131407411765419) (lf 131407411765419)) (lf 3539327)))) (node (node (node (node (lf 548871) (lf 14227767303) (lf 548871) (lf 548871)) (node (lf 125905692565667) (lf 1103512759717183496) (lf 125905692565667) (lf 125905692565667)) (node (lf 126458200178882) (lf 6493929530858903093260) (lf 126458200178882) (lf 126458200178882)) (lf 7449960527)) (node (node (lf 81000834017453136196747268) (lf 8634058105779951190060) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 95119232770189) (lf 1103473179177041956) (lf 95119232770189) (lf 95119232770189)) (node (lf 1958095) (lf 8781559987581718446100) (lf 1958095) (lf 1958095)) (lf 1941693)) (node (node (lf 7748434236364146507923) (lf 1080992565644050486) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 1130525565012131902) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733439179) (lf 855768597501820954) (lf 121510733439179) (lf 121510733439179)) (lf 3195179)) (node (node (lf 8043492070650799079562) (lf 7822338331533634011208) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12684992669) (lf 738665111585325064) (lf 12684992669) (lf 12684992669)) (node (lf 9003074083391570215076) (lf 6789194546121779052586) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440987))) (node (node (node (lf 873787397950750852) (lf 136353670062164) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 127005875364007) (lf 137998105182220) (lf 127005875364007) (lf 127005875364007)) (node (lf 99739700883462732043010058) (lf 747674509863337996) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 811059)) (node (node (lf 253969) (lf 109963242962996) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 1130534359360454692) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 6272640665065582018582) (lf 14698586323) (lf 14698586323)) (lf 3350935)) (node (node (lf 12147990677) (lf 1080992565912485946) (lf 12147990677) (lf 12147990677)) (node (lf 34638441930775) (lf 138004682096720) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832804045) (lf 765702102512386084) (lf 14832804045) (lf 14832804045)) (lf 3359031)) (node (node (lf 12684861581) (lf 1117019165116121164) (lf 12684861581) (lf 12684861581)) (node (lf 5033730115) (lf 6789194527430081380360) (lf 5033730115) (lf 5033730115)) (node (lf 16577847527) (lf 828759094365454384) (lf 16577847527) (lf 16577847527)) (lf 3408231))) (node (node (node (lf 10000375941) (lf 119857237147676) (lf 10000375941) (lf 10000375941)) (node (lf 1333096279248781348) (lf 1130525562193559572) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 8634058123378647646346) (lf 8781559983183671934988) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1859763)) (node (node (lf 1695903) (lf 1080990366486544436) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 1130504672948715562) (lf 16040452267) (lf 16040452267)) (node (lf 1531270608053633044) (lf 7453313350578433622038) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3244303)) (node (node (lf 14429642899) (lf 119860995244116) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651925142) (lf 6124985639985762959368) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008928926708973726) (lf 8781559996377811468324) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3178821)) (node (node (lf 14966579355) (lf 1053967672163516516) (lf 14966579355) (lf 14966579355)) (node (lf 97926090784102505085681668) (lf 855758701897170952) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136355549855944) (lf 855785090176237624) (lf 136355549855944) (lf 136355549855944)) (lf 3424627))) (node (node (node (lf 106507) (lf 100067101294636) (lf 106507) (lf 106507)) (node (lf 129205167055019) (lf 1103472078994309146) (lf 129205167055019) (lf 129205167055019)) (node (lf 990904631520952460) (lf 6789149498030877360148) (lf 990904631520952460) (lf 990904631520952460)) (lf 16712130743)) (node (node (lf 1204243) (lf 16107618358) (lf 1204243) (lf 1204243)) (node (lf 131953275011216) (lf 1130525564072607792) (lf 131953275011216) (lf 131953275011216)) (node (lf 135804653068439) (lf 6494001596149522546714) (lf 135804653068439) (lf 135804653068439)) (lf 3244315)) (node (node (lf 1515657) (lf 16107913306) (lf 1515657) (lf 1515657)) (node (lf 1414162721943142426) (lf 675614716265152520) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007363) (lf 828753596807315494) (lf 15504007363) (lf 15504007363)) (lf 3211601)) (node (node (lf 12013838499) (lf 1130496974085505032) (lf 12013838499) (lf 12013838499)) (node (lf 7822338331541218279556) (lf 5682263784414951669772) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9224444023324234301610) (lf 882809986475393086) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 136349911965724)))) (node (node (node (node (lf 548899) (lf 1835019) (lf 548899) (lf 548899)) (node (lf 125905692565637) (lf 1130485979237498892) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166948361) (lf 6051225687487578062860) (lf 48933166948361) (lf 48933166948361)) (lf 132507192090855)) (node (node (lf 112711552868493) (lf 1117018063456993324) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577765) (lf 1103478676735262756) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396576851988690042896) (lf 6493947550754970746902) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 909375)) (node (node (lf 46731190509573) (lf 117660227125306) (lf 46731190509573) (lf 46731190509573)) (node (lf 1387139475112755220) (lf 134703328395332) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 122610245001371) (lf 882790194729222170) (lf 122610245001371) (lf 122610245001371)) (lf 3326251)) (node (node (lf 1286173) (lf 8634058121173113978952) (lf 1286173) (lf 1286173)) (node (lf 4228341791) (lf 7010510420318724866056) (lf 4228341791) (lf 4228341791)) (node (lf 13208400242012121219110) (lf 7453313361573549899818) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3244383))) (node (node (node (lf 2483101701) (lf 131956696973323) (lf 2483101701) (lf 2483101701)) (node (lf 126456052433063) (lf 1130485979774369812) (lf 126456052433063) (lf 126456052433063)) (node (lf 113813212455107) (lf 7010555458514021908492) (lf 113813212455107) (lf 113813212455107)) (lf 2056437)) (node (node (lf 385055) (lf 119858847760436) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 1103483074916057126) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 7453232285785140805654) (lf 14430134467) (lf 14430134467)) (lf 3178761)) (node (node (lf 14295670933) (lf 119860189937736) (lf 14295670933) (lf 14295670933)) (node (lf 65424633159703) (lf 5460866824533992112136) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909938767) (lf 792723699739787300) (lf 52232909938767) (lf 52232909938767)) (lf 3522871)) (node (node (lf 2080595991) (lf 136354475966548) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 792708306576998408) (lf 14161584323) (lf 14161584323)) (node (lf 16711999717) (lf 882802289357127728) (lf 16711999717) (lf 16711999717)) (lf 3359083))) (node (node (node (lf 13221666949) (lf 128653330300956) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 1130494776001740822) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 7453160227091591118868) (lf 44535388921869) (lf 44535388921869)) (lf 2007269)) (node (node (lf 1140957193) (lf 8043618185729653817398) (lf 1140957193) (lf 1140957193)) (node (lf 8781505959783715651750) (lf 1130514568553513002) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098999269653364884) (lf 7453340372176197894166) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3178773)) (node (node (lf 118209782145171) (lf 16107864148) (lf 118209782145171) (lf 118209782145171)) (node (lf 1515577) (lf 7231790284410349322248) (lf 1515577) (lf 1515577)) (node (lf 15101321437) (lf 765703201487142950) (lf 15101321437) (lf 15101321437)) (lf 3457353)) (node (node (lf 1302685) (lf 1117021365884239974) (lf 1302685) (lf 1302685)) (node (lf 117111747289283) (lf 8191237149027105013768) (lf 117111747289283) (lf 117111747289283)) (node (lf 61030076604459) (lf 882806687403638840) (lf 61030076604459) (lf 61030076604459)) (lf 3449251))) (node (node (node (lf 1155211) (lf 8633913990591875072044) (lf 1155211) (lf 1155211)) (node (lf 8633913991695816810634) (lf 1130500273828397082) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1062970472097415308) (lf 765693306419363860) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16712130745)) (node (node (lf 5570224147) (lf 1080980471015964726) (lf 5570224147) (lf 5570224147)) (node (lf 3959873587) (lf 1103489673193881656) (lf 3959873587) (lf 3959873587)) (node (lf 1549287205854937160) (lf 747682205907861530) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3440925)) (node (node (lf 50029725442067) (lf 15705309290) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015911276699) (lf 6272586614173472079880) (lf 105015911276699) (lf 105015911276699)) (node (lf 8634112179769926238370) (lf 7453340380972290916390) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391829)) (node (node (lf 15235080355) (lf 1130504670667014152) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172896167501956) (lf 6493920523659648335884) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15906726117) (lf 104459510874174) (lf 15906726117) (lf 15906726117)) (lf 12080734260)))) (node (node (node (node (lf 1335429) (lf 15704342535) (lf 1335429) (lf 1335429)) (node (lf 1026915284114751620) (lf 1130496974353940492) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490495625) (lf 7453178237092054122508) (lf 13490495625) (lf 13490495625)) (lf 1080995317913796814)) (node (node (lf 112711552966797) (lf 136355549380652) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739076749) (lf 1130507971080994852) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 8191048005539336503318) (lf 5839167571) (lf 5839167571)) (lf 3195139)) (node (node (lf 10182981046450943836164) (lf 126456320278586) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103915996881045) (lf 134703731048522) (lf 103915996881045) (lf 103915996881045)) (node (lf 9224362949183415074970) (lf 8781559990880253329434) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3522861)) (node (node (lf 156132597514252) (lf 1117018065336041544) (lf 156132597514252) (lf 156132597514252)) (node (lf 105015911309471) (lf 747672310840082440) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504007335) (lf 8781505956480817807402) (lf 15504007335) (lf 15504007335)) (lf 3309923))) (node (node (node (lf 4630618117) (lf 98966515908636) (lf 4630618117) (lf 4630618117)) (node (lf 2617548809) (lf 1130494775867523092) (lf 2617548809) (lf 2617548809)) (node (lf 129206375243971) (lf 7231952416195958210572) (lf 129206375243971) (lf 129206375243971)) (lf 2056439)) (node (node (lf 1187979) (lf 128654940913716) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 1103492970520854566) (lf 7449468967) (lf 7449468967)) (node (lf 8043744303020015894674) (lf 8781397859094644441110) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3326217)) (node (node (lf 7822230220957683957892) (lf 128656283091016) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015777091751) (lf 6493884492663606050824) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025195735) (lf 7453313358275015016484) (lf 123710025195735) (lf 123710025195735)) (lf 3473723)) (node (node (lf 6375596055) (lf 1117012568717344854) (lf 6375596055) (lf 6375596055)) (node (lf 1859779) (lf 7231952413996934955016) (lf 1859779) (lf 1859779)) (node (lf 16711999689) (lf 8191264192615101841456) (lf 16711999689) (lf 16711999689)) (lf 3506539))) (node (node (node (lf 319495) (lf 1117002669220233244) (lf 319495) (lf 319495)) (node (lf 90068884532267570048622602) (lf 1130507970141470742) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1495239061920055308) (lf 7010456383720266088468) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 974951)) (node (node (lf 5435957257) (lf 112162400469046) (lf 5435957257) (lf 5435957257)) (node (lf 1369121227842879504) (lf 1130534359763107882) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1761367) (lf 882787995705966614) (lf 1761367) (lf 1761367)) (lf 3162391)) (node (node (lf 10134659209) (lf 125358687682646) (lf 10134659209) (lf 10134659209)) (node (lf 16711622839) (lf 8781316786604770230280) (lf 16711622839) (lf 16711622839)) (node (lf 7181475939) (lf 7453277330577507614758) (lf 7181475939) (lf 7181475939)) (lf 3260747)) (node (node (lf 15100780689) (lf 1130485978969063432) (lf 15100780689) (lf 15100780689)) (node (lf 125907840344261) (lf 8191264170624869285896) (lf 125907840344261) (lf 125907840344261)) (node (lf 1630361895557480490) (lf 909828285167910968) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3359103))) (node (node (node (lf 1155085) (lf 119858310889516) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 1103489671180615706) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 828743700665794580) (lf 7449747535) (lf 7449747535)) (lf 2056379)) (node (node (lf 10403094675) (lf 1117010367546572854) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 138001057972280) (lf 12148170899) (lf 12148170899)) (node (lf 1794139) (lf 7453277323980437848090) (lf 1794139) (lf 1794139)) (lf 3211559)) (node (node (lf 85232590831888008332066826) (lf 128658162139236) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9224227824150619963546) (lf 7453178234893030866952) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1603336999258325028) (lf 882796792335859750) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539285)) (node (node (lf 1351717) (lf 1130511267736879112) (lf 1351717) (lf 1351717)) (node (lf 15503909065) (lf 7453151215494289850380) (lf 15503909065) (lf 15503909065)) (node (lf 16175177933) (lf 107758045757508) (lf 16175177933) (lf 16175177933)) (lf 12214255627))))) (node (node (node (node (node (lf 155653) (lf 1053944576715079738) (lf 155653) (lf 155653)) (node (lf 6778429477) (lf 134699301928968) (lf 6778429477) (lf 6778429477)) (node (lf 126457663258818) (lf 6051207673089068548108) (lf 126457663258818) (lf 126457663258818)) (node (lf 8855504637150434525356) (lf 122052099637328) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 80999653353768227677749252) (lf 16644407340) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351106279510409228) (lf 137999044771866) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966972619) (lf 882786896194338836) (lf 14966972619) (lf 14966972619)) (lf 2007261)) (node (node (lf 14161207443) (lf 131956429209654) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 1130514569895690302) (lf 12550824083) (lf 12550824083)) (node (lf 12765570287405265141786) (lf 828746999200677914) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3457321)) (node (node (lf 120409073885339) (lf 16108044394) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107357) (lf 6789140484234552836104) (lf 12685107357) (lf 12685107357)) (node (lf 125909316706469) (lf 91265371340838) (lf 125909316706469) (lf 125909316706469)) (lf 3277145))) (node (node (node (lf 1335443) (lf 2031755) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 1103492968776024076) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 7231871351402665394188) (lf 58829979623499) (lf 58829979623499)) (lf 16175194289)) (node (node (lf 7527046286980775231620) (lf 1116992775226048564) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709974640019669132) (lf 1103503965503078436) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107586627) (lf 6789140491931134230550) (lf 6107586627) (lf 6107586627)) (lf 3285391)) (node (node (lf 99516339626131) (lf 8486484160886587736122) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424645268) (lf 16442392656) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101305045) (lf 747687704002871332) (lf 15101305045) (lf 15101305045)) (lf 3473717)) (node (node (lf 86322065875085) (lf 1117012568046256204) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015575691422) (lf 7453250292487068925960) (lf 105015575691422) (lf 105015575691422)) (node (lf 16040911075) (lf 7010591507102250238000) (lf 16040911075) (lf 16040911075)) (lf 3506533))) (node (node (node (lf 10000343173) (lf 102265050841116) (lf 10000343173) (lf 10000343173)) (node (lf 3288637449) (lf 1103492969312894996) (lf 3288637449) (lf 3288637449)) (node (lf 8043708269824413548682) (lf 855760900920426508) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2056403)) (node (node (lf 1433739) (lf 1026943872423198772) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 1130525563401519142) (lf 16040468655) (lf 16040468655)) (node (lf 48933972254741) (lf 7453277321781414592534) (lf 48933972254741) (lf 48933972254741)) (lf 3326221)) (node (node (lf 10256777044239291965446) (lf 125358016593996) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135802505322663) (lf 5534689829625983565832) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245099679) (lf 7453367401470543560740) (lf 122610245099679) (lf 122610245099679)) (lf 3309887)) (node (node (lf 1826975) (lf 1117018066544001114) (lf 1826975) (lf 1826975)) (node (lf 55530505183301) (lf 8781478916191355863048) (lf 55530505183301) (lf 55530505183301)) (node (lf 136355549855972) (lf 7231979461982978293816) (lf 136355549855972) (lf 136355549855972)) (lf 3482023))) (node (node (node (lf 13490069641) (lf 7379508371979579588652) (lf 13490069641) (lf 13490069641)) (node (lf 129204227498147) (lf 137998776336406) (lf 129204227498147) (lf 129204227498147)) (node (lf 121509793800333) (lf 7453223277486374420500) (lf 121509793800333) (lf 121509793800333)) (lf 7986667575)) (node (node (lf 1187977) (lf 125356540198966) (lf 1187977) (lf 1187977)) (node (lf 1080961229026328720) (lf 1130514568956166192) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134423) (lf 6493992588950267789338) (lf 14430134423) (lf 14430134423)) (lf 3326231)) (node (node (lf 1220745) (lf 15034171482) (lf 1220745) (lf 1220745)) (node (lf 32439015923739) (lf 6493929528659879837704) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369789635) (lf 7231952430489609371686) (lf 15369789635) (lf 15369789635)) (lf 3490125)) (node (node (lf 2886000675) (lf 1103473177297993736) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311429) (lf 999873890375893000) (lf 125907840311429) (lf 125907840311429)) (node (lf 129207851638955) (lf 1071957873766563896) (lf 129207851638955) (lf 129207851638955)) (lf 10469212167)))) (node (node (node (node (lf 155659) (lf 14227767307) (lf 155659) (lf 155659)) (node (lf 125906229436579) (lf 1130534357481406472) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 7231799293808627335180) (lf 1646665) (lf 1646665)) (lf 7449927759)) (node (node (lf 95117487743109) (lf 1026943871886327852) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739125925) (lf 1130494776941264932) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040845519) (lf 81369766690836) (lf 16040845519) (lf 16040845519)) (lf 1810621)) (node (node (lf 1220629) (lf 109963645616186) (lf 1220629) (lf 1220629)) (node (lf 1387139475112869924) (lf 1130534361105285182) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 121510733373595) (lf 8191210137324945391642) (lf 121510733373595) (lf 121510733373595)) (lf 3244331)) (node (node (lf 8043618172539944263818) (lf 1008918480139419720) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 851282596235411612) (lf 6272640657369000624136) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 1892455) (lf 7010555475006696325162) (lf 1892455) (lf 1892455)) (lf 3473755))) (node (node (node (lf 1089541) (lf 136353804279894) (lf 1089541) (lf 1089541)) (node (lf 100067236438178) (lf 1103503963892465676) (lf 100067236438178) (lf 100067236438178)) (node (lf 99740291179273090748661770) (lf 7010528436916257636364) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 679987)) (node (node (lf 385041) (lf 112162266251316) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 1130496976098770982) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 6494001593950499291158) (lf 14295916739) (lf 14295916739)) (lf 3449251)) (node (node (lf 14295474325) (lf 112163608428616) (lf 14295474325) (lf 14295474325)) (node (lf 31339772698647) (lf 138003608223832) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832803997) (lf 6789194542823244169252) (lf 14832803997) (lf 14832803997)) (lf 3408183)) (node (node (lf 14832345229) (lf 1117021364139409484) (lf 14832345229) (lf 14832345229)) (node (lf 6644392003) (lf 7010555456314998652936) (lf 6644392003) (lf 6644392003)) (node (lf 16040911015) (lf 8781478938181588418608) (lf 16040911015) (lf 16040911015)) (lf 3424615))) (node (node (node (lf 11074117765) (lf 15033663516) (lf 11074117765) (lf 11074117765)) (node (lf 1333096278577676296) (lf 1130534358286712852) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 8634058124478159274122) (lf 6124994653782087483412) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1728691)) (node (node (lf 1695919) (lf 1117021362528796724) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 1130507971483648042) (lf 12819226791) (lf 12819226791)) (node (lf 1531272257522401300) (lf 828744800177422358) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3260687)) (node (node (lf 12282224791) (lf 15034122324) (lf 12282224791) (lf 12282224791)) (node (lf 9076626847213796245654) (lf 6272559592575707807752) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008928926708908190) (lf 6494019617145101828134) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3195205)) (node (node (lf 12819095703) (lf 136354744500324) (lf 12819095703) (lf 12819095703)) (node (lf 97926681079912863791333380) (lf 7453367386077380771848) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136355549839560) (lf 8191210153817619808312) (lf 136355549839560) (lf 136355549839560)) (lf 3506547))) (node (node (node (lf 221195) (lf 102266124582956) (lf 221195) (lf 221195)) (node (lf 129205167022243) (lf 1130493676758532122) (lf 129205167022243) (lf 129205167022243)) (node (lf 1062962225558880396) (lf 7453232284685629177876) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16577781975)) (node (node (lf 1543675923) (lf 16644489270) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 1130534360165761072) (lf 1466419) (lf 1466419)) (node (lf 16577650839) (lf 6789149501329412243482) (lf 16577650839) (lf 16577650839)) (lf 3277083)) (node (node (lf 101165137297544) (lf 16644784218) (lf 101165137297544) (lf 101165137297544)) (node (lf 105016045559987) (lf 8781325793804024987656) (lf 105016045559987) (lf 105016045559987)) (node (lf 15504007331) (lf 8191183122324250886182) (lf 15504007331) (lf 15504007331)) (lf 3244369)) (node (node (lf 15235063971) (lf 1103478674856214536) (lf 15235063971) (lf 15235063971)) (node (lf 8412634141899923931268) (lf 6051198665889813790732) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9224435015574619766954) (lf 909831583702794302) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 11543085067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15301640203) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 1130488178260787212) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933703852041) (lf 6125012663782550487052) (lf 48933703852041) (lf 48933703852041)) (lf 132507192090831)) (node (node (lf 95118293049477) (lf 1117019162968637484) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915728511117) (lf 1130500274499485732) (lf 103915728511117) (lf 103915728511117)) (node (lf 1513254010252525584) (lf 7010456384819777716246) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 7449862207)) (node (node (lf 46732801187861) (lf 119859250413626) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740197) (lf 134703328460868) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956933029675210) (lf 909811792493494298) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3440941)) (node (node (lf 15944730714125) (lf 1117012567777820744) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228309023) (lf 7231871349203642138632) (lf 4228309023) (lf 4228309023)) (node (lf 1612353544697692198) (lf 828755795293700138) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 136354743804004) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652258) (lf 1130488178797658132) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120410416455883) (lf 7453277316283856453644) (lf 120410416455883) (lf 120410416455883)) (lf 2007267)) (node (node (lf 647199) (lf 15033860148) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 1130504672680280102) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 747680006884605974) (lf 14430134419) (lf 14430134419)) (lf 3211529)) (node (node (lf 99516339626117) (lf 15034024008) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855654) (lf 5534653800828964536328) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6376087639) (lf 792723700276658212) (lf 6376087639) (lf 6376087639)) (lf 3359035)) (node (node (lf 4228112411) (lf 1117018066141347924) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 792708307113869320) (lf 15235326147) (lf 15235326147)) (node (lf 15504023753) (lf 882802289893998640) (lf 15504023753) (lf 15504023753)) (lf 3391851))) (node (node (node (lf 13221798021) (lf 16107405340) (lf 13221798021) (lf 13221798021)) (node (lf 58827831877675) (lf 1130496975025029142) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 675621313334919188) (lf 42336231399437) (lf 42336231399437)) (lf 2007253)) (node (node (lf 3288473613) (lf 1008908583326662710) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 134701583564842) (lf 1450033) (lf 1450033)) (node (lf 1098995421161226388) (lf 855766398478565398) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3195157)) (node (node (lf 118209782210711) (lf 16644735060) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655861) (lf 7453151213295266594824) (lf 3825655861) (lf 3825655861)) (node (lf 15101313244) (lf 765703202024013862) (lf 15101313244) (lf 15101313244)) (lf 3162443)) (node (node (lf 15100797085) (lf 1130480481410842632) (lf 15100797085) (lf 15100797085)) (node (lf 125907840311491) (lf 8781532959386884407304) (lf 125907840311491) (lf 125907840311491)) (node (lf 58830516477995) (lf 882806687940509752) (lf 58830516477995) (lf 58830516477995)) (lf 3187075))) (node (node (node (lf 1269899) (lf 109962706092076) (lf 1269899) (lf 1269899)) (node (lf 8633913990596238000266) (lf 1103483074110750746) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1695823) (lf 7453277320681902964756) (lf 1695823) (lf 1695823)) (lf 136905708437688)) (node (node (lf 3422773267) (lf 1117009268034928694) (lf 3422773267) (lf 3422773267)) (node (lf 12282405043) (lf 1103492971728814136) (lf 12282405043) (lf 12282405043)) (node (lf 189121973370964) (lf 747682206444732442) (lf 189121973370964) (lf 189121973370964)) (lf 3473693)) (node (node (lf 50031738724379) (lf 1966304) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911211163) (lf 6493947543058389352456) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876069) (lf 855775194571587622) (lf 1876069) (lf 1876069)) (lf 3424597)) (node (node (lf 12013887651) (lf 1103486371437723656) (lf 12013887651) (lf 12013887651)) (node (lf 14430052547) (lf 6789068428839538032652) (lf 14430052547) (lf 14430052547)) (node (lf 15906726093) (lf 1071961172301512766) (lf 15906726093) (lf 15906726093)) (lf 136351522578484)))) (node (node (node (node (lf 1597573) (lf 15704342539) (lf 1597573) (lf 1597573)) (node (lf 1026919682161262724) (lf 1130500272888872972) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1646729) (lf 7010501415318493364236) (lf 1646729) (lf 1646729)) (lf 1080995317913796782)) (node (node (lf 6346382602072256233604) (lf 6863008549512073887796) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 6936768500368374268044) (lf 1103489671851704356) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107603027) (lf 8781343815899115896854) (lf 6107603027) (lf 6107603027)) (lf 3219847)) (node (node (lf 10182981059645083369476) (lf 128655343566906) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9002857885867424759972) (lf 138002265931850) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101305051) (lf 6494001601647080685604) (lf 15101305051) (lf 15101305051)) (lf 3309873)) (node (node (lf 1279038238836817932) (lf 1117019164847685704) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 860289795624386718) (lf 8781397851398063046664) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1958119) (lf 7453367404769078444074) (lf 1958119) (lf 1958119)) (lf 3375461))) (node (node (node (lf 2483200005) (lf 6863008536317934354460) (lf 2483200005) (lf 2483200005)) (node (lf 3825606695) (lf 1130496974890811412) (lf 3825606695) (lf 3825606695)) (node (lf 129207314784459) (lf 7453313345080875483148) (lf 129207314784459) (lf 129207314784459)) (lf 2023651)) (node (node (lf 1302673) (lf 16107601972) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 1130514568285077542) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 6494019608349008805910) (lf 1744981) (lf 1744981)) (lf 3178765)) (node (node (lf 1237015) (lf 16107765832) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 7231754255613330292744) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025195727) (lf 828752496758816804) (lf 123710025195727) (lf 123710025195727)) (lf 3506491)) (node (node (lf 6375858207) (lf 131956429471830) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 7453313342881852227592) (lf 14161633475) (lf 14161633475)) (node (lf 16712081637) (lf 8781560002974881234992) (lf 16712081637) (lf 16712081637)) (lf 3539307))) (node (node (node (lf 1122313) (lf 1117004868243521564) (lf 1122313) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 1103492969447112726) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793849541) (lf 7453178241490100633620) (lf 121509793849541) (lf 121509793849541)) (lf 974935)) (node (node (lf 5436219409) (lf 116560447045686) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849709) (lf 1130504673351368752) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232775720983) (lf 909809593470238742) (lf 52232775720983) (lf 52232775720983)) (lf 3211543)) (node (node (lf 12416376981) (lf 126458199326806) (lf 12416376981) (lf 12416376981)) (node (lf 16711622837) (lf 5682272789415183171592) (lf 16711622837) (lf 16711622837)) (node (lf 7181492323) (lf 792724799251415078) (lf 7181492323) (lf 7181492323)) (lf 3293515)) (node (node (lf 1843345) (lf 1103466580228128776) (lf 1843345) (lf 1843345)) (node (lf 125908377215173) (lf 8781559980984648679432) (lf 125908377215173) (lf 125908377215173)) (node (lf 13355938164155175485482) (lf 8191264197013148352568) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3383707))) (node (node (node (lf 24740152582149) (lf 15033794604) (lf 24740152582149) (lf 24740152582149)) (node (lf 26941055131661) (lf 1103492969715548186) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 7453340371076686266388) (lf 6375989323) (lf 6375989323)) (lf 2056429)) (node (node (lf 12013707411) (lf 8634058111277509328950) (lf 12013707411) (lf 12013707411)) (node (lf 12550856883) (lf 134702523154488) (lf 12550856883) (lf 12550856883)) (node (lf 52232909840411) (lf 792718202181648410) (lf 52232909840411) (lf 52232909840411)) (lf 3227943)) (node (node (lf 85232590957989897477251082) (lf 16107995236) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9224218816401005428890) (lf 693629114774667272) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1603336999258325028) (lf 909818389563260966) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359063)) (node (node (lf 3557072931) (lf 1103492968507588616) (lf 3557072931) (lf 3557072931)) (node (lf 14430101699) (lf 666609716033650700) (lf 14430101699) (lf 14430101699)) (node (lf 16175177901) (lf 999906875724660804) (lf 16175177901) (lf 16175177901)) (lf 136351656796214))))) (node (node (node (node (node (lf 286725) (lf 136351925231674) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 137997836812296) (lf 55528894341157) (lf 55528894341157)) (node (lf 126458200129730) (lf 6124994649384040972300) (lf 126458200129730) (lf 126458200129730)) (node (lf 1957999) (lf 130849266401360) (lf 1957999) (lf 1957999))) (node (node (lf 81000833945388945089052676) (lf 1008918478260371500) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 1130525562596212762) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 909808493958610964) (lf 16040714443) (lf 16040714443)) (lf 2007229)) (node (node (lf 12013756563) (lf 1117018064128081974) (lf 12013756563) (lf 12013756563)) (node (lf 6863008549520194945170) (lf 138001460625470) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122610379350219) (lf 7453340374375221149722) (lf 122610379350219) (lf 122610379350219)) (lf 3522857)) (node (node (lf 120409073868947) (lf 16644915306) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685058221) (lf 7231862342004387381256) (lf 12685058221) (lf 12685058221)) (node (lf 15906676901) (lf 1071947978161913894) (lf 15906676901) (lf 15906676901)) (lf 3342681))) (node (node (node (lf 1597587) (lf 136352864755784) (lf 1597587) (lf 1597587)) (node (lf 100617059360931) (lf 1130514566540247052) (lf 100617059360931) (lf 100617059360931)) (node (lf 58829979639883) (lf 7453232280287582666764) (lf 58829979639883) (lf 58829979639883)) (lf 132507124990128)) (node (node (lf 139275) (lf 102266661453876) (lf 139275) (lf 139275)) (node (lf 8707709976289488437388) (lf 1130525563267301412) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107586579) (lf 7010501420816051503126) (lf 6107586579) (lf 6107586579)) (lf 3293443)) (node (node (lf 117110136283283) (lf 8634058113476532584506) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 138003608223824) (lf 1499191) (lf 1499191)) (node (lf 15101305037) (lf 7010528450110397169700) (lf 15101305037) (lf 15101305037)) (lf 3506485)) (node (node (lf 121506572230805) (lf 131956429389900) (lf 121506572230805) (lf 121506572230805)) (node (lf 860289795624386718) (lf 765686708812726280) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 131407143526567) (lf 7453313364872084783152) (lf 131407143526567) (lf 131407143526567)) (lf 3539301))) (node (node (node (lf 11074084997) (lf 116558702215196) (lf 11074084997) (lf 11074084997)) (node (lf 3825508361) (lf 1130514567077117972) (lf 3825508361) (lf 3825508361)) (node (lf 8634004080183119200394) (lf 882782498684698636) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2056371)) (node (node (lf 1695883) (lf 136354475704372) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 1130534359494672422) (lf 11745452199) (lf 11745452199)) (node (lf 1531272257522516036) (lf 792716003158392854) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3162383)) (node (node (lf 84023517546408279781031942) (lf 128656551526476) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 5682263782215928414216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008928926708973774) (lf 909817290051633188) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3350935)) (node (node (lf 10671579287) (lf 1117019166055645274) (lf 10671579287) (lf 10671579287)) (node (lf 55531042054213) (lf 7231979435594699227144) (lf 55531042054213) (lf 55531042054213)) (node (lf 131956832239816) (lf 7453340390867895566392) (lf 131956832239816) (lf 131956832239816)) (lf 3359091))) (node (node (node (lf 109960827576452) (lf 1008905284120641580) (lf 109960827576452) (lf 109960827576452)) (node (lf 129205167038635) (lf 1130525562327777302) (lf 129205167038635) (lf 129205167038635)) (node (lf 130305886822541) (lf 738671708118220820) (lf 130305886822541) (lf 130305886822541)) (lf 16712130791)) (node (node (lf 11879456905) (lf 126456051843126) (lf 11879456905) (lf 11879456905)) (node (lf 1080961229026328720) (lf 134701986218032) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16577716439) (lf 7453223280784909303834) (lf 16577716439) (lf 16577716439)) (lf 3162395)) (node (node (lf 1515669) (lf 125358956118106) (lf 1515669) (lf 1515669)) (node (lf 1414164371814629418) (lf 7231799291609604079624) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15369789603) (lf 7453313359374526644262) (lf 15369789603) (lf 15369789603)) (lf 3539277)) (node (node (lf 11208532131) (lf 1130494775062216712) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182341) (lf 1071931485487562760) (lf 125908377182341) (lf 125908377182341)) (node (lf 9224444023324234498250) (lf 1071957873766629432) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 10469212171)))) (node (node (node (node (lf 286739) (lf 14362001419) (lf 286739) (lf 286739)) (node (lf 99517413499013) (lf 1103463281961631756) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852101) (lf 7453160222693544607756) (lf 48933703852101) (lf 48933703852101)) (lf 7449927727)) (node (node (lf 112709673787525) (lf 1035951071141085228) (lf 112709673787525) (lf 112709673787525)) (node (lf 103915728511141) (lf 1103475378200330276) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535523156041) (lf 1071938082557263892) (lf 44535523156041) (lf 44535523156041)) (lf 1126034063100707004)) (node (node (lf 46732801122323) (lf 112162668904506) (lf 46732801122323) (lf 46732801122323)) (node (lf 1387139475112869908) (lf 1103492972534120516) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122610245066955) (lf 8781505947684724785178) (lf 122610245066955) (lf 122610245066955)) (lf 3260715)) (node (node (lf 8043618171440365453450) (lf 1117004871196311624) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564735) (lf 6494001586253917896712) (lf 1564735) (lf 1564735)) (node (lf 61029808365607) (lf 7453277332776530870314) (lf 61029808365607) (lf 61029808365607)) (lf 3490139))) (node (node (node (lf 872488965) (lf 1053962168901124186) (lf 872488965) (lf 872488965)) (node (lf 126455515504802) (lf 1130525561656688652) (lf 126455515504802) (lf 126455515504802)) (node (lf 99740291233317385855918090) (lf 7453250294686092181516) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1666396739890462770)) (node (node (lf 647185) (lf 116560312827956) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 1103478676869480486) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 6789149499130388987926) (lf 14295916691) (lf 14295916691)) (lf 3547567)) (node (node (lf 12147925125) (lf 116561655005256) (lf 12147925125) (lf 12147925125)) (node (lf 30239992635415) (lf 138004682096728) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832738461) (lf 7010555471708161441828) (lf 14832738461) (lf 14832738461)) (lf 3424567)) (node (node (lf 8117414155484147122316) (lf 1117010369559838804) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1614019) (lf 7231916385199915925512) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 7453340386469849055280) (lf 16577781927) (lf 16577781927)) (lf 3457383))) (node (node (node (lf 13221601413) (lf 125354795368476) (lf 13221601413) (lf 13221601413)) (node (lf 1333096279248781320) (lf 1130488178931875862) (lf 1333096279248781320) (lf 1333096279248781320)) (node (lf 1679437) (lf 6272568606372032331796) (lf 1679437) (lf 1679437)) (lf 9224480056518695862450)) (node (node (lf 927837191354318986) (lf 102266795671606) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 16040452263) (lf 1103489672254357546) (lf 16040452263) (lf 16040452263)) (node (lf 121510330671253) (lf 828744800714293270) (lf 121510330671253) (lf 121510330671253)) (lf 3293455)) (node (node (lf 14429708439) (lf 125358553464916) (lf 14429708439) (lf 14429708439)) (node (lf 9076653869361651826838) (lf 6493920521460625080328) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008928926440472734) (lf 6789167522324991524902) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3227973)) (node (node (lf 14966579351) (lf 1080990369707769956) (lf 14966579351) (lf 14966579351)) (node (lf 97926681115943860034904068) (lf 882780299124572168) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1925227) (lf 8781505964177399201848) (lf 1925227) (lf 1925227)) (lf 3539315))) (node (node (node (lf 352267) (lf 7527109346167288709164) (lf 352267) (lf 352267)) (node (lf 6862972516324592599178) (lf 1130494776270176282) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062970472097464460) (lf 747678907372978196) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16577781943)) (node (node (lf 1812111379) (lf 8043699250522946633782) (lf 1812111379) (lf 1812111379)) (node (lf 3691421747) (lf 1103486374658949176) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553951382) (lf 7010510430214329516058) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3293467)) (node (node (lf 1269787) (lf 15302656100) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 6051225685288554807304) (lf 103916399648923) (lf 103916399648923)) (node (lf 15772442819) (lf 8781478932684030279718) (lf 15772442819) (lf 15772442819)) (lf 3342673)) (node (node (lf 11476983971) (lf 1130500272620437512) (lf 11476983971) (lf 11476983971)) (node (lf 8412670170696942895236) (lf 6124985642184786214924) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9224444022773874507946) (lf 909831584239665214) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 136350985707564)))) (node (node (node (node (lf 1138821) (lf 15301959780) (lf 1138821) (lf 1138821)) (node (lf 810742502000967812) (lf 1103472078054785036) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1477229061188648968) (lf 6272586616372495335436) (lf 1477229061188648968) (lf 1477229061188648968)) (lf 132507192090799)) (node (node (lf 112710479093893) (lf 1080992564972961836) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577741) (lf 1103483074781839396) (lf 130304007577741) (lf 130304007577741)) (node (lf 1513254010252492816) (lf 7453178242589612261398) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 1720439936224313406)) (node (node (lf 46732801122309) (lf 15033909306) (lf 46732801122309) (lf 46732801122309)) (node (lf 103915996995749) (lf 1103512763743715396) (lf 103915996995749) (lf 103915996995749)) (node (lf 9224371956933029675162) (lf 909811793030365210) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3457325)) (node (node (lf 1279038238836817932) (lf 1053965471529648200) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11732412989545260630046) (lf 7453232278088559411208) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1612353545167495206) (lf 7453340383171314171946) (lf 1612353545167495206) (lf 1612353545167495206)) (lf 3342687))) (node (node (node (lf 1409392645) (lf 131957099675659) (lf 1409392645) (lf 1409392645)) (node (lf 3288653861) (lf 1103472078591655956) (lf 3288653861) (lf 3288653861)) (node (lf 129206509478091) (lf 792710505600253964) (lf 129206509478091) (lf 129206509478091)) (lf 2007251)) (node (node (lf 647215) (lf 125356405981236) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 1130507971215212582) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 747680007421476886) (lf 14698569923) (lf 14698569923)) (lf 3227913)) (node (node (lf 117110136348821) (lf 125357748158536) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015777091763) (lf 5682227753418909384712) (lf 105015777091763) (lf 105015777091763)) (node (lf 6376087583) (lf 7010591500505180471332) (lf 6376087583) (lf 6376087583)) (lf 3391803)) (node (node (lf 6375596059) (lf 1117019165652992084) (lf 6375596059) (lf 6375596059)) (node (lf 1663171) (lf 8781442887394336833544) (lf 1663171) (lf 1663171)) (node (lf 16712081639) (lf 909823887121399856) (lf 16712081639) (lf 16712081639)) (lf 3441003))) (node (node (node (lf 73735) (lf 16644276252) (lf 73735) (lf 73735)) (node (lf 90067113590792198824411146) (lf 1130500273559961622) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 675621313871790100) (lf 44535388872717) (lf 44535388872717)) (lf 2007221)) (node (node (lf 5435957261) (lf 8633913996089433210934) (lf 5435957261) (lf 5435957261)) (node (lf 3288719405) (lf 138000118448170) (lf 3288719405) (lf 3288719405)) (node (lf 9003002017000365523092) (lf 8191210135125922136086) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227925)) (node (node (lf 963870386419851410) (lf 119861129461846) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12416639157) (lf 666607517010395144) (lf 12416639157) (lf 12416639157)) (node (lf 1859683) (lf 6789194543922755797030) (lf 1859683) (lf 1859683)) (lf 3195211)) (node (node (lf 1843359) (lf 1103463281693196296) (lf 1843359) (lf 1843359)) (node (lf 125908377182403) (lf 909801896888844296) (lf 125908377182403) (lf 125908377182403)) (node (lf 1630363545429098570) (lf 8191237175415384080440) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3219847))) (node (node (node (lf 1400971) (lf 116559775957036) (lf 1400971) (lf 1400971)) (node (lf 8633913991695749628042) (lf 1130504671874973722) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465227) (lf 792714903646765076) (lf 5436465227) (lf 5436465227)) (lf 2056427)) (node (node (lf 5570256915) (lf 1008923976489680950) (lf 5570256915) (lf 5570256915)) (node (lf 12550840499) (lf 1130514569493037112) (lf 12550840499) (lf 12550840499)) (node (lf 189121973370952) (lf 7453250302382673575962) (lf 189121973370952) (lf 189121973370952)) (lf 3490077)) (node (node (lf 50031738740763) (lf 2031840) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227824150620029098) (lf 7010456377123196321800) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 195719848542276) (lf 8191210143922015158310) (lf 195719848542276) (lf 195719848542276)) (lf 3473749)) (node (node (lf 15235113123) (lf 1130507969201946632) (lf 15235113123) (lf 15235113123)) (node (lf 14430101705) (lf 7010429357724455305228) (lf 14430101705) (lf 14430101705)) (node (lf 15906726061) (lf 909834882237677636) (lf 15906726061) (lf 15906726061)) (lf 837769590141796359)))) (node (node (node (node (lf 1204363) (lf 15704612970) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 1103483073171226636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490495625) (lf 738667310608580620) (lf 13490495625) (lf 13490495625)) (lf 1080995317913600174)) (node (node (lf 7526974222789667537028) (lf 100067638165556) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488486564) (lf 1103492970386636836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5704933443) (lf 6125057705276382412822) (lf 5704933443) (lf 5704933443)) (lf 3227907)) (node (node (lf 10537312403) (lf 16107651130) (lf 10537312403) (lf 10537312403)) (node (lf 9002857885867424759956) (lf 138002265997386) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832853205) (lf 6789149506826970382372) (lf 14832853205) (lf 14832853205)) (lf 3375413)) (node (node (lf 156132597465100) (lf 1117021363870974024) (lf 156132597465100) (lf 156132597465100)) (node (lf 105015844192430) (lf 6494019600652427411464) (lf 105015844192430) (lf 105015844192430)) (node (lf 16040911015) (lf 882798990822244394) (lf 16040911015) (lf 16040911015)) (lf 3391845))) (node (node (node (lf 4630683653) (lf 100066027552796) (lf 4630683653) (lf 4630683653)) (node (lf 3288653833) (lf 1103478675661520916) (lf 3288653833) (lf 3288653833)) (node (lf 120410416439491) (lf 828739302619283468) (lf 120410416439491) (lf 120410416439491)) (lf 2023635)) (node (node (lf 1433745) (lf 16644472884) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 134701315129382) (lf 11879702699) (lf 11879702699)) (node (lf 48933972369477) (lf 7453250300183650320406) (lf 48933972369477) (lf 48933972369477)) (lf 3195149)) (node (node (lf 10256632915856606773254) (lf 16644636744) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802505339063) (lf 7453115184498247565320) (lf 135802505339063) (lf 135802505339063)) (node (lf 123710025162959) (lf 828752497295687716) (lf 123710025162959) (lf 123710025162959)) (lf 3522875)) (node (node (lf 1302683) (lf 136354475982934) (lf 1302683) (lf 1302683)) (node (lf 15235375299) (lf 828737103596027912) (lf 15235375299) (lf 15235375299)) (node (lf 16175112393) (lf 96762929479728) (lf 16175112393) (lf 16175112393)) (lf 3285391))) (node (node (node (lf 4899086345) (lf 1008922875233206300) (lf 4899086345) (lf 4899086345)) (node (lf 102816082665643) (lf 1130514567211335702) (lf 102816082665643) (lf 102816082665643)) (node (lf 112713566560397) (lf 693635712381304852) (lf 112713566560397) (lf 112713566560397)) (lf 974903)) (node (node (lf 9731940489) (lf 117659958689846) (lf 9731940489) (lf 9731940489)) (node (lf 132503030833297) (lf 1130507971886301232) (lf 132503030833297) (lf 132503030833297)) (node (lf 12618104422856315822162) (lf 909809594007109654) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3227927)) (node (node (lf 1237129) (lf 128657222615126) (lf 1237129) (lf 1237129)) (node (lf 136351858475188) (lf 6051207670890045292552) (lf 136351858475188) (lf 136351858475188)) (node (lf 106993846205060452603936802) (lf 792724799788285990) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3342667)) (node (node (lf 123155906789520) (lf 1130488177992351752) (lf 123155906789520) (lf 123155906789520)) (node (lf 117111478853765) (lf 74772696924168) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407411962059) (lf 8781560007372927746104) (lf 131407411962059) (lf 131407411962059)) (lf 3408255))) (node (node (node (lf 42334217707533) (lf 125355869110316) (lf 42334217707533) (lf 42334217707533)) (node (lf 24741897609229) (lf 1130514567479771162) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 855765298430066708) (lf 7449731147) (lf 7449731147)) (lf 2056413)) (node (node (lf 14161191059) (lf 1117012566569861174) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 1130534360702631992) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224275530) (lf 792718202718519322) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260711)) (node (node (lf 85232590957989897410068490) (lf 16644866148) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9224227823600260169882) (lf 8781343808202534502408) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 195719848296484) (lf 909818390100131878) (lf 195719848296484) (lf 195719848296484)) (lf 3473751)) (node (node (lf 3557138469) (lf 1130514566271811592) (lf 3557138469) (lf 3557138469)) (node (lf 15503909059) (lf 666609716570521612) (lf 15503909059) (lf 15503909059)) (node (lf 15906676941) (lf 1071964470836330564) (lf 15906676941) (lf 15906676941)) (lf 12482723851))))) (node (node (node (node (node (lf 548869) (lf 13690830859) (lf 548869) (lf 548869)) (node (lf 99517413499043) (lf 1130525561388253192) (lf 99517413499043) (lf 99517413499043)) (node (lf 126458200178888) (lf 6272568601973985820684) (lf 126458200178888) (lf 126458200178888)) (lf 7449960551)) (node (node (lf 81000834017446539126980612) (lf 1117004869317263404) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 1130534358689366042) (lf 97318390292621) (lf 97318390292621)) (node (lf 1827023) (lf 909808494495481876) (lf 1827023) (lf 1827023)) (lf 1941725)) (node (node (lf 14161240211) (lf 1080990366620762166) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 134702925807678) (lf 1482805) (lf 1482805)) (node (lf 122610379350171) (lf 855768596964950042) (lf 122610379350171) (lf 122610379350171)) (lf 3162411)) (node (node (lf 6862900449933387776138) (lf 2031856) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685058205) (lf 7453223270889304653832) (lf 12685058205) (lf 12685058205)) (node (lf 15369543845) (lf 1071947978161979430) (lf 15369543845) (lf 15369543845)) (lf 3359067))) (node (node (node (lf 1597603) (lf 136353133191244) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 134699570298892) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979607107) (lf 747674509326467084) (lf 58829979607107) (lf 58829979607107)) (lf 811091)) (node (node (lf 139271) (lf 8633913994989921583156) (lf 139271) (lf 139271)) (node (lf 1433647) (lf 1103512761596231716) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 7453223278585886048278) (lf 14430150867) (lf 14430150867)) (lf 3318163)) (node (node (lf 10537312389) (lf 1080983769819332666) (lf 10537312389) (lf 10537312389)) (node (lf 34638441930791) (lf 134706147213392) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101304989) (lf 7453250307880231714852) (lf 15101304989) (lf 15101304989)) (lf 3522869)) (node (node (lf 10537312397) (lf 1117018065604477004) (lf 10537312397) (lf 10537312397)) (node (lf 1597507) (lf 765686709349597192) (lf 1597507) (lf 1597507)) (node (lf 15504007335) (lf 828759093828583472) (lf 15504007335) (lf 15504007335)) (lf 3359079))) (node (node (node (lf 13221568645) (lf 117658213859356) (lf 13221568645) (lf 13221568645)) (node (lf 3825606665) (lf 134700107169812) (lf 3825606665) (lf 3825606665)) (node (lf 8634058124478226456714) (lf 909804095912099852) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1859795)) (node (node (lf 1433759) (lf 1117018063993864244) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 1130500274902138922) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257522515988) (lf 792716003695263766) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3211535)) (node (node (lf 12282159251) (lf 16644669516) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 6051198663690790535176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8265145767599913156766) (lf 8191264186018032074788) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3547567)) (node (node (lf 12819095707) (lf 1080992568059969626) (lf 12819095707) (lf 12819095707)) (node (lf 55531042086981) (lf 7453340364479616499720) (lf 55531042086981) (lf 55531042086981)) (node (lf 136354878750920) (lf 855785089639366712) (lf 136354878750920) (lf 136354878750920)) (lf 3391859))) (node (node (node (lf 1138699) (lf 1116991675177533484) (lf 1138699) (lf 1138699)) (node (lf 129204361715875) (lf 1130534358420930582) (lf 129204361715875) (lf 129204361715875)) (node (lf 1062970472097464516) (lf 6494001592850987663380) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16712130775)) (node (node (lf 1450129) (lf 128655075131446) (lf 1450129) (lf 1450129)) (node (lf 131953275027600) (lf 138000521101360) (lf 131953275027600) (lf 131953275027600)) (node (lf 14967038103) (lf 738675007189975066) (lf 14967038103) (lf 14967038103)) (lf 3195163)) (node (node (lf 12416360585) (lf 126458467762266) (lf 12416360585) (lf 12416360585)) (node (lf 1414164371814629402) (lf 7453160220494521352200) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15772475619) (lf 828753596270444582) (lf 15772475619) (lf 15772475619)) (lf 3178833)) (node (node (lf 11476967587) (lf 1103475376321282056) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172896167502018) (lf 5534689831825006821388) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9224444023324234498218) (lf 882809985938522174) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 10470121500)))) (node (node (node (node (lf 548883) (lf 14630469643) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 1130484879725854732) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120437257) (lf 675616915288408076) (lf 44535120437257) (lf 44535120437257)) (lf 13503516619794991923246)) (node (node (lf 95118293082253) (lf 136354475638828) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390243469) (lf 1130496975964553252) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396576851988690042896) (lf 1071938082557329428) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 909407)) (node (node (lf 29139004465157) (lf 116560715481146) (lf 29139004465157) (lf 29139004465157)) (node (lf 1387137825643986964) (lf 1130514570298343492) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245066907) (lf 7453367395972985421850) (lf 122610245066907) (lf 122610245066907)) (lf 3309867)) (node (node (lf 8043618172539877081226) (lf 1117009269242888264) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228341815) (lf 6789149491433807593480) (lf 4228341815) (lf 4228341815)) (node (lf 1612353545167495266) (lf 792726998811541546) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3539291))) (node (node (node (lf 1409359877) (lf 136354072715354) (lf 1409359877) (lf 1409359877)) (node (lf 126456052375714) (lf 1130534357749841932) (lf 126456052375714) (lf 126456052375714)) (node (lf 99740291233317385788735498) (lf 765688908372852748) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2023669)) (node (node (lf 253963) (lf 117659824472116) (lf 253963) (lf 253963)) (node (lf 7449485359) (lf 1130500274633703462) (lf 7449485359) (lf 7449485359)) (node (lf 14698602707) (lf 7010510428015306260502) (lf 14698602707) (lf 14698602707)) (lf 3383707)) (node (node (lf 14295408773) (lf 117661166649416) (lf 14295408773) (lf 14295408773)) (node (lf 34638307581975) (lf 1130534363252768862) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 7453277329477995986980) (lf 1826911) (lf 1826911)) (lf 3473719)) (node (node (lf 1302559) (lf 1117012568583127124) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 7453277314084833198088) (lf 13624713411) (lf 13624713411)) (node (lf 16175128805) (lf 855780692129726512) (lf 16175128805) (lf 16175128805)) (lf 3539303))) (node (node (node (lf 11074183301) (lf 126454307012636) (lf 11074183301) (lf 11074183301)) (node (lf 1333096279248764936) (lf 1103472078725873686) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 44535388921925) (lf 7010438369321756573716) (lf 44535388921925) (lf 44535388921925)) (lf 2040053)) (node (node (lf 1187857) (lf 7822257256844736544822) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 1103492970789290026) (lf 16040583343) (lf 16040583343)) (node (lf 1098999269653364932) (lf 8191183113528157863958) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3326223)) (node (node (lf 14429905047) (lf 126458065109076) (lf 14429905047) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 7010429355525432049672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1004422578034032798) (lf 7453250308979743342630) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3342661)) (node (node (lf 14966841503) (lf 1080992568731058276) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853827) (lf 882780299661443080) (lf 117111478853827) (lf 117111478853827)) (node (lf 61030076801099) (lf 7453367412465659838520) (lf 61030076801099) (lf 61030076801099)) (lf 3252619))) (node (node (node (lf 614411) (lf 8043618180232095678508) (lf 614411) (lf 614411)) (node (lf 8633859947400709554314) (lf 1130496975293464602) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854107422429315212) (lf 7453250299084138692628) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577650871)) (node (node (lf 1812127763) (lf 1117004869988352054) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 1130507972423172152) (lf 3959857203) (lf 3959857203)) (node (lf 48934106603593) (lf 7453232287984164061210) (lf 48934106603593) (lf 48934106603593)) (lf 3375389)) (node (node (lf 50029859676187) (lf 15436873830) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015911276715) (lf 6125012661583527231496) (lf 105015911276715) (lf 105015911276715)) (node (lf 15772442787) (lf 7231979452087373643814) (lf 15772442787) (lf 15772442787)) (lf 3375445)) (node (node (lf 12013854883) (lf 1103483072902791176) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172895966150788) (lf 6272559594774731063308) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175177963) (lf 8781560010671462629438) (lf 16175177963) (lf 16175177963)) (lf 12080021515)))) (node (node (node (node (lf 1204357) (lf 15435874315) (lf 1204357) (lf 1204357)) (node (lf 1026919682631049378) (lf 1130494775330652172) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1646789) (lf 6493947545257412608012) (lf 1646789) (lf 1646789)) (lf 131407411994799)) (node (node (lf 112711552835717) (lf 1117021361991925804) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915460010125) (lf 1130504672546062372) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 693636811892932630) (lf 1728595) (lf 1728595)) (lf 3162371)) (node (node (lf 10182836931262867980292) (lf 125356808634426) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103916265447589) (lf 1130534361507938372) (lf 103916265447589) (lf 103916265447589)) (node (lf 9224371956933029609626) (lf 8191264180520473935898) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3506477)) (node (node (lf 156132597514260) (lf 136354475868232) (lf 156132597514260) (lf 156132597514260)) (node (lf 105015911309487) (lf 747672310303211528) (lf 105015911309487) (lf 105015911309487)) (node (lf 1892579) (lf 855777393594843178) (lf 1892579) (lf 1892579)) (lf 3514795))) (node (node (node (lf 2483134469) (lf 136355146457194) (lf 2483134469) (lf 2483134469)) (node (lf 3825524773) (lf 1103473178103300116) (lf 3825524773) (lf 3825524773)) (node (lf 120410282221763) (lf 792710506137124876) (lf 120410282221763) (lf 120410282221763)) (lf 2007219)) (node (node (lf 81605370723245044590002182) (lf 126455917625396) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 1103489671985922086) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 8191102048734865047574) (lf 14698569875) (lf 14698569875)) (lf 3260681)) (node (node (lf 117110136283269) (lf 126457259802696) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107957927) (lf 6051162634893771505672) (lf 101717107957927) (lf 101717107957927)) (node (lf 12913148743045081579550) (lf 7231952429390097743908) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3440955)) (node (node (lf 4228112407) (lf 1117021364676280404) (lf 4228112407) (lf 4228112407)) (node (lf 1728707) (lf 7010591485112017682440) (lf 1728707) (lf 1728707)) (node (lf 16175128777) (lf 909823887658270768) (lf 16175128777) (lf 16175128777)) (lf 3457387))) (node (node (node (lf 188423) (lf 1008916278163341340) (lf 188423) (lf 188423)) (node (lf 90068884478223274941366282) (lf 1130504671606538262) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495237412451287052) (lf 8781325800401094754324) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2023543)) (node (node (lf 3288473609) (lf 109963377180726) (lf 3288473609) (lf 3288473609)) (node (lf 3288702993) (lf 1130525563669954602) (lf 3288702993) (lf 3288702993)) (node (lf 1098999269653250196) (lf 7453367393773962166294) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3326229)) (node (node (lf 1237141) (lf 15034138710) (lf 1237141) (lf 1237141)) (node (lf 136901614297269) (lf 666607517547266056) (lf 136901614297269) (lf 136901614297269)) (node (lf 6913040483) (lf 7010555472807673069606) (lf 6913040483) (lf 6913040483)) (lf 3244363)) (node (node (lf 1843357) (lf 1130484879457419272) (lf 1843357) (lf 1843357)) (node (lf 117111747322053) (lf 909801897425715208) (lf 117111747322053) (lf 117111747322053)) (node (lf 1630363545429098538) (lf 8781532985775163473976) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3416479))) (node (node (node (lf 1663115) (lf 117659287601196) (lf 1663115) (lf 1663115)) (node (lf 1417261) (lf 1130507970409906202) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 7453313349478921994260) (lf 6376005711) (lf 6376005711)) (lf 2056411)) (node (node (lf 10134659219) (lf 8634040096878999814198) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 134702523088952) (lf 12148170915) (lf 12148170915)) (node (lf 189121973354568) (lf 765696604954247194) (lf 189121973354568) (lf 189121973354568)) (lf 3522845)) (node (node (lf 85231410240267290920763402) (lf 126459138850916) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9224227824150620029082) (lf 7231817306008113594376) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 195719848542244) (lf 882796791798988838) (lf 195719848542244) (lf 195719848542244)) (lf 3490133)) (node (node (lf 8338730055520019054755) (lf 1103489669972656136) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503843529) (lf 7231790286609372577804) (lf 15503843529) (lf 15503843529)) (node (lf 16175177957) (lf 909834882774548548) (lf 16175177957) (lf 16175177957)) (lf 837769595577647158)))) (node (node (node (node (lf 1335435) (lf 1966091) (lf 1335435) (lf 1335435)) (node (lf 1026919682631049348) (lf 1130507969470382092) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1663051) (lf 6789149493632830849036) (lf 1663051) (lf 1663051)) (lf 1080995317645164718)) (node (node (lf 7527046280383705464964) (lf 8043600170231632674868) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707655931444491223180) (lf 134701180911652) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107619411) (lf 6272631657866327261206) (lf 6107619411) (lf 6107619411)) (lf 3252619)) (node (node (lf 12147925139) (lf 16644522042) (lf 12147925139) (lf 12147925139)) (node (lf 9002839869819446395028) (lf 1130525565817438282) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832853197) (lf 7010510435711887654948) (lf 14832853197) (lf 14832853197)) (lf 3391797)) (node (node (lf 10537361557) (lf 1117009269511323724) (lf 10537361557) (lf 10537361557)) (node (lf 105015844192414) (lf 6789167505832317108232) (lf 105015844192414) (lf 105015844192414)) (node (lf 2023655) (lf 882798991359115306) (lf 2023655) (lf 2023655)) (lf 3424613))) (node (node (node (lf 4630814725) (lf 8633895967397272535068) (lf 4630814725) (lf 4630814725)) (node (lf 3825524745) (lf 1103483073708097556) (lf 3825524745) (lf 3825524745)) (node (lf 129207314800843) (lf 7453340366678639755276) (lf 129207314800843) (lf 129207314800843)) (lf 2023603)) (node (node (lf 1695889) (lf 1008916279773954100) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 137999850012710) (lf 11879702695) (lf 11879702695)) (node (lf 48933972369429) (lf 765694405930991638) (lf 48933972369429) (lf 48933972369429)) (lf 3244301)) (node (node (lf 10256777031044682629126) (lf 116561923440716) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101717107859607) (lf 630578719991365640) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025162911) (lf 7453340379872779288612) (lf 123710025162911) (lf 123710025162911)) (lf 3211583)) (node (node (lf 1302679) (lf 1117021364810498134) (lf 1302679) (lf 1302679)) (node (lf 1613893) (lf 828737104132898824) (lf 1613893) (lf 1613893)) (node (lf 16711983305) (lf 1071953475720052784) (lf 16711983305) (lf 16711983305)) (lf 3309935))) (node (node (node (lf 9740205138888510980100) (lf 1117018062383251484) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129204361732267) (lf 137998776270870) (lf 129204361732267) (lf 129204361732267)) (node (lf 121509793849485) (lf 6125057704176870785044) (lf 121509793849485) (lf 121509793849485)) (lf 7986798679)) (node (node (lf 1187981) (lf 119858981978166) (lf 1187981) (lf 1187981)) (node (lf 97318457409680) (lf 1103489672657010736) (lf 97318457409680) (lf 97318457409680)) (node (lf 14967038163) (lf 6125057707475405668378) (lf 14967038163) (lf 14967038163)) (lf 3277079)) (node (node (lf 1515671) (lf 16107880534) (lf 1515671) (lf 1515671)) (node (lf 1531963) (lf 6124994647185017716744) (lf 1531963) (lf 1531963)) (node (lf 15504023779) (lf 8781442903887011250214) (lf 15504023779) (lf 15504023779)) (lf 3440973)) (node (node (lf 1335331) (lf 1103472077786349576) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 999873890375827464) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407411962027) (lf 101160975990840) (lf 131407411962027) (lf 131407411962027)) (lf 3441023))) (node (node (node (lf 42334217674757) (lf 128654404042796) (lf 42334217674757) (lf 42334217674757)) (node (lf 26941055082509) (lf 134700509823002) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 855765298966937620) (lf 7449862223) (lf 7449862223)) (lf 2056381)) (node (node (lf 10403111059) (lf 1026943872557416502) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 1130511271360757822) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224275482) (lf 7010591495007622332442) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3309863)) (node (node (lf 102814874558611) (lf 16108011622) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107381) (lf 6125057697579801018376) (lf 12685107381) (lf 12685107381)) (node (lf 15369789637) (lf 8191264187117543702566) (lf 15369789637) (lf 15369789637)) (lf 3178841)) (node (node (lf 6778363941) (lf 134699301863432) (lf 6778363941) (lf 6778363941)) (node (lf 15503909071) (lf 8191020978444014092300) (lf 15503909071) (lf 15503909071)) (node (lf 15906676909) (lf 999906875724726340) (lf 15906676909) (lf 15906676909)) (lf 12483387450))))))
set_option maxRecDepth 524288 in
private def p30122 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b2c0398e951dc2032c16380251d66285c3128aab089609ec55d85d11129019e33c867500ce01ac0368a6d1556071c788469f9de629447968057039a3cdc15786790d3d3ce67288aba9e6f11e455f4f3580ae02dc78081449e67035c0b489e49e5b03a40778f2c9e63036c05b4e79861639e41b347338fb61cca797c3af08e13cb67618a6c9e5705a44f44f298faa1af2793cf1316493c967898a2c9e4715dc75dc62d1d761e6a790c04b01351be637c8f1f8faa1c22789c4871e253c7636287d30d753c6e038804101353c6633f867d0082010c0d646a9816e1aa43674f178d9202da78ac4830a9d3c4e33b8f0c9e233a541638f0f804609d2773c6791dcd3c36273854e9d5701cc75546a380ae1a8a785ce5114f93c2607786a29e0f015c09e4f059e0202da351c6a3016d3c0e3e786dc9e031b743e786c88e370794353c5a104591a8e35186ca85b302dc36682d90d4e1c6a77fca75048e277277ecefd150a06e45264efd836206d45324efb80d601b45374ef981b6035c5004ef794e206c452a4ea780e2069c7534ea98fa61b62449c0b71d521ac234fc0b70d921a7c36e889307393bd6165833904553bce0e0839e9ddf1ef43754edf838e0e820e6c1cd1de23bcc57e8aa91dbe22641228eee9de719e419c839c9de307345548edf11322b1411c8eef94163bb60208eeb88360192774c2c707411a8e35186df027907360e081cc9dcf0c941ce4ed18456224e192813c87ef2b1411e823b141605a457e439f8cf23b420e6cedf039a0a3c57583f714160e7c11e824711262b12772c1b102793b8e165834a9dc3068476743f78cf20e740b483f70c8a18e40ae834a87ef3b7c025807111320b2c0f280cd00ca0fdc1164edf839a3b7676b8eb29d831f543734eb38cfe19ec33c867505420a9403a82c70d55226633c88988d57079c13a41cd9d722b643558ed715d609ec51780df1d722b6476b8aeb0d5609ec517807104f22aa4025809b03422a1c0c886ab1d722b6476b8aeb04f628bc03882791552012c04d81a714960aa403680ed1d660734533805703623b0409e86dd0d3e1b2405b8ed916423b6e23a8b28839b3acc3558eb915b23b5c575827b145e01c413c8aa90096026c04f81c1039a3b6459084fb165e139c0e086790cee153c06583a09db319dc756c6751ca1073633b8675039a3a8a3acc0b70dce1a6e3ea86c6839b2bac13d8a2f034e292c076844d055201c40368b2908ea1a6c7568b2f0cee075c0e6469b82f21b9c375869b0d461b1c3ac80b7001210a2759ced71d662baa76bc1c11dab19e4769c2c107413b060e08ec115fa19e4192832b074a0b2c5624ed185960e82767c6790cee3b36039818a9d833b04765c6791d9307041d04ec7847a2b12762c67907413b0e0e38e949d830b0457582cb158a05a411e8a0a9d7f1f5436946ab838219e41ce83a10d560b2c1608ac515d608ec11a8afd15523af61aa82169d771f6c3e24eb98cf219d475ac0751d6938e603b8e389d6f1a9c37f47b38fae1eca755c6790cee3aaa75ac2c704e13ace06d8b28843f075c2a54217842e006410f4eb18cf23abe19d839c9d5b19e433b81b9036a299c5438eab81fe063a754c7d30d893a9e024809a9d4b19dc33a847b1d4739445904ea18cf23a7e05d80bd07493a761658e9b83ca08aa355c6790d560e7274cc2cb1d2f07941164e0f8cf2019444cc0bb017a0e8244bc04700c9224e19c8afc8d5719d444986ab112d224e31c86311c1d1f7e00d802704291aae44c85af112619642ad8e970fbe1aac3d5858e9d2f19f41c686950a5e154c4474e958cf219dc749c073031d3a46243854e9d1f121c2764e8d890e154a1cfc679073b0e7c063839c9d1703241d047318ca60f5c29484ce8d5b1ab43984e799cf21cca744c6530ce53a1e0f781f10c993a160a7834a8e3f1f5c38f4e838caa3a0a26ec65f09b93a0e179831c9d0339040144e7f870604a473e47298fb61ca273ec64f05ea0d6c18e4e7b8ca6129c295812b09a139e63ed871c9cef126c2634e7585da088419947c98f9218b23b9c7d10ee539ce3c387db0ddd39c634486248d5f1abc3c384fc9cdf13fc1b38e6d8f1a1e5c39d4e6b8ede39a63ed87869ccf039c16f4e6589fe18b43c487d10f911dee26e876f0fb61dea731c67906ee0de4180826e9cc31bc4390c7d10e41397e24f84fe9cbb0b1c1364749858a09ba252c49b094a0f2400987490fa61a5a72dc4ef1cb312642624e57802e00941f441e983d2079c7274e5586ee393c03a81e7058e09ba729c4e709be042270dc3b51c35394603b8481076a112a1bdc67907020dea727c67906f5073624381cd09ce151a726c7bd0dbd392e2408e498806391e2cb859f0c9939161bf82f50635390e06280289c8307a40f5864c9c7f19ac24084029c7b12042004e3b80ee19d45038e398906112a71bc48b019938d6292846c9c6718ec32384ec9c6311d42494e2f8a4a11c2716c8830702247a715c6010d1938a61738e27818e0772712c0e500c9388e20e80649c43039c1734e1f823e081c0144e1d8586187a70dc0770902110a2a4c9fd09f6281a2a2c5490192151270cc213041600a270bc52d0d1938560f6826c8f3b1f5c3ce4e138a4a1a32708c4230a011f663ed87d89c1f0d643394e0d820e0622705c4ab095a00a2704c1ed058a08ca703c49f09f9) (ReplayFast.packedGroup 6 0x3ce623d8b1a9e5f074c5384ecb9d960ae415d8ab49d972b1415b8b0a954b079c11c8aa48d5708e43554a6f9eea08e453548d38ba2249209dc1bf02751d062768408827704ec528874114ce08f40e98a548e8304ec0e1868f14c9074e06480c70cea3dfa09dc6450c7204ec79c8ecb071a0d3c19782b7037a06bc0648055047a08e40e98fa714e229ac7ba8f6f0ff21d0453741d3865e234c7d28173107a074c4704ecb9e7206f406381c31f563b2c53b806b047a08e47974f598ba22b2a765c0c71d953cbe0d780bb018e01547ac8add15320b7c1738f751eca188c79782771596287c58582b101a211fc79d4fad8fae1f1e3e3862c9f573b2c5844fa98f9e1b7476e4fa783862a12469c67903aa234a79cc1c31586031c09d8ecb156a191431c834f037a29b406480c10cee19d433c8f39155609d4013844b157613ec7d2c6770cf2237c1c789129e73070c56180c71d962ad40de8a6d0cee19d433c8361122613ec79c439586c20e527acc0c7018219d433c81df03c63d627d1c3ad08012aa656c8f7515513e8615982a915b93e767ce8f9f9ca22c7a7cec0c9018e19d423e8f41165d28e6016802f142e3d2c51c4f9b85762b627cccacb06522b227cbcb0306522bd27cace5116053e4e06480c71f2319d47a04ea588fe3a92797cf751596032405d80c7018219f433b867b0cea0b9c7b286231616174458184471e5e112a7c7c27705bd3e3656e832f14a93e2e07781b100da0d8419781771dba2a4e78186e88e871e4c38746ab8cea19e45498ac700ea1aaa3a0c67503c61d041ca83610d263e0454347418cea1d043a187cf0f261bec3668223016e162c23f8ea5058618827c4cf89150d3dd60f38f749f130d8456c474d8f9e1d327c3c1e705413e1631182e69f0701c433a8679050e09c27c0c2c31eff188c30e4f7d9e3a02da7bdc6c7016d3de6563836115b93dde03a8efe9eeb19d433c8075050a09ca77ac1e51de93db602a80d10106017c79fc69f0d7d3b76077813c9d870d8412a4e9580da09520c5c18b1d2a20745198ec31d5601cc33f86450c7219ec33a81bd1dc23b741a78eff0542039c15f82e7045a16d44c2418b83163a5674a8a331d56207432286391e7e0d2454b8ed7048e2a4a79fcf3f1039062e5198073103a19fc31886770c8a19d433c8f6d1d8608540de818b033e0c741ab89849d873aac322863900460794761834e9edb01cc33b8679002e06f40c74f55857e0b7a74ac1f9146601cc33f86310cee191433a8679037a062c74a8ee1033e008c1908f5503fa21fc33f867b0cea19e415282a31ed30af413a4f558cea22e279fc3590cea261277fc6750cf23d5239ac7d70e692a0e3de870c94672a0c5388f3f146605940b18efe95073cfc519881d0c8a18e4541816702b23b5c1a44a83950627727abc76d0e8a1b0a541ca831dae3db479f8a33103a191431c80e71ed20d1c0ad8f569ee71c3c3c986c09ed3015415f8f691ede017c35a87cf0ed60afc173862315022a1c7b8c47909293da60168031142629ac7b2c0e1051e0b7a79fc81d064a042c7b2815f02d229344ee8a8300ae00bc7b48a77036e3cfc36c87d30d623db402f8f6f81b22a027b6c41315013da619c8ed71d353d9e03880e1051e3c827b2c6310c7219d433989848d531aa43b64f5583da0b1413a4e9b94da08f45384e79857e08aa381c7c30e0520767aa881c91970afc74d481d8cea19e448d867511ce19d433c82f11eca07e41ce881d06a2232c73c88b89197207433a835b1309207653b8675103a19fc31886770c8a19e457788cb1ece0c72033c067155d3d9633f86310c8a3d947b483209ed716841184f698cee19d433c839d103a29dc7b3c11f025206327b2c6750cf2232c1ce88b915de2a641ae820312f216ec4c148cb8c6218e433a835106a619cc4654f639e061c2a7b0c6cd016d3d7e53b8eab14b11dc63eb87709ebb0bbc1864f5b85de0d9a7acc27515953d5633a86791eaa246a7abca6d14ee191431c86750cf229341a7832f11aa3d561c7867511cd3d4e33d86249ea30bbc1854f4f960611f45854f4d80e619d433c827304e2008c0638e949d5707147554f4b80e619dc33c80f903460632753c2f1071e0d9a545c0df1d4d1b4e36987d50d65226653785d114f922267798889047609041238a8b11322792444cef311122acc11a823d152e27c444cc8991e9301147754f4794da08ec53a45498a9227727a2c33b07493d0e1218a8a9e7b037478d488985a6222479e80669e831674310488991123cf6167867907420b3c33a80c91df3166c3104eb1859e3b12444c1691df202bc0d782ab00b23ae433b86750cf23ac44448871047a22540ba853513d227740f18e9504ae008c00b802501d203e438582191c76275c3e7858713fa1a744fc83a9007a004a758cef9039a3ae47588ecb0186032c79e823d13d13cf62e8823d035e19dc33a89d913fa06c422589dd004a3a5277cc1cd0556016475c8eb11dce08f40b4816513b227a44eb806d03c603ac09e86df0f7a3be479e4f3f827a03bc0758a329e7b016436586fd016e182c1114f3b84ae1a6e05b869b0e111c1e3e987069e6719dc33a8e5115a13cb63e786fa9e2304f45294eaf81ae034c4e94895846a08f44f0469f8f9e1ad2033c6791d5e3bcc0338f33039a19ec33b867514a21a7c0d781b114da)) (q (ReplayFast.packedGroup 6 0x1b1c3ea87090dce06cc0358ea315523ec40bd4ee795861a4c5624aa58cea19dc72886c70faa1d5476a817b0d2611cc06580c51c6201ac552417b8d8e1f543aa86e7036611cc05f80c51c6201ac7518aa908520d84226844f08a205ec58b8a2f0322013404e4aa5954a2c7c7dc8ad69dab1b143e986b11fa938c67188fed1daa3bcc7734ed59daa3bdc77ecabf047a2b9a77bcff91dee181471886770cea40a47288f4e9def38c45858eb11dcf38c45828ed5a02e38c476a8ffb161611e47738ef315ba0abc8134ee79daa0afc76b8e31202e3b547fd8b0b08f23f248134ed58cee3bf409d90170a9e13647189021161611e48148ed51e4e3c4c7738ef7036208f45284ef788f201ac02a80b70d921f3c36e823d20193b9e035816d1dee29540778ee71e6940a676590279dfa19dc09d90170a9e1364718806b00aa40967898a5901de06c4811c0b71e0204fa810d0171f023ac47188ab5203f08f456e4f818cea3e0280eced71609406e33b8675203301dc2255017890e3bf2793c2af05722aba718cefd027638c406780d701a203645738f4106c228a4038848720263b64793500f865e174446a4f27871a14bc32286390cea19e458d8f2714be2afc1a7832f201e23542e88b28a0270afc0664f4194523c2456a4ead8cea11e47a08ea29c6319dc7568e30a023103c2474fb780ee19dc33a844b075e111c33d82bf019a03847174e319f6e0d840d98efd00d604ec02a86771c6211cc2a784d920223c4c52e80ef027e1b7c3de870d202640567fd8b2108f22c6a809ca5d05660e3409d86450c7219e455d834f03c60cbc12d87f70c1208f4590900f15c540467db8e3106c2109433a86791235403e16190029c631a447db82b300d606cc02a80b70d921f3c36e8efd027619dc243854f09b240247fd900d1c623e0c7898a5ca01319dc09d84870a9e136402a8fb5201138c633b8efd0276121c2a784d91f6e0acc03581b300aa02dc36487cf0dba1b1c3ea87090d8a1f4c3b383610a5e40340f1825b08463e0c7188a5f9e4e297a804cf1314cd3e0e0d9806b1f05401605f80cb05bd3f5602a8fd49e830b347a04fff89162ca27dbced91ffe3edc23c847d16353ede7ff82bb03663bf4035813b00aa19dc05b86c90f9e1b748028f771e26121c7db8a52a00b3ffc77e8ffd200a3bf40d982bb00d6015405b86c90f9e1b74804900d8276015433b8f13090e29447dbcfb70a9d402615d8055016e1b243e786dd071a04ec33b90090196153c26c8f13047a402e02a8f8d02862952804c075027619fc33d86750cf209c413a81e7054a121c803c0df0199401603a8efd02760af4801c4872003039c0664ffd857601ac0d9813b0cee2aac78984871ffa294a7ffcefd1fee2c8476d8ad900ea3bfc562838d1d9606cc035813b0cee3c4c2438a671ffb153c077832f09b23cd2554cad900ea3bfc562823915513fde2458ff71ff70b347c84ff78276122c7df8ef91feb2aac11e8ac69fe70ab415b8aae9fcb19dc245854f09b206cc0358f131df22aac7c18a529df319d41648ef89f7f19dc245854f09b206cc03582c31e26039c066807515a22aac56a8a53056e11d47c1c0ef065e3cd277ec6770cea39447f28efd01b22c92784c2bd1f053bf67df8fe5165e2c7c23e806b02da04ec02a86791fea2c247fb8ad7056a3fcc56182cb074a0c941a08efd1e123f3a7f9cfe51fe63fe609d8ed49fef04ec33c8ee89feb3efc7f28691165d3fce11e8ae89fe33b7452f4fef817e0b9a7f6c0d701b22c1476b8ae69fd70ebc0708470961707345854fe58cea19dc7288fe49fd300b40434fe7869e057c1a34fe59f7e13ec7f38fe516060b2c1608fd69fcf3efc09d86791fca0e847e34fe589f61a4c5904fdf8d3e1c2a7dfcfdf1f7e0b0c1668ae9047a2b0a7f1c6751df12a9633a86791dfe2a927f0c0d701a2286a7efcfbf059a0b0c27d86770cea39447eb4fdb8ece12427ebcae31f8b08f455d4fbf8cea122477c4f9d8006017a7c9c27911113ac609d8eb0954b09d45528ac2827706f47ce80d9150204ec06480c70cee19d433c81c103863b647c98f911f7e3f145848b1f165e0d844694fc59f7e3e4c76c81c10cee19d433c8fd7124a3f6c3498fc49fb7031c064813b1f3a03647c88b289faf07047ce80d91f7e0d845824fbf82763e7406c8f7715a93e7609d80c9018e19dc33a8f9d1ca23e447df4f9d837a04ec7bb8efb035e032406380551f2606fc0e081c31f923e7405b86c70faa1b9c38487551f2219d433b8e511fb63f5c7e980ef02fa0d847eec68f16113f5e5338fd716153f6e5658fd995ae1a4c56c4fd781de0d840be4fd5800e017a7e9ca5914ba3ec47dc46cf8d9e02da7c9c1c103863f1c7c986911f993f463498b1e9f9f299427d8a5c9f9b2cbc27d8ea29f97299c23e8a5c9e673ddc7c88f329f933f2415982b51f222c2a7e4cf7715963e447cd4f339e6611f456c4fc39f363f0a7cec0c9018e19dc33a8f911d4a3e72751c6770cea3a8a7e3c6770cea2c2472884fb16053f162e88b029f872b2c15a8b0a9f8302ec06382de9f7f04ec7bb81bd1f7b062c7ddc899150d3ee62e8842e9f370acc7cd4fb789b23ed6077813e9f671a7c3b54fb185660d84007801102fa109c12d4f9f8cee19d47cf4f939f2604ea7d7c6c5016d3eae7d082ad15953dbe7288475163d) (ReplayFast.packedGroup 6 0x200623980cb018a01544008aab14a601bc19780b71e023c4244cc0d908e6032c06280670316015433b86750cf22a1c728889914fa3dd4784827100de29ac5098277016e00c42288f1d010d2a960db8a6714ba2a162e88a5294cb0cbc09e4a1f9dc228ba4e3c675058612247bf4927856e2aaa491c0732001234e033813b01a203645148ee115011f1e033813b0cee19d433c8a77159601cc3e3480180ce04ec33b86750cf229f456887c79e1e063a0bdc1b7037629947558a8480cf019c06b80d915ce3b5c718806701ae034406c817b0cee19d433c8ae7160a2ca47a08361124a1aae2e887c682f7019c06c80d101ae033c09d8ae714520b0c03880f589120332033c80102f603d4033847315ce3fec355480180ce03d433b8675165211f43e3ce5116351aae11e8abe81eb38c409d86770c8a18e433a867900ce11cc23c847516563a8c7568eb11ca23c4c5818abb1fee0d3c52e80f386c20cbc468406782f603cc07a8ef30d56091c11e806715651aae0bd80f301ea3bcc778867b0c4a2abc3e38ac7058e1aaa3e3c6750cee39445718e31138d03d60bd867b01e61894718806b0276015433b8679124603d47bb8fc3154a06cc05b86c90f9e1b743e38693124e234c1b08f270a9d1f1e07980f51eee38c40bd867b0c4a2a940b68a1e81eb248c09d86770f8e200407a80f31d9601ac02a80b70d921f3c36e88011d8a1a4c11e900d15853b160798ec71001248e0bd867b01e6189471889231eee3b14552c6770cea2c2c5658e5115493b167bb817b0cf603cc3128e3102da121c4698693143f3e2450f4923900203d40798487047a3b9a400c17b0cf603cc3128e3100d6015456e8aeb100206cc15d80751dfe02dc55786c90f9e1b744918ec50d262ba2762c13b0cee153c27384d92015248e0bd80751dfe2abc12880cb0d5503ce75880f30faf12247fd40f3827619dc24480f30f8f06cc0d88ec481e71f1c07980f5847a2ad2079c7c70c0a38c403580550cee19d433c82ad016e1b1c3ea86e70fae0d84492817d01ea03cc2cd89230ab619642c78fad0f511f5e3e384891df23bda3e3c60502f638c403580550cee19d433c8add036639442448ef915c63fec5638f791fe624942cd80b70ba6248c36386590faa163c37387a902fa1f5c07a80f30f8d3bde11e8aaa954b2c0c4e3c5d1138d287e71886770cf2249a400c6770cf23de4493417b8276287c7bb82bf02f611cc5528f331f223a944008b0b08fa3bda400cea51c6204ec33b86791002234a77bc677164a2c6c7db854a954b11cc23c84751ff63a8a0bdc17b154a06cc80e4aa582f6287c15f8f7700d604ec02a8679154a0e9419283411e1a3e440e68ef715a93c36035805515aa20b477bc2b5016e1b243e786dd00aa3fc2552c17b143e0afc7bb8e3100d6015477b8f911f9202dc36487cf0dba2c145528f369def121c244882d160a1a4c469482d89122ca20bdc13b0cee05ec41681b303623b5c762caa91e1a2962416cec502f6287c15f8e3100d604ec02a86770cea3f2405b86c90f9e1b7477b8ffb1e6e2c2c5848e51200620b45814f37857e3ddc718813b0cee19e4469854f1e4e20061b0880120053c9e26c805509ce3ed452948d38cee19d433c8ad7165e39441b088d3163d3bde7938ef71e9d3c9e0bd8ffb143d3bde0bd8a1f057e3ddc718816d027619dc33c80e7019a20043498f8882f7287c15f813b0cf20e840bd4ec5943e04ec15f8ec482f705ec2438aa882f712240bd8b0b090e3f720bdca1f1eee12247e1806b00aa02dc71886770cea19e40bd86931dee0d8449286070b42248a77bc48715ad2aa60d981b51611287e09d86791da6287c5548b04905b19dc33a80751eb220b2554ca1f1c6204ec33b86450c7219d477b8f2715523944789834f1f962ca479b832f0c1223ea793c6770cea394479c8b249def06cc718806b0276015477b8aa91d9602dc36487cf0dba403477b8a1f090e04ec7188aa91d9619dc2a784d90a5e3e0c52f4ef7943e3c9c7c08ef69e4f287c2448ef7964a2a963498b28943f287c239847908ea3e047514a1f954a287c035813b00aa19dc243854f1f02136476590248eab1f543aa4aa5943e38c409d8aa508f211d45548ea2954b06cc50f8e3100d604ec02a86770cea2a942a784d915523b2c05b86c70d921f543e786e70e121d5436e9009201a39447898f831fa63ff40738ed580ea0af40664aff80ee111a554c6770cea19e41618e5120063efc1b08800954b121c50fce3100d6015433b8675154a2cac5548b09156a06d47288b031f023b2c58580b70d8e1f54373875515fe287a595c6770cea11dc7b74aa9954a3e0476586750cee394403581b300aa02dc36387d50eaa38c476a841315523bdc7938b2c955301ac0d98055016e1b1c3ea86e71c62003c0be836116562aa276ac6c70faa1b9c36287d30d6206cc718806b00aa3b547ea83611f3a05f27eac6750cee394477bc6c70faa1d54718806b1dee2aa27e8c6750cf201d41388fb185ba0332552caa5161212247a7c68f1615287e7dc8429159611447848a1e95ff19d433b8e51160638c4035867d0cf60e9c00783a902f22bfc11c81911532105c2c380531ece11b41f54f279f723f4277bc693163e2b5c2148f0908a228b2552c055091211cc03581b31d9602dc0bd8aa508262cae3498b2a82f7))) (q (q (ReplayFast.packedGroup 6 0x23441118533088e1bfa03dc0670cea19e403d8075057a09d436286fd13b91b1633c807b0cea01d415e827500ce1b1437e89f48d8b01ac362867900f619d403a82bd04ea09c413b8f091eea06cc36f86fd81ca006477546df80ce27f42a4c067141611f44f280590a911b1603d84890cea0af47e8861c8a93019c4f28a0113c2274c15b803708a203541cfcf7d010d01ee03d839f113229da1cfc1b303622aa40c5cf1314b101ee77d80670c8a18e40c5834f138e087c1cf807b13ea2c0c55a8b0b14b203942e885490d430cac0b48aee8a93019c4fa86770cea19e446a88fb02e620fc78c8eea80f7191431c834f027619dc33a867906c201ec55d8a5d164201640f180ef065e23543498607163e088c243854f0dfe1364223c7930dc2051203dc6450c720d3c09d8361088e039403d8549065e1a4453344279f4a13ec7e7832f158501ee1b086770cea19e43fa87f711a2235421284fb1002174421380ef158a2cbc24381e30a9e13647c181450dbe1b743de87cf0d421c34374801304aa05dc015807b04ee064404d8a2e8d57174448d45498d222b12223c0670cea19e44f289d9201e282a1cfc9c7043e062c09d867715962b445558a5315b211f41cf84870a9e13647c18677090e152c03389e901ca19f433d8ad501aa286402084471c46119a223c04100e203940eb809c873f1a4c56b41cd94a20c9c52b40f38c8a18e41a780670cee19e44f289d913ea1524079418b8316271c10f815d0399087e7dd8a32839b019c33b86750cf227d44fe8a0b06c217444928f130a91062e033815d13d104ee09d82b305622ad209dc927159502be55d832715e9019e76c80af00ce04ec1cf406780ce062c10f80af088e0b1c16787c7039a3fd42e88fc4888f19e409d83a1015d087e7fc80af8cee19d40578f9500ce02bc7af8a770cee19e4039813b031e03a401184470d56062c037821f156a3ddc565844b0ba22c2c16686fd0d8a06e4584848b1ff51b1602a86c5016d1bf62398ffa8d8b015436487cf0dba3b4210fc447203e02be33b86751ca2019c0c580af043e3ddc4168eab154a02bc10f8f77105a19dc33c80730276063c07c80e9004a008c22386ab1d563e6c02a86fd14ba2914568802f00da1b1405b847320291b1602a86c50d921f4c3e786b10dba017c09f813d0816136419288d28dfb02bc10f8f77105a19dc33c80730276063c07c80e9004a008c22386ab1d563e6c02a806f0dfa284c05b46fd80ce062c7bb880100aa1b1436487d30f9e1ac436e86fd0ba228ec788802f064a017c09f840b09b2234e11587418196100237ec6c90f9e1b7436287d30d620154525802f00be04fc20584d90b42101210fc44700ce04ec33b86fd1d9e1d040bd8487043d1d062238fd7015e3b2c22386fd00e63aac35586770cf204ec0c7802301d21d044698923142711f476d49239e9a09dc03786770cf201cc09d818f01d23b3c0c886ab1d56015405b86c50d921f4c3e786bb0dba248c11e8a390106285c1448f429247015452a8a65155d234e33b867900e604ec0c780f901d2009476781911d56287c5094899836e05ec7898a4c90032a1453347c795c62b1c2e88aea8e8319d433c80cb04ea2002057c4891ff61224223813b0cee19e437e80731d563b3c0c7819101f23f8c1648741015e06dc0dd8a551462294c0178ee114c6284452f827b08263db23a0c44709121bf40398eab02761aac33b8679031e3f8c16480e91fe601543a0854f09b222645558a51157601b409f86df0f7a1b2c3e380b69133122433b813b0e82153c26c84470dfa01cc75586ab0cf2063c0748ff3047a2b8c7c68a5500de3cd423a8ae68f8f111c23a8efc8e83111c24486fd00e63aac09d86770cf2063c012859b0c72190c3a046fd80ce3a6a355c13b1dc23f82225cfa11f562b1a223c067031619dc33a89c7088e2c2c22585d11f29112e22387c7057a2b2a223c9c7027619f433b867b0cea1aac37e8f77057e248c4168077088e112c7f590128dfb19dc33a8e51138e3b2c3558067031604ec02a86770cf2234c0398eab1d9e063c4918191004a03a407c82bd1132153c26c8a1314da174455d8a5d148a078c197802f163a050436c86df0fa61ef436886fd0232088c261858b14d62c3a536ceab15a2294c0db8a1e942701545338a4b15b22b140db832f005e078c5098b2d0db21b7c3e987bd0da21bf408c82230986162c58b8a6b882e100a44cc2bd00ce05ec44c8a1f0d263e7a50fc6770cf201cc09d818f01d23aac033818b00aa01bc23e85d11556294c197813d0dbe1ef436580b701a23b8450c489980ce05ec33b867900e604ec0c780e91d56015456c8b2f142601b475286df0f7a1b2c44c80b691a7019c5368a6f105922660688a1e905b019c7de46ab80ce062c33b86751132234c7bb882d0d562b52469c067113229ac0bd80cb018a271c09d86770cea19e47658a811d56063c01180e904ea3944469880094d7032c0628067031604ec33b86750cf23ffc2418a811636063c2e8802304ea2b5244cc0cb018a271c033813b0cee19e4243817b14d63ddc7cd889914fb063c01186a694d7019c243817b138e3b2c06c80cb018a04ec33b86750cf22264755818f004603a413a8e51100311cc033818b00aa200403680b70d921f3c36e8a130ba22aec5328a5c942701545338a651589) (ReplayFast.packedGroup 6 0x3aac0578395037a3b84767819f02da191431c8349103a3e942128423039a3ddc225813d0cee19e4039818f0046109c115821f059a0ca47cc85d115f904f633f867b1eee0a84037867914aa28c45088a53006a034c13d813d10d60e441cf41cd80f605b432286391d560e541a4881d037a3b8433e867b039a11b410f44278cfa19ec2364395815e01ec033816913fa27d403781bd1d9e067c0c88ee11d56019c4f689d91d5e274c4eb82ad00ae06dc01a839501061af43ea86c70fea28021cac06704ee09ec7a689e8827b3ddc33a88190fae200209dc0eb027902be05782bf00f601cc33b8679037a29f207ac5d10fae2c2a057c07b00e619dc33c81bd031e008c05786750cf23da2057c07b01ce05b475586450c720d3c40e813b015e2c0c56585d103a62c2a057c6770cf201cc0de818f01d2039c770816d103a3aac36481cd01ea02bc33e867b08da109c5688b2114ba2c6c512806d036e04f423c80d51e0903d603982c301e9087e1ca8fa4839b087c0e646c982d23e94033867d0cf627944fe89d9065e108c23688d88d23106c71244279f4a2004211842711b1111e0728f48884f0cbc55585d115890e5621188d8843f0ca41978ab283a70b0c7c240af80ae0164528407b80f63ddc05787d7043d02be057807b03a62b747bb8acb1606019c4fa86450c720e54577815d0692111c58585d1084e019c4fa80e30cea01140f28065045e16dc4c1444795ba0b3411581e5084f090454c4395815e1b2a0e9c06713ea038c7bb867f0c8a18e433d82bf0d921b7c151804102ba05a41a4823103a60b9a057c39506c201ec32286390cf202bc0b4815d06921a4436c8447084e297236cc67915fa299c19488cc8d230b3432286390692167411844279f2e2332057c0af00f63ddc3eb806713fa19ec5058625084d0e56033807b1eee27a431886450c720e540ae8a5306923e6433988ea815f06cc03d8f771df6191431c80af1f861b6434886df04ee05740b483491cf2077c761870b0f9e1b74373844714ba3e5c02b8edc8dcf06cc57e8a6700ae0ca476e46df81ce3d52348c0670d22282a36cc07b1eee019c33f86310cee191431c867913d21b24547815d14a605a40b1805701de3e6476e8ac906360d2451d86d900760c243e9889b113e1b440b981168d9305a436446cd837e0332364c6450c72232c0ae83488d8b079410c469b8036100a0c5c69b04b502be3eb807b80f602bc538806713ba05a47a340af80f6019c03580af13ea2c0c55a8add00b20aac36281c3160a062c3fa86cb0d921b34577418b8362062a362cadd156a1b2c5778b091552019c4fa82ab00b201ac58286c50d921b363e786dd02ba2964077832b02791b2e033816913e91aae16486208d43011403243f7923a0e3c47440af80f602bc34883f6888f19d433c83610d550fde1fb8aea884f019c33a867913d20d842e8892881e7037477640af80f619fc33d86750cf202bc03a82c904e209d40f382a501be03d433d867f00f619d40578075059219e4138827503ce0a9406f80c90c42187421386cb01e5109e00c806703a627b2079c067112a2792057c1b30c8a18e433a80af018e0324310858b01e62aec56881bf03860d3c52e8447163d03ce33a80af0192031c30e8621017606fc0e184270d421b2c07946a18176019c36589e8884f01ec350842701e51b2e02081d38b6e0192057c0670c8a18e433c81d313fa2b441b08169068e02bc46646c581b611dc05b46a195ae13ec362839580ce3caa12ac6cb016d074e03d86310c7219e40e9825515560d840b48673123d095603d81d31fe606cc035867700b21a84245854b0dce1b7c1b081e30f8e09dc37f825502d21c2438787d50f261b3439f87f515f20c9c1ca47f588ea3cc23e3c0e303ae3c6a37fc1e306c23fcc0d9806b04ee09540b4870915b61f5419386fd8e7e0e5236fcff3158e2b5406d86de8dcf122c33b854f09b214bc7f9867f0cfa19ec33a8679054211b437383610dfa2b9c514827b10e221bc211886c8dfb11d437e8a1b01b63e0c7928a108dfb11d41b0867901aa11447c1886d04f6057452a46e79fe62b1c50c8ad501a61b7e23a8fe48d4301647f981b3084e1a841b081e30dbe2c9423a80e300d62ba406d80b70d8e1f54373870904aa09dc78d8a8b0322292407681768d431b7c56b44278cfe19f433b867b0cf20a84236842706c21bf43508ae7164a09ec27d886e8dfb28b436fc4fb02d21b163228639068e3e92350c6770cf21144436892104f613ec57444278cee191431c867914322b5c56a84fb08a224841c78169068e23b20e9cff3036601ac03389e5140227a44f6805901b611d41b081e3016e1b1c3ea86e70e12095413b827b04f2274c4f0807100962a2c06f89d7013603b40c8817680f701ec0e98a77084e2a1c3498fa6884f0b4c79741d380f6031c06080670cea19e421389f503a61b1456541d380f6109c55a8b0303a62c2c2e881bf0c8a18e41a781c314b2019c4fa86770cea3f1c35088fa884f01ec0e9842716421a4c0e18b1e884f01ec0e184268a9301647c544278c8a18e436f834f03a601ec0d780c7018219d433c84271eea3c24138827504ee01ac37e8548884f3f641b084270cee19d433c88d511a217447e646df837e01ea362c6fd04e9074e0e9807a888f0cbc07782b700b219dc33c836103c6)) (q (ReplayFast.packedGroup 6 0x271a1a6c0ed02750d161a2863f06990e7e034839e8947128c25247d39c7e13b23e8c3b51c951f3e0968e1e82770acc09d47cd80da3b0a3e5c0d920211f260378fb88f8b01a47b647c38cf239523e0c0e71c511efe0348fe88f6f19dc71d405f80aa017a0bbc06b02ed021e0348086811301a4044425780da095a0bcc06b02f105f6035817c810701a4041442b80de10aa111c0590445051602b8144827f015c09f414180ae05020a1c057028510a60378428885b01bc216408580d2021212dc06d04b510be037842e84b301b412c47ab8fa21f223cfc7d10f551cb63e8872c8f2f1f443cf469d8f9e1a723c0c7cf0f011b563e786d48ea71f4c7d746978fa61a5a3a3c7d30ea51cf63a3873c8e4f1d1c39347198e8e1c62382c7470e091bde3a386f68f1b1e5c3c647778f2e1dda3b1c7970ec51bd63cb86f48f631f0c3db47ad8f861eb23b0c7c30ec11d463e187508f431f0c3d046a58fb61a923d3c7db0f611e563ed87a68e8b1d143e047938e8a1e523c2c7450f091db63a2876c8e9f1d143a7455d8f2615723dec7930f7d1e0e3de87828d331f5434c474b8faa1d2a316c7cd0c591e663e5862c8d4b1f14316455d8f321572009c6a500251a7634e80128d331a6400946978d2e004a4e3c0ef00ae3b92494c6671d11249e1bf8e7c8e9301d43a4492580ea3972491c0531c45110e03b8442814701c4051409f80e2027a18fc655063d0c8632a8320888b01dc222444980ee11222f3c6750bcd09d603a827484db01d4136426f80ea09ba138c07504e1248603a8e1484e701d413943778cf20dda268c65309a1145633b85148bd719d42f545178cee145a28cc6770a31144e33b8512813b01c404e409b80e2026a050c07101411626328858889af194c26b44d38ca6134a267c653099d135632984d48bd319d42f445ed8cea17b22f2c6750bc90c7632a831c86471954191431b8caa0c6a339c64f0ce50df633c837c86f319e41bc43758cf20dd248dc0731c1906260398188830f01cc0c3418d80e6063247dc41f01e905ee0d9817a91db195472248d3876a38f2468c0451c49227e0338a0a9133019c503489580ce2812438c067140121be03389fc90db019c4fc483f80ce27c2416c06713d9207603389e89033019c4f2480180ce27823fbc06713a51fd603389dc8faf019c4fa47c7890e10023c3c2970d191d766c084791af51af613b86d8843f2d4c0c98b3c816f1af405b821f1ab20e540af8da48e7f1b946a747158ada00a2387c5f30d191c2614087230dff1f0c38a46dd8b160e9c2058402843f1af405b86dd02be087a37ec23d16f1087e1ca821e8dbb1af405b8b9502be091c6b246c98c020a5c70946bd82ba02da212c601053904ee03681b306c21af40bb40b7816e04ec6b884251b591b1e0b18c7a884b08ec0b48dc4827704ec67c8d591b1a330c0358361056e078c36e413b884a1b2437e86c703c601b415681b7065e1bfc60c827b04ae04ec38546ff83c601b415683610dbb096c38587cf0dba1ad2364c2ad1a9e33bc6588c2500da06cc1b080ef04f6096438787930dda05dc0c9816318d5109621286c90dfb05a4375c23b1b211b2636486ea82771f3c09d86fb8476340209dc0590dba04ec0b38c5a8dd708ec0b48d008d93078c03682ad06c2096c38587cf0dba1ad4363c1690476332235ac1b300b20cbc76e442599de32c402b81b31a9e0d8406e82ad0d6a064436384250e151ad665880ef00ae06cc1b0806d02ee1ba4212c7cf0dba3b740b481cc816f02dc212453182ca31ea213c06b0d9102de05b84271ab2353c5ca8cef196201b41b081b301de1bac0be81770322035c02a806d055a01e406f86c70e161f3c35a86dd0a6204fc24f84fd0f0e35f46bd87db08261bbc02f802f033914c606b8055055a14c2363c06d00e2096c12c81e104ee3c8469045318e161c243e787d50dba1b1c298813e8dd703bc1b0806d055a1ba437587cf0f7a1b54386825b04b2077c00281e104ee3484025807101be2a2c04d8c6b0322045c36cc3070429109e21386d88dbf01ac0c881a702ee03b462846d98db20adc03581b30dfa1b946c640b7884a02dc0e684271ab2353c5ca8cef184a0ab4036836101ae00b413d82590e1e1e4c36080830326059463540b78dbe109403581b3016e35646a78b9519623094156836100aa09ec12c8fa90e1502de0d9806b00b20adc37f8baf1b1a330c619836103c603bc068802d04b61c2c38487cf0faa1a7436e86fb0d8e004c0a28223016e0e9c26c858b08e6102237fc2b7036601ac37286fd86c2078c12d87090faa1bf2373c1c30a9d1b9611e8ba28a6314c405b46df99de1b665bc86cb847a33e2364c17d0d7b112c12d46318a961534257851888972a0c3754427865e330c11e8b66872b08ec1ca44259ae236b411e8bc6872b08fc5d743919b4a087e11e8bba839b073465883291ac9073619783271991063e03389d913e20cac4f2413d8e8a1d7207aced700f502be3e986e480f7019c33f86310c8a18e433d867900f605b475580af072a0d2440e80f513fa29747cb88cd027a3ddc568825310d20a8414e8f4b008203740f2831d045e01942d9821a827b0e5405780f515c62bd411d8aba81eb01ec0b686450c723aac1ca8349103a04f40c78f7701ea2b2a0c7c13d156a0e5409e8aef015e08ec56e413d80f6) (ReplayFast.packedGroup 6 0x1b1e03c82b103c6064c3638bc7043e0d8412d870b1e061ad40ab8b668d8f1b1c15881e306c2096c3858f030d6a1af60ae816318a1056635e80f303c605645e3813b0a9203b40d4cb6702ae2d4a0acc6bd01e6078c0d48c3f027615240768c0d02b22fe20d4c6bd01e60ac40f180b7035229dc0d38a8313c21c2c543cf8f04ad06a605b86bd01e60b0c0d481a7150637bc4f08a8502ba3342542c2b100da01640d88f1708f237aa4f0c1691e0605744f04a8383c604ec2a480ed02ba314235ec6bd032203cc15881e300da016453b8bc7167a0d840d9807104b61c2c78f8f031ef61ad423986cd16cd29de07982b103c602dc53b8c3f06c2096c3858f030d6a05746064a778562078c7b38f3d04ee095c3858f0302ba05a4538c9e10d6a28c665382371991278666882991b891b660d981b119a11af60c880f303530ac40f18059018e077405b82c300da06a436c89e1178e1af45ed49e19e7a01043aec29500ca02742928a30835302dc6f58bd5188e06a41b0815d02d20a4c14a8345039a0de453b46d980da30fc62486bd86c206cc23c818a83532f5479e8c4681e702dc35e80f3184a06a46778b9501ce1b6416080d1005a1d744f04a6d8aae15ea4f0c0d1005a27823aec6b31e5229c236cc2c101a200b40c98c6b0382055c6be8cb113ba1ac47548a4d138d06a66778d4f0d7a2e540798c2501a200b405b89e101ce35c40d983610566034402a806b0d621c1c3a9825904ee0b7c161875c81e72a0c05b80e10d7a2e5455d8d4f19de2ae436c81a7035206ac635802f01e635c41608a6d05bd03ce07680f29507064436cc6bd172a02dc7b38d21048a35946a781e101c201c4677806b1af603645418d710582057c71082df1962188c13b81b101de36046be82b50db12a0e7b38d2103c20acc1b0825b0e161a7c7b38d2100622782172c2c101c23d9c14b804b051e06ac04f86eb05c903ce09d8a8103be07843748d210daa012c0794a8186c206cc0bb4a4d864a0e8a35eccef016e29f435e49ed87461bb617d8e4e8d7b30946a7816318d603b401a819302d2359435e8d71058207040ae8cb103621bb43748a4d02ed1bb607686d51e0627b235ec193006a03b4159836103661f6c0bb81df03c21ba43768d210daa1d0c02281170d7a096253ec0b701ca3bb253bc5e911a929c67c7808294df0b047b24a5d839e297236cc05704ae1c2c78f8f031ef604fc23984db0db20332536c2950d19187630f861d0ace17aa533c4a70e61299630980cc8dd717e434646d9839e35fa079c117051e1b6205bc0f31ab202dc6d286eb0729298e2c584028dd703cc6ac80b71b4a038c11b8f491a5d00ee01d8309022d0a6619589c681e703cc05b82990dd5297e24586c894bb0b3c71b4a598ac217aa37dc5ef0bd50a6607980b705321bea372cd1908f2344a34bc15d192902de05b86e50d2e356252bc0af02f11a5e6c68cf9186605a45d7869702ca31ca34bc2b103c603b401680d100d601640af8cc31b6e06c46da84130d2d27d601680d113e928e6177836493cb115404246fd8a521342372c0f30dca05a437e46e581e60a64372473f87da17f471a46e582d21b92079ccef13ca353a05bc0b701e61cfc6ac8a39175d1a5e02f86b11d521d4c34b813f08e611e41d384d91b7629562cd840894a70c4c10d4a3999f201ac6c6815f02ca330c63981b1005e037c158805900e236d406c8a5300be1ac451c875294a736d451dc4131b6d1cfe0798a3b0e7d294605e80bb074529361af83a09497009c1f54a3b947603cc11e829916f129267208218948b193c3464a3b93ca33ba51cc4771472073c6dc4a3988e611e406682cf1b7528ce3a98fda946310742334a0189860462364c2cf0c3d0e46239847708f22f645ed81cf14010a664f280b7053208f411d81e30d92058c0b28390945f0eb420446c985521b2461d8c7704f6034c0c9803513e91b261548a2f04ae1d0c36086c902d20a7a517c27b02d22cf214cc29901be08ec7768390853308f414c86c981b605a45ea4299847a05a40af8b6717aa06c411a823d170e0a5c02589fb10de037c0e08a2f17b60b3c14c83351c9e0e8214cc2cf052e012c0e086c9073606ac3468e4f03d20a642c282f5043928be0f18059055201b423c8f61140e1d0c226825704ee027a225c1770896096a516c5290d1928a62448a25875a100a50fc0d713b3104c4ec449d822e127408c4a1b88f2321250cc4d90b16102250bc2970d1912767a8849d0d4a1c7214fcb3d043e0a7c5a94a13806a064c041429f806a020a14dc29f0d120a6a508c3ad082e0fb214bc04b01be0a5c505c1a90135281e3a987670925281616783a294030b3c06649dd93ba017a4fec3ad07d927e62fa82a093eb020c4f8cf7304ad27964f28c2504f6034c4f88b95005a091c6b2815f02ca32c46358d7d036203bc0c980830f8a1afc36a8f03023213bc09f49f182c631ac0c980ed006a020c35f86d51e0605a46b2815d196227b64e38353022d27864f0805e876706a40d5868c87630ecc1d8864c8f0f0a643c349e9836a1d4a4f2c0df016e2aec55c80f3172a090c69086c9035206ac346804b0532027c2fc85f313051b2602580df03821b224f0cd7d13bb104c6bd49d988f21242364c09b013a1b240ee49d78e521c724e9c35f07391f6e0c9834c8fab059410f44a59e06)))) (q (q (q (ReplayFast.packedGroup 6 0x306406a8d128077033c01d86bc82b3045c07980b702b20a4c14a8163167a03545ea429585260a5443789fb02ca1f545dd4295819e069c1a642938582078c05480ab05260a545a9821f01da112c1af8ec8852b05a40ae82c103c602ac06782df04ee095c3858f03150e0a5406a8193151e336a14acc0d053230ea149c0a90156033c1c88b5313f621bc1728b870dba27ec43781c101da0b040f1815f16ce2a3c0c881dd17ae0b7c13b82950526095c346870b0aa23c0c5ec84db027d15263c484fc872301040678eea869b070402081dd0eba3cf20acc15901e6045c055816302ae0e420acc0f303c602dc08b80cf015605641a686d90fb60574363854901aa37aa3edc1e300822a0c6e289e10e16095c13b8f3d013e06ac11b8aa51a7d1b6607981e3016e045c055815902d20d365e3834d16a515260f185490fb51b1e61f8549181905660c886c70db20564491815d1679248e7b3815d170e1b7611b8bba82b3078c1c8815903c63d9c79e827704ae1c2c7818a708db3057c0b4839082b330fc0ac8c0c8723078c5e38b6702b30d8435a8f6304b5045e0ac80b701e60e4436e811712451a661608e6683d3126c27e4117822e059463741178d3208e469382c11eca30b46d08cf503261b646cd858700a603b408b89c7064a0b0407381c105be0e6c146837b03d20bd410d49f58382293236ec39102b203cc36e8923847e364236ec1591b2a03cc1c880b7047205945678ad11a4e0a7c6168cf518de03b40c981170d6a1a660af8cbc822f00b436d8e4d1e523afc35b8083010a045c08c805f04ee0c1c1e082170b0e366a14fc0e1053d14c6179831a872302dc0ac8ba301e605a46c88237088e349a0acc0f3016e078c15881590a620b041c88699183200b407382df04ee1b7412b8fdf00bd1a661c882c104723d9467243918582019c15881e3072206bc0da81b1047208fc34c892315e634e46ed8c3b01ce0b7c13b828d052227d434681910aa20772491c067072206c411c823f0d320b0407382df04ee057c0f182b1181a248c4fa819318a11a6634c8af305ca34e2372c48708111b7e6a28b1905c91a661608f65091b057c65343918562078c02c8391047e123407382c100da28c416082e70c46376423c8ddc891b039c160806d05be0b9c13b82570e163c7c3a1869f1ef61b0434c802d0f7e27d402f848d0326059464246998c46311c23c8c4887230b0411c80e10562078c03680591eca0b7c17382770c46095c6a283911a9114c60ac80f30a62341434c81b7192a08fc0af8d008d33056429880b701e61b7c34c46dd9a26104c68a46999a0a08fc6808c19005a0ac40f1806d00b2039c0b2869900be1ac4383875304ae09dc17486230dc91a6611f8d01183200b462d86dd08160ac40f1806d00b20cbc0758f070db61b8472686991d6e09541d3822308e6298a36fc0e114f6019c11c829f19c91b760af8c948a6302dc07385308db300b4207845500be1a5e79f80848a630564079823f0a6206cc36c815f1b8914c60ac80f3047e08e415881e300b202dc36f86971b8a30fc298802d00da03b40c989f504ee0ba416f8623019637bc6f584791ec23c5c3de869f0d3a183c36e805e8d2f03cc15881e306c2096c3858f030d6a02dc0ac8239047e1b7c34b8157124708fc0b28cc88d2f1f6c0af869718751f6e60687db18a11b7e03386df16020a7c69f46df8562078c036805906c2096c385870d1e3e3c0c7778f7b0d6a1b7c2398071037e0334161892303222a0407681a714363222491cf6702be34e236fc361194e1b7c7b346eb8be617aa34bc7db18ed0a7e14b8f67051e012c0d582e90dd6027a0acc0f3016e056414f8b7901ca0b0415881e30d2e02cc16f827704ae1c443b681691a0208dc672892311a229bc6878d130816306422a84908d2f039416082b103c601b402c82df04ee095c78f8f7b08e61a5c68b81cf1532033234bc4771a250a7e073829e87233c7c23c8f7a853f1a5c0f182b107222d9c0af8bbb0582284c16f827704ae1d0c3608157053d284e4fd886f0fab0b9411b8b8687230b0415881e300da01640d8839117760a6436d8e4d1e3e095412b827705c6188c5ed847917a90e461c887d5151d0e460d882c10562078c0368059146201c41c88bd48d2f284c34b4a99802a3baa509c16902ba0b0415881e302c60b7c13b82570e161d0c78186c114262a1e628829918ed296e0e582c11e8928c67b08743150d1a5e0ae86968ddb0e841d183830dd91a5e76b869703222a3c6068a5b05ca05a45184a8f83820b0415881e3036203bc225835f07360c9454789c68d2f070416081690d2e30346648f67046e329a34bc2b103c601640d8869718760a64547c6db05be3c7c13b82568d2f01b40388f3d019a09dc2398f3a82b302dc07380f3016e05646828b7915322a3c01dc697008205a46808327034e316c0d581910562078c0db80eb1e0e1b6c75f8f1f0076095c6728277013e2a9649182e90bf2119a54cc6bd151f306434b832f036e2a3c0b18c5a951f0ac40f1806d00b200d40758f070db61b8472686991d6e09541d3822308e6162c542c41b08051af67b381a982d2339411b8d0082b303cc05b815903c61b1c35e8bc70fb615240d446bd8d7a058c0ae8c7b19a200d44f086bf150a020c6f7827714ef0b0c31182e28d7b078c3ed85490d79) (ReplayFast.packedGroup 6 0x11d46c249dd89861044278436b85ae18fc325815f064a070427684870e862db44fa836f036203bc26c813f0db63b044e984f902ca05a41b88b35073a19240e08a05090e2db459c87d505820b2c03880ef036204fc72686b706d60c0c1808c0516ba00ac5c3823d13ba35f25c3cd59047234ba4eec0d7047a277216bc3250382192c31f815f09da2814243874316da19244fa836f036203bc26c813f0db63b044e984f9167205940b48371166a1f5416082cb054e3c7c78182d7175e2e8c5ca81e3073a0d7c74a8c0504f22e1a4e9c9d302f90b5e0e084870faa0b0416582a7036201ac02b8b6d064a28140b482d7171a2e745da81e30ba2274c12d42d78382121c3ea82cb054e2db4502816917b23c5c06d8b97174a2f840f185d105ae095a5ecc1c1140a11f423a8be0940300f45004b6d80ea0b1c0664b3581de06c40358b349673394470d85f30bcd2cd626c813f1c9a1adc0e08a0507460a9c16582c1166a2fc461b8c35167200bc5a0c0d90826017a59ac13f1c9a1adc59a8b41167e036c5ec4b3588962f6c017823d00be30a42098c2693eb192c31f815f09da1d0c0b48b35059627d259ac32506e22db459a82c113e9304e29c81dd0a4206b25b6c1c106e2121c3ea82c1180a304c60b8b6f046a2db260bc23d0486337a609cb7319d208e467146d38822130c369805e966b305c59a823d18250dc61b8839c966703ac0778be886df0c940e0815f06de2ccc6048c2585820e8a369c6d30231301614b804b0c6e1914325863f1c8201c40e0839d06062d72599c15f02d218fc32581c109da121c3ea82c116c60c941658cab00e21d0c1ce836b06e20c0c1808b5d009608e46504b1f8aa206ac0ee436f864a1d0c1b7839c88cb0eb40268465013e17fc1f7436f82be0704502816906de036c06b8b6886df0c04181837106d60dbc1af815f02d207045e380c3054e0b2c5998b1f16c208f46544b1f8c9618fc2768b5d180a2c7a5aec4870c6e191401483b5184a075c2a8809b1c56027258fc02b00962c7c385869f18662d7c11a8b5c986708f402f8cb3082632d258fc25b163e078c64e4c058c7e192c27685cd180a30cc5b3823d196130ce2e88b6b047a32e2612c1dd035618c2602c487076a394422280290a7202540ee4b33966608f46024bc783820e8a3a1c1c1064a02f41d146c1806a0aa413d8c2504b21c2c3a1869f0d822f1c041819316b5309613d85cd1ca230945b585d116cd309601a8bc70d663ca43df808308a2064c64a4c1998aa31346298b4308260aa413d802d00be1ac43838e9503c608ac6254bdb97de30045f48bfb00da0aa40d880ef17b311e4549c057204505de0758193036205dc549813e965b33dc5968ce7047a3bd46794bc7847a017c209840f048608ac6918d7900a6161c10d4b2f80a600a2596c1e104fa3a52594c569164b19b43264b218b1217f42ff80a2963f0aa40f0827904ad2c7606580bf045a00640324b1b838a03fc0aa4b17890e101a56cc48115b12c3e179838706390d5e33483570ce50ba6070809e85c30ba405e82e0874b0b041d24b0b86b60c72584cd69065232d2582c5570aed2c0e3ca879a9603155c7914afd86b604a418e4af58a461a32577c523099d2bae257851495d303e40c34ae789521cc2571c2c707452b7625484ce95b717bc3464ad9876a100a56bc5fb0b892b563cb87b487e30c3c314857a87cf0f9c00d83f095a319242c44acf8a72154a565c35b0ce52b263c5876108ad2b1e28e84a909a12b1617a8e4e95870f1c22b45038a66140a55fc66f06912aee1ed8ab5894e134a557c4a709a12aae179831e95530f7c2c44aa58cde053c1a44a9984ca0dea547c5610bc92a1e28f843b0a252a0e2908a7c950319bc0a784ec94fb060c28a44c78f121dcc2634a7b8aca158c0144a718c761622537c2db1f61298e1c0868c94b304d41904a4d82561342521c113033528c63b287190501286e39986ee942709942f349e184ca0dd21b4c2ef06d11ad60f3826e8b5301bc03689c6839b1ad40e685a91ae1271e2ac85d89247126c28047db80de11f43a947d580e2401a3aec01704291c5628f85188dbf013404e46dd95fe40641d78e2e8a1f1b740d8850e8dbb1b7464981b91a151b760db81b3037632622a3c05f0826325a287c1b503663352225c0d901a2035c61a41d9890e06f426f844b0a1e07642a346d98caa194410d46c78ace179235ec04101391ad60e68cd08b530cbc1958dc48b4715042578512891b071407f81868897143c48d439181ca0d360238e2285cb12bc28d85390a250a7e07c81bd033e061a14cc0d50072115404342958be22962083c1871d9a041c28942938ade1c520d4c02501f603f4204818b8b4616a432641598ae2193209dc3b9076e193208bc387063503ce03682b306c2062a05bc52508cd00ee08b803b016e2e8c06c8da0816f045c01d8a7d185a03546d0403b822e00ec06c8d13022e00ec06880d9188e045c01d80d901e602dc09d823915160a3c6a2413b822e00ec06c806701e602dc09d82390dbd04ee01d806701e6078c08b80a9015602dc11c823f0276371463b8d3906c203b47b38191089504ee0ac80ed02762c0414f8d3e8277078c1b0825b0e163c0c35a813b03223d9c246415994860a7c631403b822e03cc05b815916f20a4c01d8d0514de06a201dc03b0527)) (q (ReplayFast.packedGroup 6 0x323614282de96972d2c7ae4c89847a08e46954c878bfe083c63dcad106352cd63428b3498ef19bc09d4c758c8e192c0fb4c7384ea09bc638c2fb18df0e041bb4c6d8a56133a635ce0b09a53196721840298c712242014c5b817e02f43104c5788ba1ef61d784428eb710ac30787bd0eb5314e1c18e1698a313ec0be4c4d81be068404d4c4b8a22386a624c2b10445168e28f84330b45311e06e8064987f1ec43c54c35845a007c0664c3385e205cc73241999ce60662618c4a7185319bc3264c27878a306e2ac8574961f0d545874c1983822db260bc7630f45304e2b0825f0bcd304617c81250641303e1c4860101320a82602cd4d1aca17446b64be180e201d42ff820f05452f6e2e88d5e97b30ca468f473f80ee01c401080150e7e11a25d7c1ff0af92e8e5d18c0f089e302a5d1c45108a633625c3cdcb19aa0cac6ba4b6f8a4a2dba3ccc79916fb1ddc2624b798bee1a325b9c52d08d92dc62f785e896df17e45ac4b6b8aee2da63d0872296cf0bb41864b618a462aba5aec27d04f230c25adcc1b04f634b25acc07700e211b25aac5590aed2d0e03b80730a3a2d0a5a9c4230bb12d2e3938778968b01c403a80731822338413d8ce2968712a428c4b358db20a8a596c5fb054115760ff8b0485c7030c05c82e2802715740094b1f98fe064c6214a6b8e6a1caa51dc07700e62816257851893eb00b402f8f3f0f7d27c6333867293bb0b140f6822c93b30afc74b49d3809a027a3edc1f303ea19323a1c64d03ea393a388c3ad14d51b2e22290190a3e2baa360c44f08aa30fa2a3c1c706e6061a24ec0e708cb070406643a581ce0e6e0e180cc86e3374c2078dde86df12242034331857a0cc21b5cd9f057a36ca198c28505af079c136421f896213941dc864c82ef12bc53e41758ab215ea044c451089e2fda03fc7450e2101f62d582328077192431f864b03820c940b4816502be13b42438743140a0dc45b682d700f20dbc59c836b00762de45a28b7116fa00d415a85d100fa2f1c16582c116de2dcc0f180d304f627c4043407d88a22dea01dc16902ca057c325863f09da1d0c19281c1140a0dc416b807906de19242438b6d16720dac0ba82eb09b206c4077813f0db63c7c76089d30076001401a8b4b16b22d4c15a85d1074a01fc12b403b836203bc09f86db1e5201e40e0848716da0c94502835100fa0cc45a98ba3043e05dc044835f04a60e6c165803a866306c4077813f0db63afc7948755064a0e940bb819306be0214044839b015a034c16582c1173a2e3413e8253066210ac1d5849c874b06c4077813f0db61d5478f806916962d6415a85d108fa10ac549801101a6096c5a6835f074901f60e0848716da01f45a9845116a901f607781b100d205dc0c9835f07360a9c16582c100fa2e745d180d308422a4a03ec13f0db63ca478f806900fa020c549827b08422eba03ec07d01a62ebc5c6842303c6095a0bac1c1090e2db45b38b4316d62d845ad803503262da4004c47d0ba20ad406a8451010a1aec3838747085610b400480110fb605d412d436b8c9218fc325815f064a07042768a05090e1d0c5b6816506e20b5c03c836f167205a401680d106d611942a386c113b21144365805f0826309466349d9805a330c6288cdd0582064c2098a3a8d971ae43b686b31e5203440168085032631544ec8c568d8303440168649064a281459c86c1197e330465e841308f2114402f8fb309211b0606883250d960b2c0f786c08d9709ec365823d18951b2e068802d0326277461946c186e228141cd835f05ea1b0460c4547864a0dac0e083a302be0b2c1608cc5047a32ca232c37108ca057c0e0864b0c7e13b41b88c97140a326c324848716da059403c836f16723254068802d0a8e114435c8bc70eda0b0450f8c9086d70b5c068802d038218fc325815f09da121c3a18b6d064a0dc40b2836b13ea1b2c2288475178e0a9c16582c1163e1ac435c87070eda0e74247835f08262cb467e4b1f80be104c67e823d19e51b2e1b58649038228142438b6d06e201e41b78b390d960e8a51dc2df04ee1f12365c2cb05821b2c67749f5864a0594325863f02be13b43a182d706d60dc423249dd9e7e020a232c1c107460b2c1608cf1047a33ea1b7c1c10a72304c1ce838303b90dae068805500d207042438b6d140a192426c81b101de04fc36d8e4d1d82274c27c8b3906d60dbc1d182a7058209546da847d1b7d0dbe1b5802d01a203bc0d8813f1c9a1adc02f86db1e5201a4209846502ee064c1af8085073611441608a3a86d7034401680ef036204fc72686b700be01a41b5841306de11966438c71191e0ad450b436f805a034407781b1027e08f436d8f2902ee064c1af8083073609ec1658d5286d700b406880ef036204fc121823d0db63ca41b5817703260d7c041839b04f60b2c6a8436b98da3bd463242d7838218fc325815f09da121c3a18b6d064a0dc4502816502d213641b789f500d606c40778b350faa2c7c15384d105ae0dac50b846513ba035c549847d191927760e084870faa0b0463a44658382121c3ea82a7142e0b0409f86e30f0a2d7411e84651b7a27746d84a1781b211d4549446583822c7c31b864508ca285c0e084870faa0b0411c8d3096bb070424387d505820b2c153813f1e06015c5028b5d1abe11f478b80d91ab52d7606b8a9308fa) (ReplayFast.packedGroup 6 0x149c0c48e4e9aeb0f1c44649b9893226e26afc3c71b7d314e1a9830a93db19e462949c983ae21524a2c05307d9221606f809a90ff0bec7278e7d03111d7e333864c87330e6472846f7831227b41bc439987321bdc6af894a8def0e642fc85fb083e35d43af88510bf21a1c45c887f110a1bdc4a248858bee357c4e4487f8bf621fa3afc3990bf617e46ba8ea5110a3ab43af8205078e22346af884a8ebf0e642fb86870ebd3ab61cc85f91abe2502446c1130a1205d2442c3991d4a22142fd85b51105221675688850bf61a1c20f8eb10f361e9c6ad855311193ac61018d18910b17e42fd8d5f11093ab62fb85fb1abe222a6bac68703e635d2752c3991abe22ca725c55b0c0e163a1ccc3991afa147c2a9894a9c870bb41854e3f96d20c421cccd7d0a3e154c1cc487b8cda0d2a1ccc3990b7625d21cccd7d0a3e0e6443d8553109521ee33c838303063a921cccd7d0732147c2a9897087330e646be8e430a3e392c71f887b040a154c0898ead061e0bb44704e3f8ab2044c43d82051c7e19a45b583111d5f0d443394ead8ab22daa43dc55310f5392e28f875e9c87147c2a988b29b03115c60b857a8def0f1c04086f69aff115c60b8c1a8ee70b4c3028624877b0ef40ba47658a3629123afc55312d91bde08984570ebe1d943b986f70992290c24b816d0a29356e2ad86070ba929f60408456887b0b4c31241f39afe36046ad874900ee29f41c181830196032421e8e430a2a06b473181f30c7a055c0b28e4a9d4b145431a868c9c970d2c1d14e0d840a02041404da18e4e0c3a6bfc023004a35fa639c5890b7a0fa2285c04b01390e661c086791c9636841cc8e0d148a142c1bc8e4f06020bec7528c7307453a9605d80c9088a006c04e82a30b76086a706c9531c9626146d08e0c93af0ccc4eb8b669c1b25d445e8ea50ca23834755c11310a938364a3897d078e080c68c85098f461e9439387770a120c3a639c0bd01960b6c22282a1003602722b8c607116d142631584c8877b305c22b43998732254c3278ea512950e666d083810cf23aac3278a451d4a142428585bb12e222cc42585b50226107c128896d138e1ed43908261077a0e64470835316cd0e66130825d05f631cc1cc8e0c877b0ef42b84eab9d2a25d2752c51b14c53a8e25b81850a293a6e1018b049d2b146c2a94e91878e3962744c67905f62ca26bec3b51af9368629081831b41392e1c086790a3e392a4f6c18913d939f617d839906e939ce1ba81c703113996167862494c719e45314e618f2e05d272ec0c90745395601290189c971a34722c64f1c7f154c4ba4e3d92ea38ee29285529c6f0af413a4e318046009413a80cb203138ae3d889c69c53006c10d4e25896200a2711c5251489387e2648e178eee1e8a70ac485059209d40139018838b071407f81889c1b193c33c864d18de19a41d14def86a623a2464c6071191377601483031bb712cc3264dbf8936248c73584c49b77036c519437186e22efa6dcc62f0d1936de24286249b6b193c4c345db8ab6181c2ed45d98f561ed42ec4dad878a396a6d0c5150c6a19dc5314d9f87c608442c44d9b837a03326cac3e308e1364673083109af707b416282749a7f071c0664b5d837a07723adc47d0eb503ce0d980f2823700f408d4b358d022cd25adcb5d16b506a624481a899e317d46784cc9806e3322644c23f19111cfe292873e98a306d46284c318ca630c24f2c0d513c91276160849c8a07127c28147cd85661f323e4c47d0f911f1601687c49a2714846bd41ef83de34fa671c0531a2510a623a8428996707246714c138a5a32ca57ec5f518251efe1c38afc80fb0b3403e41778a4205da3dbc0d10f7d019e03387b69b1b01ac33a867700de3c2a6a7c6770cf2063401286751d9a032480c81c700f533be17a8d4e951f17c454745998b3233ba5f0c38517c12c3e0948b0e988f01046234921858a24826adcd5b1b02027a53ecaff088a009c1dd8a7d04e5360600c801b1aff09bc06584449afb12042224d7b8306145a6bac6890d0e060c6b8c5150c96393a1b4c06b00da0da26afc6870aa5356e05e80bf04de009c2224d538916354616480cc9a9f0dfc1ba4d49857e08c208dc4c30235351601180170435282e06f8a0a9a7f0cdc1174d3983ca08ba698c64b069534be17a837f06ed349e0e7854a9893078c6244d21809e04e268cc3c702e92c7e58f8d089a2f148c2684d1589be3a4235ec0dd0d79344e1428d0f8b0e34160f382189a0312a428a4cfd83922ba21cfc0d508f20e7a67dc64d076233e62b5802888530ea4227842899ef166c631474983da1d22643c385190d33d62f9856d08721792679c2df0bf60b9a661c5270712330a30dc1cb0745186630c80cb0c3533c6132829c99df18ec31986410c8e3a1c15f822c99d3013404d4ce78a521352672c49b0989338e288818899bf18f4325834e99bb2b1c1f44cd98a3e11b266ac66f069d334632384d4999309fc0434cc78a6e1e4c3714cc596d215f2661c5fb0d1923ee7c9881c90df23ec4374cc197aa114c59f4cbf847234ea65ec5cb0b92157c2c44cb98e3e0c4265ac43b0bc932ce300809908e132c61018f50995311341f74ca78aae15d226ec49909b9326e2ff868c993319a41ac8672992f08d411c8bb2992b0bb41018557160a198475d4c918cd219ca647c37f0d19))) (q (q (ReplayFast.packedGroup 6 0x18046cf4cf18bc23852554c5fd155133261c08cf081a7034c6644f838a363e0a235c37f1f1111a6235868708d13f2e207803300bd3f260898f5c9f8f0e143464fc580a20fa27dfc2c307493ef6038807708dd3eee0a88f6f09d93ee60a8834a9f6f3d547af4fb581ba027a7cbcf9712a53ec649b860712713ebe324863b06913eae1a3814b07413ea624d84c89f4f073c1d04fa5895212b47494fa1837a3a4a768ced113813e7e6b08239176d31ce2b28c729f3b00a40bf8ef69e3719bc78d4f9b85460a9416d82748247084c0914f999a5e07045714f97927a13bc4b04f95842a3e4e0f28e849f230bcc5944f8f8c2a3e343124f838a722baa444c82d11121fda6ffc67907063be2100c2011ea1376e1ea84ab09a9375e30885e69bab19ac6ed4c738bee31ca6c7cdff1bd134a66e18dd50d26375a615cb5b1b1630ac13f8d24986f01dc7c14c2f985e363c61b827d1a6530be694827904fe30ba694cc1d04f634a247dc82d00f623ec4004dff9bfe1a4c7004f8d857a0b0c2f34eb984a60d92444ceb9111209ec40e49e5807227927c5c1e704e53e2617a831c8ebb008c3ae4f83875e00a27c0c4490ac60ebc2c44c738032009c6394f7f81d604fa7bec0e11e913ad6163827491f719d475a88fa9ef3174412b4f77a03601ea790c3bb088530a63288c290ca23d7c7904da9977e36a411e8d689a8f02ec6a34123870e048a7bac14f1d0a2afc165822c9ee70b3c3104f6f890e100a7b6c34f06b930a61798c289ed311045474f659e1214624dcc9ad137226ba7b1c1d712e9048e70c82f902452ea63368f550c99048e091831c8eb717443ad4b8397522e0a7b0c1fd04913d7e3378dda9eb317ac30a826c85f30bdc17c80289eab0bf47aa4f4998b618925d4cf4917513d5617f80289e9f0b341164f4d923e0e3c4754f4b98220c8417b802891cf239c30388e48ae315c445c4f49848608d45c74f478cde12cc17f864c9e8b06b40e88e929e872a0425884029e83149c4ba4e858cde3a1279fc09916e53ce60a783449913192c1a34ba99aaa32245d44dcb9b9613ec67f4f33921e0e3c46d4edd81f603f43264d718bea19d434646ed83861532079c1e301e5148644e838f1149060e1c485610bea09942f38edd030614846b88379059e073c3764edd9dba15842fa82651c3617aa795c5f5071219d477c4f019df622f277cc5270d1910c671a86dd086238e2662ccc506153b3e3b6849083e707cc7084d2b875a10125c1cb831a3a08f46954d43878e350a731c1d7012923e632d865d11f1385e3aa87689a8f02fc2a74d43878a26325d7c3c5175d26b624d849f135933e629584d08d5f1abc1854a838cd619342b4c56919f128ee2b5802893db014c1f58971804e08623d5c62b09fd1d0e176865d0f55025604a89748c6317e4238460389622ca22a0c5f913d907ce799817482ef385c68c40959e5625b479585411cfe05dc04a897112e6258c45985c1040607cc295863083e725044b9897112960f9c24d83c7084605d43cd8e6909fa14bc1b683c70846085c6a141779cfe15043278f2b070619e40bb852b0d1a180c0f989711282258c2a288b308460db410b8957040614cc6a346af96d205d20bbce7f0a8207cc4b8894b1282258c24d842319321564459896312ae238429981768c6324a41a88e628a931abc3cd4541870619e42968a8312e507ce04a81f282ef3b3c2a4409582ee060c2a085210a8619e431883830c9e12bc0c186670e86148451d8d7d0a42060c1c18437012a3bca767c2ed0cc61eaa731cee1155e0efc08587b4950717e452247498ab2175a0f9c52103060e0c541863d0c963b3c72780190e923c040f98e6315c60d6461fc15706951d0e33c87431d9d07ce290818303e6145a541c52103060e0c54185191cc63be2093c2810e321e9204ac127012a06b22c8c2210b21175661f85d49e6f132470b8c1a9e6b08147214f339cd21e6a798c3c719ca3cbe70b857c96fb0f1c5be4f2b9e4a25d2793c4ed090e152a792c5bb12e531161e08df91bee11446224f23871a33ba790c4b11c313c762418afe9e3712c43264f139cd213fa629c2ed03fa314a788cf01009a06b2787c74906720dd2571ce4f15c60dda786c97506b232444ba4f0b8846356a784c4830889396e1e08e5a9ddb079c7764f058ec21dd2780c1ad01be027a66ac14f19a93bfe00c802707d12c96328855f16493bf61e985889b2b14b42fe80951b293bee1a988ea9cc703047314ef9890615324decef306e926c64d8899709de26f277bc37706f201d47794ef580e601d41bc4ef386020c0c0144ef180e601c40d64a1780de285a776c2bd04dd2de63288b789dcf194433c83010aca1932772c5f714893b8625384ce9cc7031c0e78e629dbb19442fe89ec9d8f0ebc2244ea38092026a67dc5fb14c51cc65b48b0486db39446be83991d8e12a428e85150ca619e42fc868d06da3a8c03b87310cca133c1f08cfa8e630e64254873115b12b7628e8adc9db70f7c267456b8cda15ac3264ed18a6626f243fc2fb10fe03e47274ecf9c9e0ddc163826e9d9708f45de4ec7873225d4762c5230aa53b0e32483749d63042c0cd4ead8a3a12a42678ac71d4b0ebc02883ea9cfb19ac32647b59c7e05d21cbc2fb072e0dd23cfc7b50f3e16425becb7d1835309e1e28c2716fb2df43d14dbf8d16) (ReplayFast.packedGroup 6 0x6bc3a94093851e420c049840b081e2c52049d0831ef20a3c14386510ca617ec44980930132188c5088a9d1535224e8418f79051e0a1c546806d00e201540a686530caa0b6c2fd909d146a00bc5198019012e013454d8a9d09123efc7e787d515462a2402f81af08ee0ac44494a9d951a18cc2f38aa71afa11e454e909f8752421a519d0831ef20a3c1438a8d00da015434186510ca60b7416d85fb013a11343118a11154e119c23c82b5090228cc0d787d4a13b012409c5087889e3a3c2e890858ed21d542155083851e2a7a7bcc28f01b22a7a58ad08715352b3620586830c6609dc14290850bce2c442388acd162a0ad484185a11afa1aec55b8b0d0e0e078c7bc4ca9995227d284dc0530ca2194c508508f80a204e2747c44f1ffd1d6e15a8d7d16320ea4229875a96471944342865505ba17ec5378ed5154301c483f82a2829b05340b2814d01ee1954011862f0c6e193c16d8aa11e021a9c1a54aa1a11e19543288d45152a00c4550801d14de2c1e2398afb21322bda550c0c9029a03dc32a86511a8a2a54847801d00460b6c24e862f0c6e0d241158a6184722ac20a6c14d211e016c32a86511a8a03a455080311d1e0c940a3816b14c22c1c7838e4d0d6e426c02f80d91645426e8478025002e1944329840b07da2c4c84ac40f16452c1e0db8239160e0ce45604e8f8c9e19541ae8f0115f5053600e862f0c6a42540a681491d1e29ba84ad08f05ba0b6c00e868304ee42542a984870749426606c8413092a3ecc02f50958c9e194c4d8840b0caa18dc3278635212a04240a3815f1e02425e4618a3ea12b2d740c881a10f8a424e4618a0ca11f005c348908e9397272c32786551189272e328864f0406272a847c2db211a051c011862f0c6e423c2db822d069642460b288c313a9423e84686510c9e171c0a3801d0d0618bc31b864f0ca616841a7849d07fe121c501855313614236327865506ba3c044f74f579eae1242845c6510d0a194c1518b35128942264ee89d905452cd6013801b1669421e0269062a10b1a0c328865307ce014c23683af07d9420e2388a211afa1edc2288b0c996f0d4465b8b869cdf0dec0e38374898f126c26384fc8a0b05cc737445b88b614143de4fbd894e39f2778c135070e14ac7784c2d86aa2aaa60ac07700ea1bea1efc5fd07bd200e03b807100ea01cc0408c2d182a108c0b9880287bf14a41ef8fbca1030f6c770507f802a007c10d45d58846175427e4b2d80e201d4596461d8c3a17a283ec07100ea0a84038801500ea007c2ff821b053541ee2fe8b589737030c05c82e697172e2c2e88b9aa0f301d4039838106f12b1603a807306fe2b1283bcad908d941d601380250609407e2fd8a448e2b009425a8715203e144a69fc381050e0b0469f8e4ea0e701d403b8294a0e309941c08cc920df0a8c830c0e101392aa62b2820915513db6476846b009e417260bc4850d91035e06c80d715c9230e4619060918f18bc31b864f0caa12748098f6c9187230c327865312a5230e46181d70c9e3aaa461c6550c9e22f2433c8c703fe219a432c8c303fe2192445c20303fa222a22cc459182e15f2836c6ad0f5d41ae75d8574a0d310442098b10a0cf03647e5506582be13b2831c6510ca627f2830c64f12e905363178635029a070c276505f8bea159c2f3505d84ca09ac10c45918cc2164282dc3bb0a1a406267eccfd0a254166130837a94970064525505785ee0c6a82ac40f1b653b6e2948eda9f6f3edc0144fbf89163efa689c43b1a25414e24584830d8d41462578f20a09f0884178833291f719fc33d829d11f54136013801f00320e0c4de504b8ca619dc28e868ca093146c2938188a08f1a1c34582a09f6b01047da50459eee0ebc03d504382b62aba820c4a71501152624d8559078e15d42118548a07f2d842918e5980a2133a3bdce5909321dea1b2c38f05e20d926ebc5671bad40f607c80fd0a2940ee29584d4a073184436350378caa0c7433f864c991318f4644491992320e3c4725035859209d2819c52909ad40c61e18574a05f006c032502d83fa07fc463502b8062017a814c02107d5020e016808281df03bc09f4107838e0dcc08347bd89061ef2813c59d0459409627c81888feb353c3fa5023805a017a810c10302a9405e00b901686cf0bc41b3501f8392061a80ec06d00d6305280bc02507d540560138025060a0ec264ecca3064e3272808c74f0d85403e1a988b2a01b07b4162822aa01712041da84089c3b0b0c7f78e1c8b3316644ec85889fc70ebc784469d8be23f8a250cf030d3a12847bf500988761c52803c2cd0461400e29d855296cf044c5b34fff88ea12427fac37f06413e4e1aa82f31f263fd27fec13109a53fee24184429ff3192c31f84ec9f2319547c84ff79b6e184c2f24ff586aa3dd2736ce6d09fd3fce0de81869fe317e430082e08347068c0c44fed8b421c427f5c1b909b63dfa7f4c075058a03320fac27104da07d42f24fe581fe32ca369c02f0da53f8e2b085e69a0314746804fe1865e37227eec6b700bd3f6e2b38a129fb317842224cb786520c9c65b4fd785de1a927eacb030b253f4e3ce87b3160a1d240fc8251053927861c089e099a333442c44fd1942609947614a138bea284a7e7c5ab1e9d3f3610d82191f130e141798e1586aa0c726ebc5ef1bad29362958a4c9b3f)) (q (ReplayFast.packedGroup 6 0x2a32354c47917f20d3c56085d1075242121facc0117de0ad40368a9f017e12041fa8bf90bda174429a8065166114d623c8055082626541728991092a14d43544089804e10248058a79080a11cc5fc8c0115e62fb40f68bef0ba2106c20b8b3117ee02241d490850f952bce239841b082e2cc45fb808907521f2c3b482390eaa2fac21581e70ba22fba001c1b700ae2a7c0018abf0d621a7c75481431e0e13640058af30532300255fca9f157e017a001c1b700ae2a7c000800300623c1c5f58f0313b216ac6008af388f20aec78b4ad380b22fbc03686b10ea62b3411f8bf2959b2fd40db815f17cd2b0654f8bf9069e3ffa510c1af054e0abc5108bf0957f104c5fe4aa79f962fda0d7cbfb035e11dc0e18bfe951b3c5c50ac69f1f9506be5fd8a9f142a2fb40d781bf037a07045468be6953f036454f4aa38bc21882546cbf517d22ccc15b832f15192a7e5158b30953b11dc5fd4a3f80622faa50aca150b42031c1168027144d28560d780c71662168474b822d13ba08c45f58a9d17de0c9450a8c0100da0ad45f38bfb147e03640de8b330d452a765f5824317e202ec0638f84951b01ac3514a7f89b62ff253cc489081129ce1c28e8294c3039c3664a4d88ea0ea42154a2b81c6106c5158bed205e289a515c41b01c61a845154a4781c60d3251fca0f141a11d423b8bf917fe139480545a58596283c5068023020a16943268f5f0cd608ca2d2c023059616941164a338ace2ea2515cbeb046e05a45f94a278836168458e8402944303940664a1d80da0acc78b4a15848a08e45f9833f17d90ec61d88b2e941302f405f861e93f71e1427a407f856a095c03f860e93eb120c82d49f387520d345fb49ef81b62fea4f3c5111ca1276e23c8bfa93ab090c5f549cb882e33da463c4d1149a2ba2453c8e3071e245a435c869071e21aa272c4df09ca3a1a1d9c8e1071e24520a9c3b3013505360a685ab20160b34118848915b217040e181531c7a414213ec3811cdd09e6453827d04f23022453cc0304f632823e2c95310aa044c45e475b89d6193235dcf55157d054e0a986358cde13b22eac49f0ba90dee0448c82869f0d3c642845317f50d3e22a844f17f105362d582cd091205342f78620829b0b342d584891f9e07c42f5862080b7016c1a7909100b60d3c846862f0c6e05341a581bf1646121c184c6831c89053602d834f029a0b7416d85fb0b4227bc84686830c6618dc34286530caa42244ee89d900e211244f389df02d627544e58309037e1b341a0855303ae400c4f983750916120c0c48a090bce27ec4ed85d106c2229a1a7c6550c9e0d3c780835d02c6425a1a7c16902ba106c623862f0c6e1a142fd834b0b42422214cc4891f9e16ac0138408812703ac351405b8caa193c02d835d05320a1c038814d0d0618bc31b82dd05b6057c04981d503ae18d41bd8ec9069e3a3480946358d06062480188c68127272c049405b8126091414c8071012600c416e82db00b62c1c366405b8caa194c0a682990892016c0b54449834e42721ccc3c709323cda14cc09305320e640b290928733091450e42998eb6036422480930062017c3598f290bf61a140fc82a3029a09dc4fa87c5053211342288635048a0e6231ac2dd089209dc3e2875b01b2024c018805f0d663ca414c89f50bf61a140fc82a3029a18d40b2844904ee1d6c06c89f5089a024c018805f0d663ca414c86510ca61aec5204635832211340c986510ca618d453c86bb882e0f9a31ac0750a8e06f45ae86bb03110e660c886830ca2194c32a863515e22bcc1d7839907de09940288a3f03263fcc539475b889217ec342809303f20a8c0a682dd04ee1d6c0b28157144228540c887c5144d285632986550272014450a4a218c5e18dc327865506923c048068a60942b1a0c0e08b6d03ba289c2a980d113ea120c519475b948e11242fd8685012607e4151814d05ba09dc03a8a270f8a06440c98a7f0a8e06f40c48b5d0d76091457b46bb8d0618bc31b864f0caa0d740af834f2006404a224c0930ca2193c20585c7089208e42d08abc8893102c04984130c9e19442e382390b422b02049c6510c9e17ec04986bb0eb61124205840f0c462b342e344498eb6036404986bb050a2cd4328865520fe0b6c2fd8449142a2a345108fcb0d721db4248847308ee0e945154a8da1361aea50ac6510ca6113450a8a2380a60fba50ac44d1442113c51186230c66179c6be44498eb6024c35d8285166a19540a686830c66194c31a85fb04ee28542388a8d08a2115458687c5032211241cc4a8d81b227d250ac0d90ca2194c0298ca88eb7024c35d8285166a194432985fb04ee1d6c845805308160fbc2268a27112703444fa475b91261aec14280930d06194432785fb0816171c311858b1bae2b345138ad308e21d6c59348938126289c13b80d113ea024c513844d01261aec1428b35029a09dc4498a1514672c642298b10942b1a0c32986550c6a0e640c887c491270a1431985fb0893188c2f34399888a3c2422480c90732061c28a46bb953e024c50a86bb01a209dc4fa84551536105c35d8093142a0344328865304ee0f9c311844d154e1edc23c8f568d77024c50a80d100d217ec34282a300aa1a0c328864f0ca60b7413b840b0b8e188c54f8aa7081e11e454d83e70b4211342368a890f6e120415c86bb1daa) (q (ReplayFast.packedGroup 6 0x2fda058c025015a2a12031ca9f004a02b420180ab17ce06e423b800108362cc2000c025015a100c205840909b202ac5f3806301d204fc5498e4d00023f72056c0ab17ce018c0748473090e12045ff8bf917f606e40378a9f152602ac5f3848714fe2ffa002c005090e2ffc0558be708e606e45fd8a9f01d2018c2408bf900de1a8a002cbfb004a02b4201858b0802018c54f8bfd14562cc4079814108262fc43708e4d01623adc35b8bed00be001411140f3804a02b420081411c9a1adc0a280f2815b04f472686b714562cc40568bed01622fc45fd814593de3f2c7f68bf68163008c05882bf021102b65158b31027a393435b823d028a2fc405680b0828b105c5538bfa827b05145fa8151016602c45f88a2b166204f4079414181562f9c07484d9028104f6165813c82a302ac5f380e91e0d05160558be701d206dc78340b181562f9c02b806301d200940a282bf05820af45f68bf517de06dc03680b102c23c5a0a2c01d035e400209ec01d035e03340558be70046283c50681b903622ffc5f481d9020a01f4116410993b6409c60040b19e063cb40a28a19189102ae03180e9004a283c50680ff0202040c5f4806b015604f40848c0105860b3c16482cd17e22fd45f78bed13de0d8402c80b105662ffc15a8bf918a211ec3ac40b1821202c46004109820604045078a0d1c8e02ac0a88bf1057e2fb402c813d01fe2fa40358063031604240b08f7a831703fc5f480ab02a22fc41608bf5057a2fbc1b082bf17da078c09e80cb00c603a40128f1f1d82096c0be85cd0ba213e480c8bf882a302ac0658103020200940118a0f141a062c5f6807d08120544117418b815602f400b823d1dd62cc209ec0ab019603fc5f4801d03662fd4515849d05962cc45f880f3847a2fb2058ca0d141e0404081818a815700740d780f3019a02c45fa80ab17da040c0808025141e2834724841b166208fc5f9833b14a103ce0558bed02c203cc5f781e308e602fc0588bf500b203fc5f4806b00c603a4243848109122ffc5fc8c01036a13ec2e886cf084e04f41af87c913e62cc411f823d17e6296c5f840f381fe2fa407981b504dd03ce24080ff17d201ac031847301562fb402c82551dde1224074802317f203cc13a835f18a209ba079cbf908e601ac03180590d9e04f42e68a8f01e613ec137c48717fd03ce2398025002e10bc21683a9089a2fdc20b83ea816302c424480b1020604045078a0d0316009405882b30162058407f8be901562fb4012810102060aec1378eef071a03a40118a0f141a2ffc0798bf918a20d845f780b50bbe19342758a7881e72fa40799019088a147c28a40f380b217342f080f317dd0aee5078a0d05662ffc23d8bf9056b29e4365875a8567139c53c426f8162058407f8be9036602ac5f6805900d6040c0808063141e283412a8a9d17fe2fec23a8bf909ce062c80540b18162058654f8bfa81633004058814901fe2fa40358063036602ac5f6805902121b3c09e802502c22ffc805840517f2105c5fd84fb08522fda0b0c0250dc9042608080ff08fe11f45ff8bf91ca6402a058cc0101fe162c137863b0cd619b40588c01071a009400b80230d262ffc084848320a617b434485f51dee09b2084c01d035e03340ed854c816303fc5f481b3071a02ac5f6805900d6040403180e9004a008c05a8bef03c60d840588109064e1f3412d8bf304ee17440b08bf91662276c12a8eef047a05f45f884f9200a4062137cc0101fe2fa40d9838d01562fb402c806b0206040403180e9004a008c5078a0d0c9a159c05a8bef03c60d84084825b0ba22fe44ed82551dde05f427c8e39028f1a4c5ff410980d6018c074870d1e3e3bbc7bd817d08fa13e47288bf8816b09d4637826e816306cc1c6805900d609441b08c4906fa235479686091e2d02ae0a386e880fb169c2d6864c80c712944c88a0f141a018c5fc807d18020aec0558bf480fb0094011807d0b56177417f8a2081570a9c4c8802304562fec0318bf90902129415a8bef0bc6264405a80b1015603a40128a0f141a0c9417f834106863d7c3268be7080212dc783840b1c361b8c2268ece80c712944c882a70046107c4ca82ff05662fd41a080630212300415a8bef124a17d4363822c821300942d58a790966169408442b385fe12944c88025141e283415d82b318022fbc2d585df14433d7c53c406386be26541928991016203a41a08be7147e2cc478386db1d82018c244848718022ffc15a8c5117de0dcc5f4406393220a9c012801d035e03345108063180216ac2014a3f97f602c44ca899106822f9c19280e906723c1c72686b708d6107c0118a3f1f9e300251fc4a5002e008c30282b5151e2fbc1328abf043a28fa4cac991054e1ba6011822a894b26441538023045626444ca8c01056a2fbc6bd82bb17ea0dcc5f48025003a005c779835f01d206bc192834117ce042425b8d151ca22ffc5fc8c51094a1ba24cac991054e008c813499197da0adc5fa82ab17e2007424e8bed0572122460046cb890a177436546a988162a7c0dc81b503762f9c5f48bf500e63f2c35c876d1582120424e8bf107eb057c1238bf283db015423b8a9f151902260448a0f141a13945ff81f117fa30040f68bef056a01b423c8a9f004e00641fa84031fda102c20d8bf7166201543548b39095e3a1c2758be70372) (ReplayFast.packedGroup 6 0x155c2c749f38226065a4c8c3e707da013471a45778aee2da44c849ef8a3e17f421b83d308dd187e30f82410476347a4edc529099d1a6e0368f3a84f31a6c13c8c0693ab12a45b0853905ca0ebc0ab87d29397157c73e4995a0ea04ea4c8c2ef061d2356398831081e70d241a582cb01e51f2618d863f0ce51e7e0b983668eb7155c1cd4759894e2abc2678051075a0faa3abc2f318511d160a787df058a3d547ca424b8e02092a38dc247172d1c361788fac8d8b3a0c298812d0d8900e601c83c920220212375c9530dd30d644f846e1842e086c2fd8f868dab0a4c37d46cb9a3a34d41978ca28c5b155c32f862c8d8f0bbc662418d8b3a401a0c3c187031a072428946a9979a11445e546a79746335a34dc07904f2327c13f8cba8c3f34b41228baa8c1f04ec200460988aa114c6f545e381be02822efc0e31831177607686d281fb03f471245ada09e41b42c845ab8d563dcc1ba45a785e63e4451d45a599fa28122baca7b041e06ea2a6c0f9031114d607c81bd0311141e06f84eb80920272272c13b08090836343868b041a2b4419044cb8bd60a8c2428c56894b17cc65a449184060cfc188447f8046005c10c447b8bea09941c082a288cb1dcc124442f8bf2384a213c67515b50fd630a8a64874f0e1417c832087370f1c2ba437d87c2339a1a1c2f306aa04b418f434185e60d54552433f96d215e219cc14f0576089c114833b07fa0ce219dc2f306aa2a9447681d507410ce61aa82c3058b013c022816a858700a408f8fcc85770bcc1aa8e84856b01dc241839a8567194464d426f9ab6156c3cf425597c62f943498bc88457129c76d422382262d2c265420d87aa0f942668f4a83db19547e341d987ae40ca0ddc5ff0b1106be1c38a5882331b5408c41a384a60d920a8c5f504ca17aa0a3c43b0dd505061068137064104263008f3e8167192431d8346815b11dc0dd875280ff0b3c232400b88ba3b1a002c0f90345000e30c861f090a17aa000c003000228ac59880e717e20aac1568bed17ea01fc121800517d5000e0568bf114562cc411e8bed015a2fc40018a2b166227540f28001017a0422002c1e514562cc419c8bf3048e00145f8400394562cc4001800b17da01fc19c8bf3048e09145f88beb03ca001203fc001017a3daa006c2f51fe9002e0008a2b166208f4059400380fe2f9c00080cf017e28ac598805517ea06dc0068bf117f6000c5f6832f0472002c5f54003801a2fc40018bf514562cc44658beb0062000403f8be717f606dc0678055201a2fbc50e869f157d00360018a2b1662090c11e800d17d607945f6400d800202f45158b31047a08ac5f6400397ea00345f68001017a28ac5988bfb00062fc4121871b17d5000e5158b3100fe2f9c1928002801b0c9403f8be717ea06dc00080cf017e28ac5988055047208f45f58bf117f6002e00587531e2e1a8c3588f2d001a3f2c1118bf70b161c42005c00117f601fc5f380cf14562cc4036800b17de3c1c6718e4d17ee1adc7e5413d8b0e2842059c0e717e101fe056807f17e102b6073800080ff28ac1fa8b308003000403f8bed145608f459840ab8a0e062203fc0ab17f601fc1628bef059a3004065800113de28ac5988fed0b422fdc56c815117f102ae03f82a7058a2fbc5fd806d14562cc42d08141015a2ffa044c0530b0e294c1d8407f97f6168404485a1035e122461a400194562cc45f8800117da1684055400197f62fc40d78255000211e423a8c0117f20b0c03b80cc80032fc400081d3180100065f8813d03b22fbc1588bfb153e28ac598805500fe01b478b8f2d18920c9412a8001035e02cc5fc8077019a0b045fa832f17ce0554273814681672fc409e81d917de0ac45fd8a9f14562cc402a81ed00ff09540ec8bef03c628ac598823f17e62fc409e81af01662b3416080cd03a60b7c03b8c0104ee2fe42e8807e84ab07645f782b114562cc411f8bf317f62a7c5f8813d00aa11cc243848109122ffc5fc8c0103da057c0dc8be683db174403686cf0e8a183a0ecca2b166208e45f5816117e1062e15e82e682c30af46464145a01a232c151413d97f604f45f68a2b1662051415e82df050a08e45f54145953e074c600813d17da162c0a28ad917f201bc15c8a2b16622fbc2e8815117ee0eb438884051ede032c5ff8cf30bd214d45fe415188fa103c84f4145881604f45f681d318020ae420b8bfb17ee05140d78ed517de28ac598803317f62a7c09e8bed08f2054403b80cd05822b4c02f415197f611e454f8a2b16622fe41a783a90ba210ac50a8756828b121c2408bff17f201bc0a0c41717ee28ac59886a903d904f62c58a2b01562cc2079ce87045902c60328b1d0d35022604486a6815b02ac2438a0f141a2fc4056840909b2139c2728be7028a1ac4754822f045a0c941658143036e2fd2056cbfd08262a7c01383a7075a0ed45fb8bf908ea27747a78bef210e3002055cd4913b22fac5fd80ab048a2fca055c325067e0ce45f3800317e9018e1d689ca800b0afc353400181562f9c002800117da0cbc5fa8a2b16620c940d783a3058208f45f840018b422fec01280ad0806102c0558be7153e018c5ff80b11662000405981b117d2105c5fb8fcb0d721db4248844d18960d3a000c025015a102405580b116622a7c26c8be701d204fc0008e4d08f21adc6008fcb1396)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x78c15882568fff17d42b782630bcd1f9e1c0826513f11f8e2428fd88163106c51385a1004e02c405e822c8fc301d46a947dd80d627a23d5c4db01dd1e7e2ab82030af11d0e3298a2c8e5b0cac5ec47219ede38ca386c5ef0c49174e23c8dba8b4b0e747798ae28aef11b46748466891b11bc2ab8eba88df155c81840138e1a174c009848d07120e141c0868b0d0a19fc344891512c6212c4ba896f02e616944a581130aee25b42df846f15d63f22237c11309361c743928e690dea1ddc4918a430992107c03c83bf08de2c322bbc557040615da2d2c6e90cce3b842d29015082e3dba2d2c667094e1692386c013070a22ca35dc1c91d99174e2e9801312e9174e00985cf8b6a25ca2d2c929208613b22d1c4a7099e410429fc3ad1edd141e2538aaf160e0eb4267450581c61a82279c0152051131e2428442897f16d445d43ab8aae164a1b3c0710535065e1d082c11cc905be3458e8c822b009400d813880270eac0cb816f0cfe004c08a86f1159a208c1b38efa875719fc1c0801302de065c25f8389091a04545b0810b0de22b3413b830d0e3a1ccc716885512d6208c1d544bf85d60bb41778c3111990eae0b98f5b1e9a0d9e61883ad1ea906961288dd6832f004c5b081570c761bc425384ed0a7a25020b7c385002622f408acb61021f05944f840138d16004c2a9410d82e6126c0cb4013870206940ed852f091a0e241c2868904ee141c4f8835102ca057c0b4801310862294489890f098e044c24d871d0e4a39a437a877709fa0674264841f00f2114c71a890c802709dc1c28389091a05bc28389f106a20e0429f839d1d9a14f429784d90d12043c3d588490fca20f441c87e30fce21142d1849b0cba0334086811500260d941d5836709fa1e24390872d1ea2413c101884f0b6221321d5c65d07120e04344870d0fba1a543cf86050dd50d9e20f82510aaa174c2f588508027197439b873b0e7a1c8439687430f1a1f847a8904f09fa1a540fd82030756173c00941979cda0d9a087c1971e66252445684f30b4605cc3c1810f1a0e2dd435b8b40832f12fc44e88df0226065a25fc2f1071e168c25f81130a0a22c22d1cc5918fa313c5a780ef082627ec37145079c5a215445e896b12a623ac0b989f314363a9a263c8cd16ce22920d2c48d0a5e0e241c282770dd206941a88e2d10aa22f44b587c5032f05cc0cb41a58dd214fc0ed853d0b4614fc29e81db034a053c263816a82df09dc0b786e90a0e38b2111c0c3029e2b345b086f102ca0eb4111450787020e2424681d50d16154c29e816f0dd20e1435d850706a21692375c2db0c49169637588bd12d61f142d245a390460332283c1d50d16154c29e81db02de0e0435d81a5029e05ac3ff84c7898e006c1f98064898f053c1c084c7058a01840208f6f04520d1428385a28fff076c1d080cd1e72008451346bb829e2b345b086f102ca0eb426383a11fda3ce2263c0c304473d5435d41a5870205941c48385034a141c1d08ee905963a1417f909d1a420a6a0d2c165029e0e241c286850cfe3ebc79c8f471fd204e484e8d21002a069414d416f8d16076c2a9853d0a5e0e04246838903aa13641c28277073a2c7459389f102ca057c0b48b6102dd05c644d883b0226233a0b7cecd02de05c441e889d11be236c08985a482e30e3c6848df11792334c0778e4d0d6e419c6f487110b6a214c11188ba827b014c09e416f9d9a243c42187ff114a244c08980cd18ba2d5c62a8c8b098e0a9c0b8816f142d2c9e1ce8e2d11d62c9c0b28b61071e1f1463f4b27871e372258ec48d071209dc1a889f112d62c74716817310a92c8e3d58842963b0e040ea839d091a0e247668d0906a227c47a64b199cae423a35dc66f1dc61aea3d5c38f10791bc62538aee832f065c37886ef0e4239a43d5830c9283165c38845a5969639da246c68b159e12344ba45a39dd20a6a246c3890702168c33384af1f0614e424645a38d160e041c283890b4616944a589731166212c48a81130b8227c41a88f5d0e461c943d08777161a132431385bb12820e6c4b64b0d92820f0449945a5895e3b845578b0d0b4a1d6424083f90e21168e1c083890b4503ce32480f28c3f187c5c145a38d16168c2da8acf12e51f4e25787d28b471a2c58c85a3086e100a58cc68b159e2c562e089728447247411189508fa71f4c2894b118a7238ea575c35113e1123624684ec8fa712bc575848d0fa52c3684084af1dc22abc49483d50b4a056c2d88f6f0fa51e7e48e88e912d21e7c4294187830e1462583c121025e00a238ac6531f7910de21b871491f719e447d4af58a36400a579c5ef1fed29362278a4c947f18cc51f4141870a0502444ceb3111102de2fc80b695b70344811450785823b220d3c1a70a0d14d60cf853495a717bc81c4ad180d24072566c4a7207d2b0629184d6957f0e0c7ce4aa78bde3d62552c5fb1f352a7e28d8dbe953b17bc7c7456b85fa15aa546ccc71efd2a162f285eb0912354253fc2170436079c8234a65809e3a020d2c2bf074903be0d880ee810709ec04140ab839203e40d280aa94b7144471c4a598592178435a4a538c7a34c251fc63b0c9219042724a3b859608c2331c6630aae08842c94a2b8cc2413a510c3c50ef528762958ee0943304bc1ee84d2942b089c0fb4a118c02298a507c5570b2128363298af4940b) (ReplayFast.packedGroup 6 0x352c5ed8d58974f2e9c5f285d117ad2e565c58b949b4b2e845e985d11795366e028805306452f066f084131781357e3ca876e9ab70f147978dac94f729ec7aa8c3099cf148c5778ec5108634525d4c4311c7514662548ce7075e1462594cb290ad22ea267ec1810051241e3038906874f0e141d3816517c1321e0fc828097c30e141d38be1041e321c18d812d19f9354e03a80710172030c17382a09a272d846894d518c4e13226a1c07500e20a8a588c5f916210e9e107860106420e9c3248efc874f083c5f08321074e19246cf4bab94ce27564ea86f093b7129c4ed44bd897a3eb2588c52516222eac71d4d3f8ab6181c2c84aa18bf601d45504b8187862e02698ccfb1a5b0e7403d4d1f8a3a4202668ca8b16e92eee345868919a113566ed84d507ca3d2a5cfcbbb178617445cf4d07988e0e441524c018a46341c26b841d1a252aa61ef8aa918023b6a689c5231436341e68b816b095a07540aa4cff870233fa680c55920d533fe18082611c9e09f42a64cfd87a60be2676c5ff03d933a628881c91e292d5e56083cf040e2d5a673c4a91eca34020a0c20f07b60502671cf1d00f5336e1018e4296730be418d43739672062c1b94cd9854638dc1524cd7844222da663ce9d201a33ba662c6770a362c7263ec23d1b45304610181ff10c115d632a8c7c837709441404141870a30442ba81bb0c920502660c40519530edc2674c3b8c9632a252fc55f187504261c481088a3f036c7b8408381a2020a0d7cef1035d0b760e382dc89430e0452f44378a3e10da021cf19002e353c33f867d0cf219dc02080431e8903c607884a08997132c2f342c38586086a2d6c6610b5932ee33c8ddc84df181c13745a78caa169a2e9c2af0ba530360388d3e918f3e9446349bd8bea41c22bacbe10ae9048e77a89bc822f048c08b4ae98bf628320c3c187088a03245748c0c996b01441f7494181862502654c2f7024a0df417c43cf87ba0f3c0928e0b1a2d329626784d70956049264ec13116c106be09a81af2076084c64e4835906a16a441842e9851e0ba2099ca6f050a09f208bc387022e0c8c09982f899473c1422b4ca1829230ea62acc550539327e06f82a0993b082c705419b82da066a64dc187158d1d0e3008742942f157c33584a7159a1bc41ea8a1699270e241594c7f93ba31fa646c227068d31662598c5899170bcc0988e14990b14cc3bd4c838196102263fc22d057e0a7263ec3871df131be2458552826f04dc03d4c678ca219d42b08f4698c327747a785e698bb052c1a24c598cde3eea62ac50b0541314633784a71111313e282816a9877158c3904beb8cf22faa575c67915d530e65638d010a3a40f47f94c2d8a361a32614c02700360862606cd010906061a604c157068907d60fa85e8830f12a428e818701f21462603c6470a252226329864d0cfa134209bc86f1111049609b8124980714a460084d1099e0f445834c018a5212ac7058b0707c2135a3d3c29d0f4e0a825ffce5909a12ff656683eb0de101fe0ed807e824b049401447cf870a0bcc7c483550f9e0c6a5fdc3811fa12a0e2588a8297f304c45634be78a4a2f9a485c8d7071e242a5fbc2a11c821e9e025821a8a031f6c1394199833214023a4c79b0f4e1d225fac1311859271e12989c697e70df40144bf1817a389a229c45317e211442278c3897e3373c22a8c3a8d531aa459eccc1089e115459e4453987a37642298dd08e6f398439b437387120dca5f7c29d054603841734bed8312153423f800c8f671ecc3d44aeb8caa2baa5f5c5270706330c2138e6297d33c4c3cd4be78c0207b25f1c655070e109a5d5c43101be15dc5d5809a97b314942fc8e3b0862037c50585771757006c71c4ba3883e02da543cc9911ad226e0268a0a86e7180404c82a286c71564211849b078e226c74887990eea0d8c7154185883e357a046d009030a2a1c21d85ef06e61b542f48a5d011a336252fc2651d86054228bc51706e6402228bc5f30876051c2f4856714bd041e5438d130c8e147c21d8147020e145a4ccc98f1a8626625c0c3c712592dd62fc8e2e8e5b01c484e80291c1610ce1e889da85bb0dcc76641098bf602641518b3905b60b7429681ad13f2042421a848308661cb4552800d06d91cb601182611f41062e073818a8d531aa459d46cb8d961cb464e8ca489ab135419041af826a06bc325903a93c708d44f14b6d8bea179a5abcb4b06412d366338b4d047231825a7c08105052d2e3258d169683146c21344d58c96135259cc389013218041524b35825211aa599c23b17012cc62e58b2f8b8a2c9e3328672963b17ec0f64b0d84862e62575c37f085d2abe1358e4e945b33fc676832b192510562ab8414944f14ac26b4a1b81c6225c26b4a178ca219e47738ddc9117010c0324865911621924fdc5d11b4927e60398d9a8973154c28d8523097127ce341855293d31a4c6f8407d89a219f403e450d8a1a120c790494181822b141d0491587020dd2489c7950b25243e2df88cf8b7a261a44dc4231abd21464b0853312d5212e1c7891c90933c6c7db44b7960e134a1a4c2f306aa0d2225ac4b7096a00a21ddc3bb1f211a9e5d186a7181a115466d4845870a0c72421c1c30aa51d46690908f0b1118b61018da10c5910563d087510f5a15e420a82390b2512160a88485142520ee48d864c9073)) (q (ReplayFast.packedGroup 6 0x15f404087a5083a1c6459b8247050515ae6ee8c991106080c42a893d0ad62e364a987c5078a2dfe284857c8ad7326449e8f0d0ae6085c1a885230ad6251c2f183c30102116460e841314362cda2b5c5230ca617e46018e3b1086076c50d801900460bf440085c7013615a42b58af317b210c2519c5b71465218e10181ff10c50d261798e55069110566d684150ee92cce5c68b9d16662dfa5c6c241046e09145c64e3785fe3ee221ac5f3017e10d42bb4deb8f3a2c120bbc177087d309e24c84ef184d1c862b687209bbb32644c34c7598ea133a5fac7db18592f662fc8deb07ea09a471b85e496972bac2fc8525161e2fd45a58bf908fe2f6471e8ddc97e73c542bb4af3965215a450a456b8ca619dc2548bf315e63a242b58b0695e7194c33b84a917e60df417d8b289467234c56948c9919222e20a5c1db029512d633a8a32854319dc25a407180ea01c415049d99be605aa130c261209926f67a789d90c490eee33a83bb15a5052e66285fb070a365c1038a73023e04b458789bd05262a746308e6f068a052c6f580cd050a2bca737c1d5032d395674c834a9c533514690493f878a0f0c49f4bf38cee194c25484370ad62c1c5f9436780ea0d9a6f6ce551d25299655f8a649b7318e46dc4abf804e38a24fac9f5157d339e54e82b4937b0dfc4de4cdb84ca36ea4fac26b02450f5e1eb8ec515de2b044fa8a8b08d130361eb8e6c811b10ec0a884a10c8e0232603c2651fb6185c6dd4c0196c23002232c465141d26f62358f6d05ea373a0e3ccc9038e016c5a041c7838e26f4324801b1cdd1756009838a890b37b466c447b8a66175219dc34106760b2c15d443f878e13220e3c47b137a2a644f08cc9181a005c0e381892092121429d843f180d32d61df8add19ce25d2650c55719691d7e327875e8a33147428c4c5986a6336a255c02518b110ce25584328e5b19dc33a8e5101e903c602b80f08a2f0124396407d8ca601f2083c55f194102360468517020d286e0b18a1a9cef03e47f9426f8cb209ba606c0e1181939be0a88485088539b656e8ce6959f146c5674bef97de31fa52fc651094e297c0a783db01e6352a6f6c0491bd912de25384b69ccb148c2d14a7b81963a2a079c6470c8203ca1f2c3e507aa29ea0c3cc9b158e2b741d7818694bf129c820814f1ede297c1ea8d4a9cc7129c337814f1e4d39860a78a5e9cbb08946664e598bfe0a921cfc2b9073d394e34582a49c8b26f4026847a9c7b07540ed83f4837f05ac0df81549be7038c44b4bef93ba08945f74ded985a13ac05e82749b2f0d542984a15844e285443d8c8902963ba2684d0050c49310e0cb8344963f1bc44ba4a8d9f3e34d22d3c1b9151900266218df31b2e37b46848b1f001237c2265c263099512d625a85a69c73195452447d58faa38d237cc6f9107138de21a80cc96ab047c09680288e931d245aa4bed85ea0dfc7278dab17d938b64a38985084625aa0acce4102b10ba602582e89c5702042118d80996b19841108fd50ab9288e65a8a230641389e395879d194d1bae2fd86ea9c4b1e347084b0d97ca0c4c5864cb78b6632da70fc22f1a72415a6eec6251ece0cc42388053192d36667a28d991e2114561678514934f18ec31e8ddd0a2926664d389989c2b098c61641f3878e07ca709c557073503f601480fd01ee13b2705cf7d013537ae1fa85e698bb351c2a78a5d18b9145676f8fa70a29377616782c70bcd36660268d989bb71bc44a94dd99d5a326a6e7ce4f1b5615321cdc3c71c3e0e6a6dfc6b51b770dd41d18dab86ea071c7274233819608ca553c027154d36a60b78406921b229c1e28f3291b323641c7890c9b333d1404f80bb1d2536260658e5c8ebf12c43af4d59936e181c4da4aa78ada2a9a488c8dd071e2442640c0bf01920772616d06f0539269e61689a713651f4e29c87d2969704c45a549a787820f144d34c2d87860f144cf4bdb8fda094c4024bd78be638ba387c6750e1d2ec633b8c2c96972d2c18e4ba5880a3dbc7fc4b3b96762f22553c5ef154e17925cac6f1075a2ff221cc67d0cee19ec33a807b208a2f6a14ac43905290e561ca8bd7180a091c5ca4b979996371c1978d6693f72e5c4fd4b9996922e5c11d823d177a10345dc4b4996922e6420884131b612e665d8840d17592d265cc8bb2967737c42078de886f70dec2068ba1175a09ec59d4a839baa2a0c0144b3f95b2318c547437b97622cfc13d8ba4869f0d3c1bd8c808e2b19d42b3871491f73ad447d44d587fe13525a3cb47046a2d2226ac2d101990fb601283ec841b083426a4d4b899e1a1c2c44d239d8e01ec7598ea10a15346e469836f151d26864d0853313452e5e68d8b97082235da68dc413081a2e4a669c01b0809333e6eb869d0b8d333600185e6996f234c2cd8a8e992f179c2f4807705252c365868c97171208f46994b0d9aba2c346914b9f80a20fb25ccd0551b7927ee5cc8d79081e360a4b8c58712e10e561ca823b047a2e7a1cac3951b1227ec6d54395847e0e525f2cda9170f2e1c11d823f17652e1e5cc82471ab92c265848b871fc233325c3c32b064e334a584cb091ae50ade65b8b87199e0cbc6b542b185620ae415b8d98937f26fc4db84ef133925c64b883ec97b711c457f4bb5850a3bb25cec247048a08fc68d4395872a2ed42e88b9c800300bc016800097af) (ReplayFast.packedGroup 6 0x29dc2e0841b0f6604e403f80cd0592251c2298165069e1ecc35484530896057c1ae80010d4e0c941cb86b101d63b34754850f1e0d04e600a801d0fd2209c3f988290272044c1a748678c46154c293868b0d0e38ec2de907f042e16dc2eb8489096b38f435544398a223fea14ac295205a224214ac20310cd054633c8ed91a59048e33c8c4700ca02fc74f8438811b15846cf8651070202341328a1302a20a540918ef3182e2a6413e8c07123612d21a1c34300c922661c78a2a910b173c2548ec503aa345243dc7bd0aa520de05f80cb0bee0b7c31246f78702099437b47cf8b7a16bc56c42118422082401440018002017a3d9c0f31e010e462de85f70f6616241c886248f672344312450b81be142a3bec99b0c0e26723bdcc11116a07f443e47518c8a19fc19046c196662e0a295c053009a3362256c52b158e33e451384ad1b31182630486c118811d164e2822111f91c366e18d6f047e2f12136c26d1ec50b5e26f8e4884db16ec10b82d703ce058473f826d1f16185438642d7817a39fc16b41af87b606ba362c8d31a56119a336c20514d9197e2b58e1708510226279901714960222301c59b06dd16ce4ee8e5d18c115ae23a844f0f95031e06380bb05cd0a4614882e0859740346dd82cb19dd14c628d85351f310fb60658fee868336ec1608cee8453005c1f6419d908610c42a940f3833a03ca113cbdb106d052e0608b431cc503ce1a880f305e6052c337865f0452190c32090370576089c1fe8b548453197c0a580f305e619541a88603045216bc2af8b251e8e1d5c55585b30b6214c4028856b005108a60a580f305e6195432f860306a20d0415d87cf0d8a0dfc114465f829603cc2bfcf930676099e37489748297099c6ee85af0296099c6ee85b512f915ae2af82f3041623b450a45318a621a2465e42678ad6099c2de8ddc8a3317dc19c426781e60d442b58c99130e17dc133833889bb2bac4ba4339880e0dbc6844267870a083c29840f39932052c4be88cf19323d8c0a58c9912fa0ce4079814b04ce32644be85ff06a213740a78e611cca12ac3a889d90cd913766ee8267193224f44b0851912a6260432f84dd09de149428d894712d60f0464244dd84ce326427789810cbe13744a383c10ef614bc2a944dd84ce076c0ea8c9909de260432f814b12fa38ec29784dd0efa1eb472589850ac22a741fa82b5151d14660a58267193225f432880f30a46172467d85231436172455489610bfe14644b585331b52283458b88988a33148c0ea88c703b62b7464d8c390a3215fc673426784ce25d23a0cb1913b119b662785888c4317fc2b282090b11175e64f8c548b870fcc58343d78cde38da1a3c5251d8a0f5c42184350a9d03ce0798c991ec503ce079856b067316bc6ee40f38ad619441a885c30cde053c3a2834701e637742fb85bd0671170e2b58c99130e170c80285bd080d170e2fb85bd06de18922b5c14b193225f2218cd4717e50f8e58b900b080a0edc28943bb8a46141a1ccc56119990d263d985d6868f1d1452f4339895616243a889d88543012c44242679e4a052c4b6422589022a120fac3d307c63d520a5c14b033b3264411414b833a15cc786814b06760ce47c9414b833a2c3c7868c990caa0d440a581f514e60e143e7810b023e04b40988531004e07e415089b91bba0eec112817792a626140bb8946844b149421782671ece166c7a941f582963c340ce82f3193215cc1a881f5044a3a0c362815710f508b62db8740844b261c2b9822503f21a2c18c85b7045a27b426b85731332254c4b08985128e05d43d187771cb624f2116c5b716961a2c61489450c62012c50542259466261a0fac19d06a2052c17986550a6223b455583430cfe047c5798b29076e00a20a5c19d1e1a32641a881f5045a29cc08581310296377466289b9044a15ac1cc8946844b17ec1038385161e0bcc32a852517ce2bac1338db9137a3d9c1a38225059e3d4a0a5c5730296261a116c1f51e1a32642b98c29190608b2133c42f0aa617e433b8430845b29e42b985c3045a1a1c7338624845b1b942a9422585e63eac1a441f59e1a32640ce857306a214c44768aab0d120e140fa85c304ce031c112815718850896112822c84cf1a2c7338e7118de18820fac19d06a22aac29883850d161a244768b0f1e1a32642b989d10cda2dfc0fa89a7181107d63458925004e099c2e18b8d03ea184c59b41f58d1207d4738900508852e3634584350aa631746a382df1ce124964928c0896ff0d440ce83431556047c14985310d12402c2f54b3798ba154a336c19d06860d44555811f052614c4344866d1e192746555811f0a620d0c1798c3f05261a24336c9dd18c2325c1128e3d000515ae4db89d11c2626aa1ccc95307322582116cf4f045a0afc738428383ca26f2114c2291d91067664c8823193222f478681d70506326442a8f0d040615ac4a987c516fe261c2db8981033a2c122b5c4171cd90a0e64c893d04062e3464c8203127a0a0c6ee85fb1e1a21542b983510ca6148c531891f0ad6251c5ca8dd9078625844b5857d0a6605cc24f8be88ad7148c601884305fa065c2e3866d19190a0e64c8f0d1bba15ac441820310aa0a0c4a987c5166e2dfe4a383c716fd2cde2db89810aba06763d185090dea0efc0ce807916e90a0e2b982171cda30342f183bf128e))) (q (q (ReplayFast.packedGroup 6 0x606043888a82ff021c20684131ac62e3c028806481ff359c07f84171ac62b7420d8b8f20ce1ae43b6856b1aca402c70d859b089a35b423c87ca81ff299c2058d670976021c20d8417171e358c56e8a1d0066419c70d84eb0d663594229874b01fd04764698d6481ff0ea41e440e1a0fe299206ec0d51eae0212067c47908ee35b47df8d6a8073115401c40918a6a13e428884291ac9021e0e880cf1ac6024405c80bf010e02f41d28d5501c62e3c6b481811ace2b6c44986b10d7209dc13f827b0e8e1db468e8d4d143e1ad46b685cd0bc229346b240cf812202e405f8087017a0e946aa80e3171e0604449827704fe09ec68e8d4d00a6343a056c4751ac902460718b8f005a35a46b380911ada11e484c4091889a021c6b384511aca11546b183af087233ac7f185cd0f7a143422d80b9017e02f41d28d5501c62e3c0c080911a9a0aa413d80cf015a0962067c35f06c214546b040ad87e21c2a048c44d08aa1f8c1d78d62810f35ac04380cf1aca0ed40568c1f01ba03846aa82af055235b46a687e30122296436040ad9ad6359c23b80ff0d861db405640ff9ad6021c0bf80cf1aca03fc0738d5481ff0ed415782a91ada35343f1844d05aa1eda067cd6708ee0604067876b0ed21a7c3a687551e5203fc6aa80e101ca047460f40ff9ace0ab415782a91ac235b46a680ff183e06b421489e509f213ec0c882dd19d503fe06e8b8f1ada06046b380631ac600cc22783a9149a0f2c1218748819f06046b380cf091e11442278c1f1ac603846aa82af01fd021e04381d181be307a056c1811ace033c24a40879ace35ac23b8181019e01a40438cad00ae06e43a986cf0ece1e4c247844d08a2359470d84f90a6e136c6b4408780d2359c6b58477019e02fc05e80b901c629845c78d5500aa081c3ee80ad19d6021c6b040ff80c635b2043c0ff171e00b46aa81811ace033c56d86b30d723ca43b681d1010d081e0c08d67019e1d9c24781d18a3e11546b681ad80c6358a0c0cd671ad2104c0bfc0e3171d034e44980d304ee09ec68e8a591a99047656d8b8e810f021c042827b0322151c6a640378c4216fc77f400b8cfa17fc00580370b0e0a2423840378cf219d40058d7b021219fc33b86450c8218e4321844d0bfe09dc10383d907a6341c3fa88011032016408e82a50fee21bc01b8cf100ce21c444f81b5073d047633c86751af6206414382351059002e3208d9f0cfe19dc33a81090bfe04741518b21084a002c07a411d8bfe19dc33a867d0b0e394423341098a5a0e24328870f013214b41c485ff03a236546098b7316b20f4c08e81ad02120824108817f03020fbc71880cb181e158c710410982120dca08ec11d0ac716ec7b1411d8bfe304c1e9852d16b20474108837287df37b44f78cfc811b060c046437b9f1a31521a2c7771aa1081e32885890cf6193203fc2070896081c03f893c840f04e41a880010aa61a2c30285bd0b8216dc1aa8345040e25f21a2c2f5158a38f41a242079e9a26042ab88eb0b5a247a09cc1390002154c28d85270d161a1c7628e3b0c46158c18e85350b6e16f41038e4f1eda0d1624485aa840f0c6c18e81570962081c1a282cf1d91081e18d84b10b8216f41f78b2d040e0dea1f7c39d1e9a0c6c18e804f0a1630a41f78e1b0bad158e2a985b70272000428d85270d1638ec17a82f30b8206341ce8f4d0ac6006c6cd8e1b091210247fc81570646142c2ebc9470c121c322b1c00105e6154c3438623031a18fc2e082f50c9616f409c85270d1619f44f9839d1e9a158c524861e8ac70bd417b8e3b0ac504e600085530a4e1a2c33e86871c76058c1cb8139008a05a418e846b0c9618fc17b86230b7a38e42b1cb2d06f71dd42eb41398aa61a2c09c800080ff01fc1bd43978a0a04e21bdc40b0896158a09cc16302d20c8a03fc5530d0e01fc031840b027101fe000840b0aa6149c33e8ec51c76142c282820f0426112c1cb89710c4612c42c085af0c061d5c03f831317322c3203fc40b0a36386c2448623169227ec1cb868b1c7a01fc2d586ab1e9a08f459d86a906f6221a3bace3d2069189e17a8dba86830bd41a045638816158a2cecd831b7a08f45ee44b18b3a0b3474b43f18d3e2b6a1cbc02119ed0006000844b072e07e400085530a4e3b1471d84b10ae6266445e83f1104e216c4cf888d1c7a26aa1f8c8bd1d8a38ec00084b10ae626641cb81f90aa6149c42f83f10eea10fc31385090af51dd64c787750f4a1c9c188830f01e60bb4479477582ea11bc4db861113690fc63ba87790f421c9c1f844b1917a3b141cb81f90002154c28d85271c7612c441487bb12a6044c42d83c110b11eee76289531c763b142a9851b000220a443385af072e22444cd87f30f7638ec4c688251c7a3c2c4ce48919c7620a42d783970c0a0f0441389a90fe61ebc71e89ab0ab619642c74867935e268c1e089929053154c28d896b1d8a0e5c2a985271052217e755895290531fcc3bc8fa912a51fce0fc87270f660c42258c99910be270c4d9849b022613243bc872706220c3c07982ed12090e5e00083970962158e2cd85c689630004225c60319ee27c433384b120c90e5e2d780011452154c3438001027316242b18cf68003018c0ea85530a4e38ec433851b0d161a1c76281db091200046a18a6f019a0b242eb40019c3612240ed840b0bc6) (ReplayFast.packedGroup 6 0x35a4261803d081a01040258b8f1a3a419c359874b1d7e0f34101811a8107120c0038c69002233ac076800f183e35a4043809b1ac6020c050809f1f6a064400d8b8f1402177422186d1015213e452b40838136358c0078c1f010e09dc041801b0082012c7848b8f1a3a173415a82a704be35340f082570e161a7c04240838136358c241800718d2004467580ed001e307c6b48087013a064450086d1015e06ac0528aff09f205e405481b10da6020a052c389156235c204dc00f183e021c55889d308b63f8c36f83891ae102168338d66810732b40ae8b8e8023003c60f8077000e021c0418d6b090614440e480cd002206446598ecd0046005c012810508d6027404d8a5b13c2118412e838114ba0b0457e87a68023359c6b4800f183e020c6b584830a22315c6b1840d000e31a4261803d0392021c03b80cd010a32b40758a010da21b5c383874f1c36279c22683c9002202940d086ba814b1734153835f04d2096c6a64085810635ac0078c1f03423f92041c00f183e0684041800f183e011c6b4852f000e31a435e845d08be358c81984c30aa62172041c00f183e359c0238d6908ee001c63481910d7a113422e8d6309861034041848f0ed61e0427b40839ace35a40078c1f0322107c02386bd08ba358c206800718d200f42268f3d08ee05b405380a501b635540ae82871ece32b46a68d1d09b607842d384a30331003e04280471ad62e3c6b48007010633ac00781911fca05aa041c3b501a2001c63481930bba020c0678d62810b00d424080791ad2001c6348d67001e064c67581bd02ba32b40428d6b1896279c2888bd70a95021606a847709b602b2023cd69000e31a45c7802f1ace11dc84c4039875e337470d4035810e0d32007cd6701aa001c63480351ad2011c6b1840d0986279401c86bf001e0462023cd6701aa001c6348035008e35942288475010a1b0c3b68492808f0eb46b48d67000e31a401a80cf01a635ac23b80dd213211345c78e1b008e106466e40d3819e0eb40438083069a2e3a041c077000e31a401a8adb01f6113470d843909f2020c67540cf8816021c44b812a815b01a40038c69010e03ac0dc8a93054e27e2041c00718d2064c07686b10d6602bc7948179000e31a40c98087036a06cc6b58d610906306424e80828123419c7d9856a80a3358c6b38d69081a001c63484c3010e2e3c833811d0d721db42b58d6500ee0ed4240900b0d9a166c2db8d6d08f2147c3e58d55089a0af4170905f0889001e00381571959001e6b38163171e014407c8ceb000e358c5588ab302fe419c23c86b11ada3aa40d484d901dd01460038d631ad2021c028840b0822222c5c74051800e358c0be8091010e2ac455980511ad6070c2a88d6701fe058c5c780ad02fe307c23c8ea309d635b45f387870fc2112463a851680a3033c6758d6909b61eac3718e4d0f0a1adc27884bb021205f4048808715662b6c60f8ea300a213aa067c0071ac6033c6b58163171e359c23b817e819f05f40e48cb30a9a359427c80071ac6058c6b3865f171d01465f3909c800f02440038525099a0eb420b8fc4800f04246b38007183e03a41d6805102fa0244056844d08a2359403b8481186e386c20b8711022e292c2008a170fa502b66b4841315b61ae43b686b31e520344247847908ea35b46b2807701a6033c6aa40079ad205f40438ea309d611742268d671aca11d40b18b8f01b2104c056876b0ed21a7c3aa902b00be34740038f67051210ac031839481d30eb46b4808701d203dc07c8cad19d606c40c08c1f082e081c09f86e30eda02b444b8b8e815b05f46b3808709d635a406c8413015906061d6841701ee32b407c8ceb036203a46b48207027e393435b8163171e2b6c2098d6682ff05f407f90671f661f2a056c44d08ba02b424740839a9a020c6aa417d83ae0242095cd67171e104c6b440fb95b6034434b40918122358c20b80fa8123359c0488d6b08ee35a40ab8cad09b604ac0dc8ceb0a6a13e429b81630f222e3c34f9066825702446b58d691ace055c65687ab1c9a1adc833810982c62e3a048c16302ae32b46b38b8f20ce1ac47548747012233ac07784d9021103fe043844d08aa13ac60f40fb81f6358c6b48181171e10444cb80fb1ac6021c07f89f11ace222c084c54509f22e3c83386b10e8e10a46b284830dd903fe6b589f11ad203ec6b1816302ae2e3c656841109b624ba07dc05101fe2ac455989fd075a0fa4226812b19d6042408b802301d203ec07b8cad02fa157c6ea8edd0cca26c46b4417d83620eb456c840508063dbc5148b3f1aca136406584731ad603bc27d86db1d821d540be842d06be09d46024117822e01444fe83ad07d217f4043908f05f238645f0831b1d461a2c83b813d8b6216bc4c3411780a20eb41f489fd003e01d400e907318ca353484785b117c22b14113410981fe01441d683e913fa14b483d80ff00a227f41d683e9010e0194084813d075a045c0bf8d1d010e0b7c06587110b62223c0fe88c482ff2e3c68e82431aa904ae043819f16b903fe08584bb1ace35a407f8157195a05fc0d68b8f01b207441d68131025622fc42b820709e21dfc3c18ea90d6e03bc56d902b1b220652103c4d909b610042438d6a83a306b45c78d671ad203fc0bf84bb1ac6047683386b90eda1adc3c184f10ad6136408e41ad81fe)) (q (ReplayFast.packedGroup 6 0x16ec2c380390a4a2dd414b868d1ec6002c04f40398bee00042c380390aa201fc31280ad176a149c291851b0d1619f42de85810b76010404d835d03aa021c2fb8651032e0cd419e883b1c9d021e05685bb0072146c29180010b7a16bc2c3868b0a4e17dc2a8807f0c4a010404d81d506ba0c940b2815f0b322ed42858505010e337c766893d15022b4428789fb11a6101c1588473128e1aa41a786a700ba024a04dcbb50a16141410783130d3240141ba8aff06aa3d344a3893d12a61aa462283c10826379a020c5f70b5e00042c380390aa201fc31280ad0a4e142c28d85bb0082083c8028aff1302033c0668096808317dc2d780010b0e00e42a8807f0c4a16640568bb50a4e142c28d85bd0a0a16ec3d981d5008203b4043893d1e9a0dc45e08f3911a6114c4d040878d160dd41bc8303209101060cb894706da114a01cc0010b7a16bc2dd80ad0bee194401c8625008233ec10490351e923d8c62a80130c0501062fb80390c4a00042de80410fbe33da020c0010b763d8c15080390b5e16f4282804115b204da020c5f70c4a00042de865116f20c543018cf7043e154a01cc553010e000405685870b7a14145da86230bee16bc2cc82e900822de414690051f8216042dd86511ec6153c04d838b062e0c5418c8f9302d600e4274864c81372de414690050b5e16f42fb809b0fbe100a043c0870b7a16bc17283e2810f02b46be40418cee03d476b8fc310da21c43eb881d0fee206478e8455165605ec03680d500b2281a000c5bb0002021c079835111da3d34020839d03ae025c0ea85af015e154c07485bd01ba2fe429c8f9681bb260405685f7019a2c4421840cd84422614716826e815f000404380f306a223b47a68041073a075c04b80ad0b5e17dc34585250a36148c2a8831b18f60c8c70f8c731f0201fc325863f148e16f40ab84850d9607342768273048a08dc5c589be810f00040ea80ad015e033434585511b2e01fc04385f70b7a0e5c2d7819701da057c0b283211ff20372066c5f70b5e154c2de8487019903a60568cc5074e338c67640af800216bc2fb80af01a63d3419d8d970b7a36a2069c679013502be3458d971e9a021e17a8531001900060ea81db03ae16bc05685f7015e000431285bd0f66154c7628e3b0d16146c6398981010e350c16d8c7f14de11cc06980dd07f603a40a781490052071430d815f0cb200ac003874501da3d3457182eb0c9216241df80f91786378c84c8de481f31df46ac858d09361e643498bc081db37346e38bb71b92104c3be40e99c66162436f82a304a203a4303898481d319644c2855b0692163a06ecd2b147e1622069c5bd01b9021e2fb85bd0c4a16bc04380d301bb0e440ae8e33147d034e73382bf200a1a642f185f71f0216bc069835d1e860ce2069c7b301a607141bc8a8d06723d0c7a640d38f661d04067c453128d000600080af8bee16f42d780af0a7a03367b7871107721622057c5af0b7a2c5a056c7cf151e41cc71e40a998fa2eda053c04900960032052c6511395027e2fc85870b5e18c40258e0a813b19ac33385c681371954647409781e623aa048cae7068d021e8028fc11da9015e00f8075002a01dc10e85f50bd5010602080571ae6024404b8237088e3502023c0870082015c1a881630122055c584813111d223ac1a889f10b6a17042dd89111216196c4868046812f35cc11d8dae812335cc11f8bc8810f01041a88cef11da11ac6978ac503ce013c07c8029010e05845da828501764174170826d0312188c7b4408780ae0d44043846a80830d441ce804108d6015c52888ed0106021e0b18be481070dfc0b083408083021c1a887b3073a29446c480570bbe07041d182cf0582010403285b9010619cc2e0863b142602446f788c88123361c11d8dc08107021c5288d890bbe07041d182c10082019416780c30f660e7404885bf042e30bc79e809f141631340eb80830b4901060208045053630bc048c86106a621a2043c057178e0b045c3408593e206fa041ccf50129015e1a880571e02020c4658e79057e006400f802716720e147334083810640341a880571e02014467780b11e9a2f22041d00d06a2015c780805119de091c7a68dae80af0d440428083048e091402b8d32810b2c9c6a4408381620d445d982411712015e5938d3880a30e7474e88ec808f246479988a7122200f62778414807313848104035882e34aa017c04d13f9003e0098e58800f359c0078d65000e358c01a8091171d001e01a8b8f1ace003c6b280631ada11f40038c69005e42646b44035806a106c0038c691ac6003c6b28d67089e35a4261840d0072262462384688073358c0078d651ace35a42068007089e40cc560898a8023122c7b9400f800e003c60f8047008200446b1845d083200e2008c0570322011c0088ceb007a35ac0038c6901da35a450080510da1015e0078c1f008e010401e8d6b1ad2001c6348087013a11746b38d63081a130c04184f109b6015a041c00718d21dfc028cea91fd6015a023c03d008e35aa01ec007001e307c041845d007a05ac273805080af0574656403d8106003c60f803d012e11740088ceb076a358c6b48d67081a1134035815d195a015c0d8841b0d2233dc6aa85d31ad900f60038c69001e307c041845d1ac6359c230844d002233ac076808715622acc0a9800718d2) (ReplayFast.packedGroup 6 0x1fba055c5f51042030c055806b00de201c711838100260354406873b0f1a140a070c06b00de03843dc878d020e248c2818057818602ac40580571019041e067880e81c32084037806d01c2206c2ed88350b6a205a070c81b104201bc03685db0b62205a02bc52300ad033e06785f51042193c06180ab00d601a43f288110a36298c0f687fd0fde0da439d86f51486202c7588ac6819f206c067881f102233143f740cf81c2033c07ec3690ff90386037806d0e721ec42d485db102e208407085b5106103862d8882081ab030c05587fd100e20441b48be70fdd033e1c08821018602ac40f901f0a362042061c1d7102103061c787fc8173248c1e38ac88157353c6c6407d85ea0b2a038c07500ee030c062861c8017004c73d86f116c22b34038822b07aa002c09090730bfe084470a80288017148c0388013001608ac378801d13aa3b1c05282b280e301f45d580ab1ca202ac03b807d08662eac5668b610de2002c00984a70ca619d405c866b0ace1c540388edd197630ec18240b98156007456c40ab801601f40098743014b19e4696407d80fa007458f84cd1d4a25d44c3800b0026194c6988ae880fb2d844ba40719c8215bc067406797ee0a7202bc0130e8600741598758803b00745338013094e194c73d8a19082e3b8455a8add1ffa1a1c02b806700e20fcc25b862119fe01f415280a509d6199c3358f7d130d01f62858a7e80cf129c50c8a671cf6418420b8ee10d0e002c009814507f20fcc55a8add00ae386c0908ffd003a194c03386670b7e17044f880e10156354c02680a480cf1ecc1ae898108a623040c888ee80af129c20b8ffd15ba299c009806700ae16f455080b880cf009c033405780ae105c7708687094e286473d8a670026354c03e8c2d04c602e61f984b680fb105c55a8121094e3ff400e800b0ca60d7433385bf01c1019e2fa856f04c603f202bc929130d01360148ef320b10076533800b0026129c33a867b0c72190432286770cfa22247708ec700f63a8473d804d09d60074152404d8cea19dc76380d5003b1064437400b803a002c05c80132082322c243804d00ae0ff4033867b0cee3ddc693901b039e2ff411187d480cf0ff433784a70ca6390483f8d45076212da02bd041090e194c2d184030cfa31da026d041090e007400580b900ae19bc253865314ce0fe41f981590c821cb47bb814b1111007600e84170099007600e8e7b017219bc00984a70ca62ad4267812f0d0e19f46a18c2d02761f6c583404d803a4104243800b0172004c2538a4b202e13cc1d68507160e00a47b7868700fa013466a849d054900760a780b90cde129c533860113b61bf41f0801d02ce02c41a5401d8026350c00580b9094e18d41d6852f090e3dbc1f5801d0cee1cb47bb8067053a0b1c69381cf0fa900762538653003a2ca2052c1070909002e05c800b1862398405280b9001630c42b284a70cde2aec1ed8aef1a3e056c79380c10b85029605c800b1862159425380a4801719f4320800b0cee02e402b84a718a2133c763807b0e5a052e0d38eb28237383c41f410780322fd205cc6e9163e0bf417986450026041c1dd80b9018641f46798a0c820f041c17e82ff0296046a083c2fd05f6015c00d80150026129c5ff86870a5612da02bc0570026194c08384cd1ae1041e378826680af17d4009904b020e015c32484a706fa17d470d85e500c62ad207ec5e7098e17aa02bc10705fa0bfc00985f500ae350c01483ad1569015e083864901fa06b48398056835b2ad408382fd05fe03f433a83e50435041e08386751862053c55a841701d9041e33780fd0cea30c4090856d0ac215bc2fa86750026129c32980e11a862c1a07ec013191500760128017003a008c337811f160e06b420b8e57045207440f08167020e03f20f0c4b305fe008c0798a970149074600b801d00460744005875c835b008c00e8025160e005c33781f903c2059c07e8417020f19bc24384b305fe009400b801d004608a4255906318ce041c5928cbb035902960528f7483c30f5c01280170046007433780fd090e3fb20e8c65103ea160c424409584c202520dac1b50f8d07168068d49053906d62dc86e48367234c23441ad81ba1cb447d8f768157056c05584ec835738240f78a3b122906a6257891a8343129c55a853f09d9067e2c28ad7042d06762cd85a109a906662b3859b1c361792091c6611225010e40c8043024504761a9811c832b0654208840d17bd06566fd841317a106461108353000d06262028407004e08ca0c0c3c71e5e10fa0bfc5cb0b8e1844667417d8d120e140ce417b969a2d1c121823d18bd05e61c2847e82e305c411d823f16c505c65af8247195505861988f6d1769054e0a9823b1d95054e38d8006829332fc5de413f870a083c18d412b8ac22db41cc8a0906f5047617689d682370eb40144119803e005410a41178a460f3c65241098aae31641018b6a820b387c00340ff8226080c1888491068a1c9207dc0f306a6236a07cc5610cea346c3af8b3e81eb149c64940ed8ace1c82074c0f31df503761da848120361f4206ac6771a45033e2fa84ca819b107468340af870a2d5a056c5f91751027e04f86150dd5027e1c08cda813715745818d3e812703cc80788e08123299c0484087840637aa020c525142100e60b88310800302b42fb86510002)))) (q (q (q (ReplayFast.packedGroup 6 0x24c59a89870206005c0798d8906a20e742358a5106fe0bd406a86730c76047c60c8dab1c9e373c54f80830a22154a041c103002e03cc6c480930d920214528839d06a223b404185ed01ed0356081801701e60e741bf8140810b0d44081801701e60e740b1846a802f024c08288bb06a2021404f801702d6106c0234085813e00f400b809301e60d440b1818f01fa0b841f6818b01ce074c1c28341053e04a43e0867317ce18ec3e481a716da02141488a450eca1b742a880d5039a0adc21184fb11b228b207ec017007a05c419583291722091c6ab401782ae005a07bc395010b024c4c14017813e005c0ae835101e6021200bc10501ee0d440808017063e03f200bc0f702020d4400b88450207041407ec0931175005e01180170db203dc0818101004a0d443ae847f063a160433f864d013e16c42df86670809027e4c3809381fa195407d80f306a2024c0ad810d12a6027c33c837f05ea11ac4768cc70a6207543468427025a154c58e8ae3015626140b18dbf1852296c6778341059e0e52086c0f306a204c4600409f807a03f4049815b013e04e40a58961123e0bc40798f4d03ae215432e80fb12fa126408680d5198a220c0ff85b7160226020a5c52f1d2a214209cc03d0126027c0ad81d7123e03f40798f4d073a21541a88c9d159e07544a980d51d9a05cc086852f02721a3c686409f812603f404f813112ea03cc1a88d12813f03ec049897d127a03f432a895302b2027c4b08f970932052c33b8975168210bc4c28b7d128d052e049896101f600f44be83c501aa2144672812b184e1dbc4c089851cd22b4c20f81e8813f03f404980fb007a25f449e895302b20f1432a80f306a2052c0ad8cc501aa126c0b382f508d6027c0858f371309059e4a9849b0bf625f449e83c50cba247c1788d01130a19d42178947091a06644c0415b812625d20a5c0fd012603ec4be893d12a605644418baf0f361e8c39986f512ea024c44180fd01f60d440eb88550296247c17a846b11da2bac085812d1a0a251c72780810335052e0a5803c82b300f41c3838506fe2154441891f03fe2ebc6ad879b12c225d4399814b9d4e05b40b98f8301a904be1ce8a510105024e04983510b823abc33380fd020e16d401e80f3025e052c0238407162e00d40c48d891c7627ec49f83270e19053e35080bf080d052e07e8eaf0c7e16d433385c10f7e05166408406828303cc1ce8a511b1230645f88626825f1704499809306a217042da89370aae3abc333892f01fa041c49684990c7e1efc31c80fb008e04bc085839b125617e45f38e2315d61494668817d086e2e7a097c0f306a20c7c0df81791615024e2e080fb126a03ec2da8eaf0cce256407e8107129a18fc079840b09de024c07d896c8257198c6af8dac81fb03f42e087b281fb00f408280fb06a222d445e88a90b6a27c445b88af0cc632843d488610f3a1dc42fd846f115636b445685290d8903ee2dd8097800225d201ec09701e603f401e80f311ad03a6476816119dd00f6079803d01d203ec44e40e9807a03cc07488a2807b00f404b4121870a0b8201ec35113e203cc46e8351081600f4023c6730c7e14140b1831e807b00f41a886730cca18fc4f8840b01e6101c58b80351b522bd418e80d5008e14cc0ca4093808e36a4585403d812e03cc1a88093020e240c4a585b5120219642dd88ff13e20f1401e88f4820f2b2c098863d0c7e13443458b0a820b03a407dc353060e0d44049867313e2199408280fb0a360f8a082c0f301fb170447440fb81e60d4c07d85bb11d103ee079835306a20c1c04989f111ba19cc33288e511ae0354299849f0cae18ec31f863d11c603f407d8aef18020efc085853503aa1e7c316879b05de39a43ca88cd1c0e2814571841f0c0a239c34485e481fb13bc51040e18caa19e417a88ed1b9e079c54140d581e6237c4b480d506a622c44b583510b6a03844b3863f063616ec1c28965194221e206ac96b06a2035433940e19d5e25aa06ac96b01aa25942dd896881ab25ac06a89690b8224c206ac66512ce155c333863f03f20d4406a835312aa22c43318ca10f5221e43ce83850af20c741e281311291035607988de819f38a415240c38442021c101824a81832b6454740b9870a0d6c08240ab8516341203ac6470df5005627c801d002a01d476880a7826202ba03ac17309f200741c280150262322c7a6839d015e1514685401581463bc45a18ac5100a1fa44178173002a0e1400e882b0a66397c3c7873d1d4e322c3fd4015906601dc00a8075003e01cc3f6821903fe33845a2822705c6188c5b840a3828206bc0518b43158a0f7c3f687e920e620bc41382271005028e09883db0146082c1098c6a81472eec106408d824e3462037c6a1068501b605380a280d70cdc787406984ca0234095405780d61fbc05587f900ae1fac034806d18a607f4384406b81561fe402b87eb104201ac034806d06b601bc37986ef0dfe1ccc75387fd190e23b2037c06f00d601a475880ab0ff220841ad86730cca205c110863f00ae030c0348927063e0e740608d3905423082055cc99104101be06187e480af204402b8001103d015e067880f01c202ac06a806b00de01a440980b900ad0356410864f00d601bc03485030f161d8406a8d710a46204c561880a81ab01ac03785030f1e1cf41c2838101fa) (ReplayFast.packedGroup 6 0x14272412b800a2ec2094c0050e1d04860028500823700145f54117800a330a086c005085d04160028426820700146ff4101800a33ea07bc0050fb503be002813a81cf001410f40d7800a390206ac0050d19029e002864c8133303458a8c0d12e9024665b8d1a811f025c4c34077877e39b2031c0050a8100fe4b1803f116225ac64c88df12d200042da89650212259a02dc3c500e101060028040807f25a44b585c112d6041c0378071007e0d6c02d89f112aa04ac593896680b7008446f403f92ca25a42dd8001138100ce2b7802304d60c0407381471ce50046002837f0cf200045d8857517d900166da8011006605a4002403381222bdc57d800500c6106c5788031881a01c2008c05b0d021892002c1031b6a016c32886850c9e1a0432a80050b6e189400884b113ba03bc4ef40119b6a016c34081030c4a16dc18486330c9e070c0188011182a029c1fa403181ee4234002c03f0206016c6da84170d02189418486510d0a194c32a88c3020a0014015803300621b8452082171a8a01dc6904005820a00fc461810300b636d42db80d70d02189418486510d0a194c32a810d0d623aa400282171a8a0a0c06a8d2100ee013c370407780ee02640478e1b1afa150c1fa40d580b628f411e8a36800b04140818db500b61a0431285b70ca21a143278655000a0354077c29d05290016082803f09b2230c0818db5082e04041848683146a293c0778a691896072428880050c610436081805f8816017a082c103082e043402d810301ae102c082876b0d3e017c6da811700610436081805b1b6a16dc34086250612121c31989dd059a17ac0a68c5b1869041602d810301ae102c08681050206102c02d8ae51d1e2b82086c05b0219045e340868308ce230c02d86510d0a195401580330dc2069c520410d95be08f455b4105847a2ae47478abc807f016c6da86810c4a194432a803e82030c246da805b0ca21a0432a84e70c4a00fe0808299157e00fa081cdb500e2040c082805b0d0218940319068820b040c0388db500b61a0431289ff081a018c4fb410394060c243288653090e041458983ad144a25140814105a12a01c2081c5a1007d04062448a54807f00fc08089df047a2a22080c24313c500fe02d89eb152208e45564031806227dc01f89de815f03946698064806300cc0188a9a814f076c4ba405b812202bc16082bf0c6e1a14327865501ee029c1ae805b15da062c1ba8f4c81ef18bc31b8fe6815f399c02d8e20814f1954327835d0f66194410b877b1529028e30389ce8123193c32a87b2802b25d4048835f1046005405180a71105028e051897d128e208c08b8023003221540ff8081130e39b41df80af052617bc2db89810aae2c146c087a5083e1c640dd85ea815f251c4c281871c5a0ef2048c35f10460e1c09a8975015e0764256401590aa0d7c0ec8ae7012239dc00a896a80e3040449b893d00e216ec49d4071926a01c400b80210b1603dc49d88d70442040c582879b0f4a1e5438284648207005c010893d03fe02e44394071926a24f44548109150d01a60388381030601a207bc93b0bf621cc49d85ef127203dc49d893d010e04042dd893511ae026c49b4101927a16d449d40f791521a1c344893d0cf603dc49a8ee5127503de07b892b0bf224ea07bc30701ee24f44318017127617bc49c81010d5e0bb454341018bde24e42ac844d0ae61a1c49e83bf17021d6449785b515ba3ec423d893081fb162c2e240f78d1224f433d8687203e24ea078c3bf1745039e1808aae81c314945ac40838372020a06ac2c91b6e2a8a061c6f9189101be0378950817b0e0c4fa406f80de252a043c5c1004101be4a9806f0b8224b2037c001129a02f406a80171932253c46d8221017222b4101866104ee155c40480c3010e0174380872b0f52092404f8591055e0e4c305806e81ab00044a6887501aa22b44a980bd129e15743d2872718a6326446d40d5800221d44a680bd129e03540108ca111b503562e08952817b16d44a9409f802e39d2049ccd71139015e02b80f0810b015c351408380ae2a4a037c05705b101462e380010b91008632a806f0772006c1798021004e0ed4041807b109200941db8b29027619a41aa80510b8e04fc28c408380de0ee41db801b004a008401382f30caa03cc1aa811b027621245948669080e29ec47680510b8e04fc2c2833880df0d54041806f017e100405882ba81070bcc32a80f3107e020c0428e470b42322452981cb09c608b41d0815708d502161ab8cf705e6171c201813f106d020e1ab898680a319a42cf85c8807b34e40e24017813e03cc1a88017020600f45938e1e807b0d44049803d0c7e19cc4c3403d86a2005c079803d045e024c4c385b10b722cba01ec103070a03cc00b900d06a201446778083007a009c0f2831f010a0ca47a6886b017a055c13c40bd82060e141c3801701e63a8c05e80bf01c208c2042c01703ca040c1c28027070e0d4407980510106024c04280d516b63a8c05e80bf0462261c070c35113e216e420040d582060e140498880810b020c0798017201a362c1208d248107040c00b809301e60d444658e790032007c01381211671005e0418103002e25041a880f3073a23b4235804f023e15a459a837f05ea19e46c48655013e16e4332864d0c1e12bc070408386a2040c00b80f3073a)) (q (ReplayFast.packedGroup 6 0x25c4a9897d1e8202ec0474101864a3d3448f888301ee068c1b28981034a261205dc11b064a3d34441894703fe2f8c48f83c7130a0bc40a5408f961e23aa045c12b020901f608981908017261c005897502560402005c0bb02da01f44c2898702c2023c4be83810cf2022c6778251028e251c2ac8b5312ea002c3dc8ae9135a3892045c0bb02da023c4be807d130a261c0ab808b0f8a051c0cd89ad12a6251c21f8e6b1c21022e4c383810cf2022a05dc98702c20e041bc825106ee0bac638808f12fa01f44c285590cf225d4005814715d223e44d689470846176203ec98702c2055c1c0826506f206f45fd861320f20fd4537807d0fcd022e574897480fb099448a830307020de425080bb011640940be8ef280d70dfc035807c8377261c0cdc00b031f063c4ba410f887a2d3a00ec01d021e066a0d7c1bd2049064e61e8d03032631e2087c0fb130e00760878ab5082e24a40d78667003906be0878b610b9d06b65ea84fb17bd068629189728337002c4be419980de3e5c0ac84c4832f260420f8ad3130906567a08981123e06540cc8197078e126c653879b10aa002c4b08e6902e614cc27f419992ea14944a3419792ea148c4a94195825625d208dc9750236261a0adc15b0aa5055e0ab89748323126426440c5819202fc0628224831f00044be418b8d2a1744140415d8ab2220c0ff89471c56215209cc13902b9037e06f897c830f042c0bc813909a105060a08b690cd901c6207807080bb01740384183882201c20c0c41300e105fe27c8e92807f10ec01f417d888200fa0adc53b007d04e628e803e8257146c01f4125895e00fa088c677007d039e07381388113161c04440698be201a2086c0171ec1027e330809e8207005c44c40f7802e28aa05bc017049902b600b820081530dfc7cc409d802e02a203dcad5138d01461e18070803b05940af81a08017261c4ba801d0ae601ec4c280f7007e002c4a38e2d00a22e544a94051813a01440ba87a30ab236043bb89751f5205f40c989c8801701ec4c280f7007e027402881750f3639a44ba801d0ae617e42928553015a14bc005895303d2107c05b83ad1321002e0058a8b16c103de567897480f702744ba8acf00f502764ba801d00e20efc1e28dda80f7014403d89530afa25d45b0810b0cea17bc506800b0de2129c01f8051003a15cc3cd87a51cd21c64393810316de38ec1e8852f113638d420f84fd0c560c3c45e8125013a03dc0bf410392ea002c44186750bde283456685230de200742b9894710f62ff480b84f3154e1b541bf810304a222f4706885481e315ec3bc86291b4101ee0288975003a15cc2be879b1cd2171c01f8ad3083e07a42978e3b1c3501464ba801d00f619d44c385ef03fe220c009812b021a0664028407b930e07e40ff888300f6037e10188bc80f717ec4ba8013025600fc00589530936007403883c5130a3cdc08587510642003408682f7128e38b455280791afd00764ba8183130e062c4a9801d159e00fc0c3807b128e0f1c07880170816136465387a50e0a037c297807f0aa61a1c31282d3049208840ad88ea81bf0f1c65387a50e0a1e6c7348f310936005c2a481e909fe261421086750bde15d442a8111032613d422c878121321dac12780db092901ee2fc85250b6e38ec5758843130214bc0cb8b050f3639a40f4841f08da01ec06f857517ce15da078c953093606042db8e3b130214bc582879b0f4639a43bb81e901e23ea20c0c9530302251a0c5cc9d030f261c00e88bd030e06262db8981160a1ecc71f418782162d844a98113139104d60eb87c4803b261c0c58975159e00fc0c387a30eee1e6c0fc8013003a254c24d8203117a16dc4c085570cb21a94175832102160e6c7d48947077e149409a8188830f061c65a8ca70305061e4a98987030e0fe44c08ca7077e25d44a38525031204a4009818b83fe220a0c4c0b7159e39420c3c75b03070fe44c0417d893607ca0b0c1c102fa30940c1838102fa17ec0c389750002040c09588bd0702365c1aa8f8902c221fa0c3c1c102fa0b6c0c18ed712ea0c1c1c085fb000201040818ae912fa06241018186831317ec1c0812b0206010400086f71a8a071a0c3c98510aa254c6ba894682fb25d40be8183838217ec0cb417d8bf604042a8807f0c49028e05189cc82f312a401f41718cf20bec05340e18a4a04a201cce431ea200e2059c675021a0e1457585f301c214941aa81db1c76210c1fa815b0dce065c05941678bea159c12f8f8d0c2e0b420aec513007d035e55f80d70585056e01083f90afd05661e0807082af149c0808986829b13bc038414b8e6e3ae2059c43b094a17a449080b2828f01044ba4141840a0c4209fcb7709f62f2a05cc6871ca5026e00b895712c2257c09f8959028222bc04385b511ba256c11080b910ee07fc0a5809b0e021ea44ae8249141e17bc3b940b992be25840a088af010e23742da895b044202e20a0c95f027e051c0a0413f827e25820a5c79d0aba256c4af81478b6a25820a0c96112b2080c00b8141007e052c0858ac700de044c0eb88468283256c4ac814700de05340858d17092e05020a6c9590406005c0a5c8d512b5051e4ad849b0283325464c88dc827f16ec4af4005800a3caa033c00500cd04ee002899481bb001406e4139800a0b5a044c005011104d60028d708263) (ReplayFast.packedGroup 6 0x340c5de81531b4e031c1478ed3187a371c068802d0f9a3f7c02f404b8036377c681806100a6012c0278bbd1ba230f40c98c7901a21772048c0010b72006a047cc910001006e0008b270002377c00d8bbd030637444f88d2a803702c4003808f003634ea047c00113e2053a00dc01b01ca023a00dc00100ca006c4f88404811f08d46d3408d8f520eaa045c005003a34ac660408780ea22ea040c5b9000101f6000835b008d01ee64c800080eb1704000406d835a2dea024cdf509f63442023c001009201d400b804912e600042e0806d00f2011c5db8dc70302372203cc011073901de4f8800080db0004036804900eb021c4b9406d80da01241d9406d800200442e0897300930004024806b00da0e3403a85bf0ce618fc03b8cef08d60dfc02780ab0a62034a03bc00100ea01ac02485b91a7217040368919002e001c11088e880eb0004036806b0022005c4f88911008e041c3398f330cca05345df8d2b1ba601c46ef406d800201ac4f886730cca01d40088047073a005c0364075883601d400086730cca27c48054075800201d42df85c100d6012433986651a7218fc31c8017000e371404e829105c203a40f68845053e15446e5812a80eb00042df85c100d6012433986651a7218fc31d863913e204bc1ce8d890d92249c1bf804f00ea035405581630152154c67485ed072a260a03ac00100d60e74493837f0ce618fc298406d976e37240c18d2b1b8501ae1ab80008093000403587c9070a3244476839d0b8201b417086730c7e0c7c0b1804880db23b41fb406b800227c433987c90cca36a2028c6730001012600b8bb71a6a090c6d14047808e0d6c0004047808e000201fc1a915c5008600085b513e2101a008c00106fe0bd4562867900420d6c5858e7f023e0c6c008820f1c3216142c0875f007e2fc40488dbe807f00041bf82f5161619e4010853114890046000837f05ea2c2c01080110a62000433c837f06b62cbc4f882f506362c74024401180020d6c339800106fe0bd4585835b0636008473f8bf11b7604b4055803f00222cc2024c553185206d201fc2f506fe0c6c010812f01d1004631280010cce180a002c001000a17040d04005800214a400e868b0d0e3264083803f034216ec02486730c7a001400883eb099a405c55f80cd037d0126000801d034216d43388049006a0042024c0010b6a007433e864b026100fe29189730002007434385b506710056459896f02122382008c001002231b4577801d002a19940a240158002134c0b2867280232bbc005cb1500010016000801d00362ffc00285b907ba134c0278049017217041f68408800b00045ff868b0d0e006c00e800509a6013c02480b90546100420282bd017e16d4173400580022ffc29185cf003a34aa000c987012e261c0008005001625d429185fb002200840a881ec8023005c008800b92ea0004002800b123e005445e80770f6601b2008c8bd00f2251c4be8051000a002c035891e800b25d40eb888312fa01e44a38001003a026c32d8855010225d403a81ff00ee00fc4c2855902ea05746c087a5083e1c6400282810a5e094412980111e46247a01fc97d000201e44a3898700ee07fc2918105007e0dfc4c0891f1942005401088ea80eb25f403c894712ea220c42a8081000222f4102898700ee01d41288e0d0e261c5c3cb87630cda05d40cb845680eb01e44a38975110622f442a80810f6600044be898700ee081403c8075130a05740c387b480eb000403b82051bae26042ab81411b02042c20f80751a2d01e64ba80010132007421987c71c7501b64be806b81be1b1a01fc08115a6375c20f8251146229f2008c1750f361e943ec8719031500160bc81388003261c008800500de22f401f891f033625844ba84990cb600044be806d0ede1de43998fd70e4e155c2ac8981130a375c1288a3900d63d32036c9750336258403e89c880d700044be803f123e001445e80f3196100fe037800b0376026c24c8883000a22f40088975000225f408d82050f8a142407884c8802300140378975026a22f44ba800112fa016c4be80df0311003671380f6800b005c00689530022251c4ba800112fa066c4b083850016247c01f8985020a022c002819510aa16dc56981731f2e061201fc65b000225f42fd8559007e07b4088836308f6053430385b7130100fe09585330a9100464ba800112fa066c4b08499070a002c5f380e103ae04446a7898510aa156448f865b0a6605cc6198a7506aa23aa006c18f110600340ff8011123e00fc4c2806b00f225d42fc8e2f1c6a0efc20f807b02e900fe008806f001a17e433a803f0aea25d201fc91f110607fc42a803f130206542ae843512ea1e6c3948733020202cc475403f95a6107c01f817312461e242db879700b615f2035c88303fe01bc008891f04a60a0438987970aba05d44c085b700b5004626e800d811e025c4be806f128e220c42a83c7010207fc0cd896112ea196c24c808d00da0dfc17a8011130a05dc2ac8d1902161e6c006846b0d4a30a43e1806b1d7a288c58d88eb18460cb46054011811e025c4be806f128e220c42a83c7033625844ba808d093207fc04085ef017600444c08251024e329a046c49903fe02041e38823123e02344c285ef0176260465387a50e3238f4087408d84a6023205dcad30b6e107c6518198811f))) (q (q (ReplayFast.packedGroup 6 0x260018081027a00041f38169001e007c5a8802d0012006200fc1650005006e03580788033000c03e801b114223c4089890303ae2102004c003010205a409e800107ce003c5e6859b17a611e4004832500f22afc0af840102ca2d9426c803b16a203ac04180e717a1004e001800f010205a409e800107ce16845e78d79002608f46d94013800600b40408169000204f41f3859b001e38042d08d79057237e45e780d900aa11e42c582d305c238845cd83ed093a0dac13b81671bd2078c6be8df70ba2030c008c3930d35003e09e808100020252004c89510e200c44364001800602040b4813d001e00043218645112a21c401880dd10da00bc09b400180fa000c0048011001e020402080010a4a1cfc2a988430036076c1ce813b090e10042ea84df025203547f8860102420672008c0810022003c09e802d00de25ec02d8853002e03fc45d4009805a0022007c003000a0594006c07309a1002e07d88ba8013075c4b94003804e003403b8017001e000c0068017008e002c009801f0032002407d877a803f1a8408c87df0eba011404b8028801300342e2800d00a218ec31e8077003e352c58b8008803f01dc01a401980ee34f40188d2b1a6d00360238075011e243c4bd897f11d2042445d400b811e005c00c8077001a01d400f800b004203241f68155008e1b044878d448043002c0068075004e01dc01180c70041008e00f800d0032009c03b80250811002e00f802700ee008c04884090016011c0b581d70229009602386c1121e2afa011c01f001a002c243807507da011c71d816f1d8a154c48786870a4e05ac0d380ce804305540128408803f106c006400b80160036013801f004217142ff800c804301dc011804701f600dc03b8021001d00de3508045012e086a010c5fb0c4a01fc2458c4706ce12d414d401f804e000c009c07700250066013808f00ee013a007c01f1be6007c0078019188e234c22989a48033007c62381b3112e02fc7d1400f803200b400180350062014402680211b12003a00fc027003d00ae05189ba80330064013c04100a100664b980750046180c00c402380ea000c0578012803300644b9401f8026000a00cc07501f6011c31285fb033e219469e4013806a004c01881811771004e6e98071177d003e24484871a5100262a98687001205a4006c0e300a2291c3508a708013154c293813d001201dc0478047080a009408a81be8013006402f800f0aa604ac29285270d1619f4343813d00c2003407d8ad9026203bc0448403019602fc06483ed00f608c403e815f02ca13b425981a90026319405a802b18aa028400f8053009202640048d8f11b201c459e401f813a3ccc591806d0a41006602f800f0aa619f409e80ef080601ec6c4400f8aa6149c31f864b00a2057c276813d03de04ac03080fb15b210146958407004a032c06483ed0152006c0b483a3009202646c7807104a90036013813d080a00345d2815f00ed003603d8027027a100c0658f6f01920e8c202804b15b2029404b8565014e003c009800d03b9004e064816f0aa6149c01f400f804e04f4202856500f62b64052804b014e049420180c9092e032c7b78c63046203ec1f68b3f012e0064032802302fe01441a8800f04e207dc0fc8587041601244b981d712a222ec4c180390e4a1ddc00984c500e22e9a009c03103023692007c0270046007c3108211006e1804007801308c60352054c0c9209206bc0ad400d804e007c00c800c810b06dc075832f0109028e0a6894a813b30ac440409783b6025a04cc031030204fc5e84097817e009c000840280db044c0bd40498b3a01240c1806c812b01bc02d815912850246002801d081228bc6544049809237ea000c5cf0001022607c8000806f00dc0004073910a0002030c44b0001017e3388000809b19a4000404b8cce0002020c665000100b62da800080370d64000400d817a0252003c07d116600040018359000212fc000801b00de227432e88bb000e22dc2dd839d114a22d46f8810305e200342ab84bd0e55006e44e80010a4212fc003c08700de006c04d814d000d006e00088b70036218445d85bb194222d200dc0010006199c04980870cf2075c0378041035622ac0ac8d7701120f9c72285bb0c3223246c2400786de2c5c2038e051c0636244f44003802e000400d85b9005a000c69d805f009a378c30c8e1d0bea369c11a804b000d017e000801b0b7e000c69d80470ef501360008047005a006c2dc80031a76017c10188c90c0a1ffc0268001003616e4047822e80bf000400d85bf005a25ea025cfcf200e07c42d9402d8002170400d40038002006c2e0809100ee0004016800319222c6a001c001003616fc0258d39008e2afc10b8ddf058a086c0f381eb00061b946f040039b26001c66582770372136c02f86190b9a17d441c80030e160b3c7818b970285017e4ad8de316da088448388f680970004016807315f2011c33482c501ae086c0f28a52805b000400d80470b7e00b469d877b005a006c025804d800e106c0a4404b800200b400d85b90b82013402580130ce619a4027c22f0462009c641404d800200b469d801b0b7e16e42e080470bea18646f180a304062322025cbef007900b6000801b0b7e011c83f8abf1a8a085c025804d0052077c0f381e51b2600b420d801a805b000413b801b0b82) (ReplayFast.packedGroup 5 0x2c006cc530e461eb42ca400b81f62202004c00900f6001c0068113001620f42c581d7002900360038e9b000e080c3d28727001d002e00385570406006c64a82210406198426080210119001e0438007001622d2003c01d116e00142ab806f00b6001c608857d0f361e54001801e800f002c0028013116a008c45d802d116e000c043807b113a024c507800d0f5e188c0c68705000e35740c080b6804722ec45c8087005a22dc2b88005116a01bc02d8c1b0f361e542ac801f8b2201ec44e40138016004c45b801d805a22ea009c005116a0b4c0378003117617ec03d889d141e1ea43d7879d0d5a1d6c08188ab114a018c1c080131fa622e2009c3810c02099401987a6802302044bf400980de0016000801f000a135c20b808a800701ec00480130c0a162c303800900f6007407e88e715b217bc00885e5000603b200ec0fb121e0304484401380ea23a2008c407147e0312004c07d001222ec30388b90c0a003607d88b50fe20c9432c858b0126328443080230a42229407b872f0f5a0eaa004c00d192a00341768497001201bc00284d1099e042c1df8ca70f4a1c9c00840098026003430386050932026c2ab82ed0cb2088409185930f361ebc3568009004a00743cf401b867e006a00ec01d00ea016c0374025871a260c4408bfb1095004e0068013040a1cc2006c6070c0a0094013897b12f217bc13b82ed060e1dec00682210e461c0c21e810c804f181c2c5860501f6260c547890f15b10096303860d0c0a162c01280fb1306220434e806904a2212c48e8a3914d6027a012c307064a088417686590b1625ec40a897910fa1ffc1178023122e229c07b811d0e561c7c39a801b015a00941b28f5b03f6094412b81b116da1c2c2aa80571f59008e2f7867517f6284c1c082650046362432386490c7604cc033402590fa25e4192801b03f2008c1ce88a7000632ba011ccc917f6284c1328c250c9209f200bc01701fd008600b8cb88037005c7214019802e2d9a009c0171e69000e0af80028023005c186400f802e0c42006c0170615002600b83328003000c0b28001000a0032000c003000202040b4813d005a162c1f3859b0b42003c00980190012006c1708e2117360fb424e82bd04ee0a9c0b38d7d00222f145d08da501860cbc0af8b64802301640c08dfd1bce36746fa81e30ba211f4061805d0021006e5d681811b6100666bb8181172500260018013001e02040b4813d00020f9c2cb802d00820aac11e8bcd01b608d45c2801f16a200645e2801b0012351455f848707fe362453d802b097205c200cc003010205a409e800107ce003c5e6859b17a611e40af808516c9)) (q (ReplayFast.packedGroup 3 0x25ec03a83890b8a17ec01e8043022e25b2006c00b00060e242c580fb121e17fc03d803d11d2088402180f512e5000e001800b001a001c07d82210b16003c034800500de214c4c180190ab6048c38e400f800a03ec110866100de214c42581130239000e0028009000e0034037884d00321c8c3d68003044219842ca400d8012006c009400b801600344298005000e0054037807b001a07f4089800f0e461eb432c800311d208842ca40159102003600480fb10fa01ec00480fb000e196400188e304420032005c00b002a006e07d807b11d10056004800b002701ec471400b8012002c0eb896c8017001c00182210cb2) (q (ReplayFast.packedGroup 1 0x44bf400583ae0024016800500de016c0018007002e213a005c973000600b44b74009800625dc016897a800701ec00580030012003447182210b16) (ReplayFast.packedGroup 0 0x3e8003000203ec09e897e8003000c000801100ea0006001800b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30122 : (runProg 6 (evenMask 217) (s30122,get4 s30122 0) p30122).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h63 h64 h76 h80 h84 h96 h99 h104 h108 h116 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u35 := (R u99 Z1765 99)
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
  have u60 := (R u64 (R u63 (R u62 Z3265 62) 63) 64)
  have u56 := (R u64 (R u63 (R u62 Z3266 62) 63) 64)
  have u48 := (R u64 (R u63 (R u62 Z3267 62) 63) 64)
  have u32 := (R u64 (R u63 (R u62 Z3268 62) 63) 64)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s30122 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4392,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z878 20),(R Z6012 u104 104),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6900,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u126 Z2818 126),(R Z7814 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z267,(R (R (R Z5244 u32 32) u56 56) u96 96),Z267,Z267⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6276 u104 104),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z7146,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u65 Z427 65),(R Z5489 u48 48),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),Z6578,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7356,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3509⟩,⟨⟨Z632,(R (R (R Z5645 u32 32) u60 60) u96 96),Z632,Z632⟩,⟨(R u126 Z1535 126),Z6795,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u116 Z2590 116),Z7622,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4463 u32 32) u60 60) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z926 20),Z6070,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1873,Z6962,Z1873,Z1873⟩,(R Z2877 u127 127)⟩,⟨⟨Z297,(R Z5324 u56 56),Z297,Z297⟩,⟨Z1126,(R Z6386 u108 108),Z1126,Z1126⟩,⟨(R u57 Z2097 57),Z7204,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3323⟩,⟨⟨(R u76 Z470 76),Z5534,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1339,Z6672,Z1339,Z1339⟩,⟨(R u126 Z2384 126),Z7495,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3566⟩,⟨⟨(R u80 Z680 80),(R Z5723 u60 60),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R Z1603 u96 96) u127 127),Z6821,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u116 (R u99 Z2649 99) 116),(R Z7673 u104 104),(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4963 u56 56),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z981 20),Z6138,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1914,(R Z7004 u104 104),Z1914,Z1914⟩,(R u121 Z2958 121)⟩,⟨⟨(R u71 Z324 71),(R Z5371 u60 60),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),(R Z6434 u108 108),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2145,Z7237,Z2145,Z2145⟩,Z3378⟩,⟨⟨(R Z517 u12 12),(R (R (R Z5601 u32 32) u48 48) u96 96),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1384,Z6730,Z1384,Z1384⟩,⟨Z2438,(R Z7535 u108 108),Z2438,Z2438⟩,Z3609⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5821 u48 48) u60 60),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1723,Z6845,Z1723,Z1723⟩,⟨(R u116 Z2709 116),(R Z7729 u108 108),(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3825⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5195 u32 32) u96 96),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1054,(R Z6218 u108 108),Z1054,Z1054⟩,⟨Z1960,Z7084,Z1960,Z1960⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5436 u32 32) u48 48) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1230 u84 84) u96 96),Z6510,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2228,Z7308,Z2228,Z2228⟩,Z3428⟩,⟨⟨(R u76 Z580 76),(R (R (R Z5623 u32 32) u60 60) u96 96),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1461,Z6752,Z1461,Z1461⟩,⟨(R u121 Z2538 121),Z7588,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3675⟩,⟨⟨(R u1 Z817 1),Z5976,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,(R Z6877 u104 104),Z1756,Z1756⟩,⟨Z2761,(R Z7760 u104 104),Z2761,Z2761⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4429 u32 32) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z897,Z6026,Z897,Z897⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6906,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R u63 Z2839 63)⟩,⟨⟨Z272,Z5288,Z272,Z272⟩,⟨Z1108,Z6350,Z1108,Z1108⟩,⟨(R u99 (R u71 Z2022 71) 99),Z7162,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u126 Z3208 126)⟩,⟨⟨Z436,(R Z5503 u56 56),Z436,Z436⟩,⟨Z1302,Z6592,Z1302,Z1302⟩,⟨Z2326,(R Z7366 u108 108),Z2326,Z2326⟩,Z3519⟩,⟨⟨Z647,Z5653,Z647,Z647⟩,⟨(R u126 Z1546 126),(R Z6802 u108 108),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2611,Z7633,Z2611,Z2611⟩,Z3737⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4584 u60 60),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z961,(R Z6084 u104 104),Z961,Z961⟩,⟨Z1893,(R Z6967 u108 108),Z1893,Z1893⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z304 7),(R (R Z5340 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),Z6400,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),Z7215,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3328⟩,⟨⟨(R u76 Z478 76),(R Z5581 u56 56),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1347,(R Z6688 u104 104),Z1347,Z1347⟩,⟨(R u126 Z2391 126),(R Z7508 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3572⟩,⟨⟨(R u80 Z692 80),(R Z5745 u60 60),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u1 Z1666 1),Z6829,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u99 Z2656 99),(R Z7693 u108 108),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4983 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u20 Z992 20) u52 52),Z6160,(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,⟨Z1922,Z7026,Z1922,Z1922⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z331 71),(R Z5409 u56 56),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),Z6456,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7251,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3385⟩,⟨⟨(R u76 Z523 76),(R (R Z5609 u32 32) u96 96),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1390,Z6735,Z1390,Z1390⟩,⟨(R Z2450 u127 127),Z7556,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3632⟩,⟨⟨(R u71 Z746 71),(R Z5839 u48 48),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1734,(R Z6852 u108 108),Z1734,Z1734⟩,⟨(R u116 (R Z2717 u84 84) 116),(R Z7737 u108 108),(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5209 u32 32) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1064,Z6238,Z1064,Z1064⟩,⟨(R Z1972 u104 104),Z7097,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u121 Z3048 121)⟩,⟨⟨Z387,(R (R (R Z5440 u32 32) u56 56) u96 96),Z387,Z387⟩,⟨(R (R Z1234 u84 84) u96 96),Z6524,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2234,Z7321,Z2234,Z2234⟩,Z3445⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R (R Z5629 u32 32) u56 56) u96 96),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6759 u104 104),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),(R Z7593 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3690⟩,⟨⟨(R u65 Z845 65),Z5984,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1760,Z6885,Z1760,Z1760⟩,⟨Z2769,(R Z7772 u108 108),Z2769,Z2769⟩,(R Z4116 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4443 u32 32) u48 48) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z909,Z6036,Z909,Z909⟩,⟨Z1833,Z6918,Z1833,Z1833⟩,Z2852⟩,⟨⟨Z289,(R Z5301 u60 60),Z289,Z289⟩,⟨Z1115,Z6358,Z1115,Z1115⟩,⟨(R Z2053 u56 56),Z7177,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨Z458,(R (R Z5512 u32 32) u96 96),Z458,Z458⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z6610 u104 104),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2336,(R Z7372 u104 104),Z2336,Z2336⟩,Z3525⟩,⟨⟨Z652,Z5683,Z652,Z652⟩,⟨(R u63 Z1569 63),Z6809,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2635 u52 52),Z7646,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4683 u56 56),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z968 u67 67) u84 84),Z6104,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1898,Z6983,Z1898,Z1898⟩,(R u121 Z2950 121)⟩,⟨⟨(R u7 Z314 7),(R (R Z5344 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),Z6410,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),Z7221,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3351⟩,⟨⟨(R u76 Z482 76),(R (R Z5590 u32 32) u96 96),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1361,Z6713,Z1361,Z1361⟩,⟨Z2412,(R Z7517 u104 104),Z2412,Z2412⟩,Z3579⟩,⟨⟨(R u7 Z716 7),(R (R Z5772 u48 48) u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),(R Z6834 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2694 116),(R Z7707 u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4987 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,Z6184,Z1023,Z1023⟩,⟨Z1928,Z7047,Z1928,Z1928⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z335 7),Z5423,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1177,Z6472,Z1177,Z1177⟩,⟨(R Z2185 u108 108),Z7259,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3412⟩,⟨⟨Z535,(R (R (R Z5614 u32 32) u56 56) u96 96),Z535,Z535⟩,⟨Z1394,Z6740,Z1394,Z1394⟩,⟨(R u80 Z2484 80),(R Z7573 u104 104),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3656⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5864 u60 60),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1743,Z6860,Z1743,Z1743⟩,⟨Z2735,(R Z7743 u104 104),Z2735,Z2735⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5231,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1073,Z6252,Z1073,Z1073⟩,⟨(R Z1976 u104 104),(R Z7114 u108 108),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u116 Z3106 116)⟩,⟨⟨(R u1 Z402 1),(R Z5470 u56 56),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1248 57),Z6538,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z7327 u104 104),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3454⟩,⟨⟨Z606,(R (R (R Z5634 u32 32) u48 48) u96 96),Z606,Z606⟩,⟨Z1485,Z6767,Z1485,Z1485⟩,⟨Z2556,Z7599,Z2556,Z2556⟩,Z3708⟩,⟨⟨(R u65 Z853 65),Z5992,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1764,Z6890,Z1764,Z1764⟩,⟨(R u126 Z2803 126),(R (R Z7787 u104 104) u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R (R Z4264 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4453 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z913 u84 84),Z6056,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u99 Z1848 99),Z6926,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R Z2872 u127 127)⟩,⟨⟨Z293,(R (R Z5310 u56 56) u60 60),Z293,Z293⟩,⟨Z1121,Z6368,Z1121,Z1121⟩,⟨(R u57 Z2086 57),Z7185,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3319⟩,⟨⟨(R Z462 u12 12),(R (R Z5516 u32 32) u96 96),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1331,(R Z6654 u104 104),Z1331,Z1331⟩,⟨Z2346,Z7387,Z2346,Z2346⟩,Z3534⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5696 u60 60),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1591,(R Z6814 u108 108),Z1591,Z1591⟩,⟨(R u116 Z2643 116),Z7659,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4939 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z973 20),Z6120,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1903,Z6993,Z1903,Z1903⟩,(R u121 Z2954 121)⟩,⟨⟨(R u71 Z318 71),(R (R Z5348 u32 32) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),Z6426,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2131,Z7226,Z2131,Z2131⟩,Z3359⟩,⟨⟨Z491,(R (R Z5594 u32 32) u96 96),Z491,Z491⟩,⟨Z1372,Z6720,Z1372,Z1372⟩,⟨Z2428,Z7525,Z2428,Z2428⟩,Z3594⟩,⟨⟨(R u7 Z723 7),(R Z5794 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6840,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u116 Z2700 116),Z7720,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5000 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1047,Z6200,Z1047,Z1047⟩,⟨(R (R Z1950 u46 46) u54 54),Z7059,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u7 Z341 7),(R (R Z5432 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1206 u32 32) u56 56),Z6492,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2189,(R Z7267 u104 104),Z2189,Z2189⟩,Z3422⟩,⟨⟨(R u76 Z574 76),(R (R Z5619 u32 32) u96 96),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u76 Z1430 76),Z6747,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u57 Z2512 57),Z7582,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3666⟩,⟨⟨(R u80 Z799 80),Z5964,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1750,Z6871,Z1750,Z1750⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7754 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3880⟩⟩,⟨⟨⟨Z247,(R (R Z5239 u32 32) u96 96),Z247,Z247⟩,⟨Z1077,Z6262,Z1077,Z1077⟩,⟨(R u7 Z1987 7),(R Z7132 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u65 Z418 65),(R Z5479 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),(R Z6552 u104 104),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2295,Z7347,Z2295,Z2295⟩,Z3500⟩,⟨⟨Z621,(R (R Z5639 u32 32) u96 96),Z621,Z621⟩,⟨Z1497,Z6773,Z1497,Z1497⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7608 u108 108),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3715⟩,⟨⟨Z864,Z6000,Z864,Z864⟩,⟨(R u99 Z1799 99),Z6895,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u126 Z2812 126),(R (R Z7808 u104 104) u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4319 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4408,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z879 20),(R Z6014 u108 108),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6903,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2821,(R (R Z7843 u104 104) u108 108),Z2821,Z2821⟩⟩,⟨⟨Z268,(R (R (R Z5245 u32 32) u60 60) u96 96),Z268,Z268⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z6280 u108 108),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),(R Z7147 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z428 65),(R (R Z5491 u48 48) u56 56),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),Z6580,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2321 u61 61),(R Z7357 u104 104),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3512⟩,⟨⟨Z635,(R (R (R Z5647 u32 32) u56 56) u96 96),Z635,Z635⟩,⟨(R u126 Z1536 126),Z6796,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2596,(R (R Z7623 u104 104) u108 108),Z2596,Z2596⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4464 u32 32) u60 60) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,Z6078,Z943,Z943⟩,⟨Z1879,Z6963,Z1879,Z1879⟩,(R u116 Z2911 116)⟩,⟨⟨Z298,(R Z5325 u60 60),Z298,Z298⟩,⟨Z1127,Z6390,Z1127,Z1127⟩,⟨(R u57 Z2100 57),Z7205,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3324⟩,⟨⟨Z472,Z5561,Z472,Z472⟩,⟨Z1340,(R (R Z6674 u104 104) u108 108),Z1340,Z1340⟩,⟨(R u126 Z2386 126),(R Z7497 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3568⟩,⟨⟨Z683,(R Z5730 u60 60),Z683,Z683⟩,⟨(R (R Z1604 u96 96) u127 127),Z6823,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u99 Z2651 99),Z7688,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4966 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z982 20),Z6146,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1919,(R Z7005 u108 108),Z1919,Z1919⟩,(R u121 Z2959 121)⟩,⟨⟨(R u71 Z325 71),(R Z5397 u48 48),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),Z6440,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2151,Z7242,Z2151,Z2151⟩,Z3380⟩,⟨⟨(R Z518 u12 12),(R (R Z5602 u32 32) u96 96),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1385,Z6731,Z1385,Z1385⟩,⟨Z2440,Z7540,Z2440,Z2440⟩,Z3611⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5826 u60 60),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1724,Z6847,Z1724,Z1724⟩,⟨(R u116 (R Z2714 u84 84) 116),Z7733,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u76 Z185 76),Z5196,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1056,(R Z6220 u108 108),Z1056,Z1056⟩,⟨Z1968,Z7089,Z1968,Z1968⟩,(R u57 Z3034 57)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z5437 u32 32) u96 96),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1231 u84 84),Z6512,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u99 Z2230 99),Z7309,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3430⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R (R Z5625 u32 32) u48 48) u96 96),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1464,Z6753,Z1464,Z1464⟩,⟨(R u121 Z2541 121),Z7589,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3677⟩,⟨⟨(R u1 Z823 1),Z5978,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1757,(R Z6878 u108 108),Z1757,Z1757⟩,⟨Z2764,(R Z7762 u104 104),Z2764,Z2764⟩,(R (R Z4069 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4431 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z899,Z6028,Z899,Z899⟩,⟨Z1818,Z6909,Z1818,Z1818⟩,(R u63 Z2842 63)⟩,⟨⟨Z285,(R Z5292 u48 48),Z285,Z285⟩,⟨Z1109,Z6352,Z1109,Z1109⟩,⟨(R u71 Z2023 71),(R (R Z7163 u104 104) u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3209 126)⟩,⟨⟨Z440,(R (R Z5509 u32 32) u96 96),Z440,Z440⟩,⟨(R (R Z1310 u30 30) u58 58),Z6600,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2330,Z7367,Z2330,Z2330⟩,Z3521⟩,⟨⟨Z649,(R Z5656 u48 48),Z649,Z649⟩,⟨(R Z1547 u96 96),Z6806,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2613,Z7634,Z2613,Z2613⟩,Z3738⟩⟩,⟨⟨⟨Z35,(R Z4616 u60 60),Z35,Z35⟩,⟨(R (R Z964 u67 67) u84 84),Z6090,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1894,Z6973,Z1894,Z1894⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z305 7),(R (R Z5341 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),Z6404,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z7216,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3333⟩,⟨⟨(R u76 Z479 76),(R (R Z5587 u32 32) u96 96),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1349,(R Z6692 u108 108),Z1349,Z1349⟩,⟨(R u126 Z2393 126),Z7512,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3574⟩,⟨⟨(R u80 Z693 80),(R Z5748 u60 60),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u1 Z1678 1),Z6830,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u99 Z2658 99),Z7696,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4984 u32 32) u48 48) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u20 Z994 20) u52 52),Z6168,(R (R u20 Z994 20) u52 52),(R (R u20 Z994 20) u52 52)⟩,⟨Z1923,Z7040,Z1923,Z1923⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z332 71),(R Z5413 u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),Z6460,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7252 u104 104),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3386⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5610 u32 32) u48 48) u96 96),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1391,Z6736,Z1391,Z1391⟩,⟨(R Z2451 u127 127),Z7567,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3633⟩,⟨⟨(R u71 Z748 71),(R (R Z5841 u48 48) u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1735,Z6857,Z1735,Z1735⟩,⟨(R u116 (R Z2718 u84 84) 116),Z7738,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5222 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1067,Z6240,Z1067,Z1067⟩,⟨(R Z1973 u104 104),Z7101,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5441 u32 32) u60 60) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,Z6532,Z1235,Z1235⟩,⟨(R u99 Z2235 99),Z7322,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3446⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R (R (R Z5630 u32 32) u60 60) u96 96),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1474,Z6763,Z1474,Z1474⟩,⟨(R u121 Z2548 121),Z7594,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3691⟩,⟨⟨(R u65 Z847 65),Z5986,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1761,Z6887,Z1761,Z1761⟩,⟨Z2770,(R Z7782 u104 104),Z2770,Z2770⟩,(R (R Z4203 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4447 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z910,Z6040,Z910,Z910⟩,⟨Z1836,Z6919,Z1836,Z1836⟩,Z2854⟩,⟨⟨Z290,(R Z5305 u60 60),Z290,Z290⟩,⟨Z1116,Z6360,Z1116,Z1116⟩,⟨(R (R Z2054 u48 48) u56 56),Z7179,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,(R u63 Z3231 63)⟩,⟨⟨Z459,(R (R Z5513 u32 32) u96 96),Z459,Z459⟩,⟨Z1316,(R Z6614 u108 108),Z1316,Z1316⟩,⟨Z2342,(R Z7383 u104 104),Z2342,Z2342⟩,Z3530⟩,⟨⟨Z657,(R Z5685 u60 60),Z657,Z657⟩,⟨(R u63 Z1572 63),Z6810,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R Z2637 u35 35) u52 52),(R Z7647 u104 104),(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4688 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z969 u67 67),Z6108,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1899,Z6986,Z1899,Z1899⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5345 u32 32) u48 48) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),Z6412,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),(R Z7222 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3352⟩,⟨⟨Z483,(R (R (R Z5591 u32 32) u48 48) u96 96),Z483,Z483⟩,⟨Z1363,Z6714,Z1363,Z1363⟩,⟨(R u63 Z2413 63),(R Z7518 u108 108),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3589⟩,⟨⟨(R u7 Z719 7),(R Z5777 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),(R Z6835 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2695 116),(R Z7708 u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4988 u32 32) u56 56) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1032,Z6188,Z1032,Z1032⟩,⟨Z1931,(R Z7048 u104 104),Z1931,Z1931⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z337 7),(R Z5424 u48 48),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,(R Z6474 u104 104),Z1182,Z1182⟩,⟨(R Z2186 u108 108),(R Z7261 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3413⟩,⟨⟨Z538,(R (R (R Z5615 u32 32) u60 60) u96 96),Z538,Z538⟩,⟨(R u20 Z1396 20),Z6742,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R Z7574 u108 108),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,Z3661⟩,⟨⟨(R u80 Z788 80),Z5956,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1744,Z6862,Z1744,Z1744⟩,⟨Z2738,(R Z7744 u108 108),Z2738,Z2738⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5235 u32 32) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1074,Z6254,Z1074,Z1074⟩,⟨Z1977,Z7122,Z1977,Z1977⟩,(R (R Z3120 u108 108) u128 128)⟩,⟨⟨(R u1 Z404 1),(R Z5471 u60 60),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1265 121),Z6546,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2265 u12 12) u48 48) u60 60),(R Z7328 u108 108),(R (R (R Z2265 u12 12) u48 48) u60 60),(R (R (R Z2265 u12 12) u48 48) u60 60)⟩,Z3455⟩,⟨⟨Z609,(R (R (R (R Z5635 u32 32) u48 48) u56 56) u96 96),Z609,Z609⟩,⟨Z1487,Z6768,Z1487,Z1487⟩,⟨Z2560,(R Z7601 u108 108),Z2560,Z2560⟩,Z3710⟩,⟨⟨(R u65 Z854 65),Z5994,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1793 99),Z6891,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u126 Z2806 126),(R Z7793 u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4308 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4455 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z914 u84 84),Z6060,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u116 (R u99 Z1854 99) 116),Z6950,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,(R Z2873 u127 127)⟩,⟨⟨Z294,Z5313,Z294,Z294⟩,⟨Z1123,Z6370,Z1123,Z1123⟩,⟨(R u57 Z2089 57),Z7187,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3320⟩,⟨⟨(R Z464 u12 12),(R (R Z5517 u32 32) u96 96),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1336,(R Z6656 u104 104),Z1336,Z1336⟩,⟨(R u126 Z2377 126),Z7490,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3550⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5700 u60 60),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1600 u96 96),Z6817,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u116 (R u99 Z2645 99) 116),Z7661,(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4952,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z975 20),Z6124,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1905,Z6995,Z1905,Z1905⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5349 u32 32) u56 56) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),Z6428,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,Z7227,Z2136,Z2136⟩,Z3372⟩,⟨⟨Z493,(R (R (R Z5595 u32 32) u56 56) u96 96),Z493,Z493⟩,⟨Z1373,Z6723,Z1373,Z1373⟩,⟨Z2429,(R Z7526 u104 104),Z2429,Z2429⟩,Z3595⟩,⟨⟨(R u7 Z725 7),(R (R Z5799 u48 48) u56 56),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),Z6842,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2703 116),Z7722,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3809⟩⟩,⟨⟨⟨Z141,(R Z5010 u60 60),Z141,Z141⟩,⟨Z1049,Z6210,Z1049,Z1049⟩,⟨Z1955,Z7062,Z1955,Z1955⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u7 Z344 7),(R (R Z5433 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1212,Z6496,Z1212,Z1212⟩,⟨Z2196,(R Z7278 u104 104),Z2196,Z2196⟩,Z3424⟩,⟨⟨(R u76 Z575 76),(R (R Z5620 u32 32) u96 96),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u76 Z1436 76),Z6748,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u57 Z2518 57),(R Z7583 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3668⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z5966,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1752,Z6873,Z1752,Z1752⟩,⟨(R Z2745 u61 61),Z7756,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3881⟩⟩,⟨⟨⟨Z259,(R (R (R Z5240 u32 32) u48 48) u96 96),Z259,Z259⟩,⟨Z1079,Z6270,Z1079,Z1079⟩,⟨(R u7 Z1992 7),Z7139,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u65 Z421 65),Z5484,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1274 121),(R Z6554 u108 108),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2310,(R Z7348 u104 104),Z2310,Z2310⟩,Z3501⟩,⟨⟨Z623,(R (R (R Z5640 u32 32) u56 56) u96 96),Z623,Z623⟩,⟨Z1498,(R Z6774 u104 104),Z1498,Z1498⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7618 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3716⟩,⟨⟨(R u20 Z866 20),Z6006,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u99 Z1802 99),(R Z6896 u104 104),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R u126 Z2813 126),(R Z7809 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4364 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4416 u60 60),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,(R Z6016 u108 108),Z882,Z882⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6904,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2825,(R (R Z7845 u104 104) u108 108),Z2825,Z2825⟩⟩,⟨⟨Z269,(R Z5261 u48 48),Z269,Z269⟩,⟨Z1103,Z6284,Z1103,Z1103⟩,⟨(R u71 Z2019 71),(R Z7158 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u65 Z430 65),(R Z5497 u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1282,(R Z6584 u104 104),Z1282,Z1282⟩,⟨Z2323,Z7364,Z2323,Z2323⟩,Z3515⟩,⟨⟨Z644,(R (R (R Z5648 u32 32) u60 60) u96 96),Z644,Z644⟩,⟨(R u126 Z1544 126),Z6798,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u116 Z2599 116),(R Z7626 u104 104),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4508 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z954,Z6080,Z954,Z954⟩,⟨Z1885,Z6965,Z1885,Z1885⟩,(R (R Z2928 u104 104) u128 128)⟩,⟨⟨(R u7 Z302 7),(R (R Z5327 u32 32) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1128,Z6392,Z1128,Z1128⟩,⟨(R u57 Z2102 57),Z7206,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3325⟩,⟨⟨Z476,Z5562,Z476,Z476⟩,⟨Z1341,(R Z6680 u104 104),Z1341,Z1341⟩,⟨(R u126 Z2388 126),Z7503,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3569⟩,⟨⟨Z685,(R (R Z5735 u48 48) u56 56),Z685,Z685⟩,⟨(R Z1605 u127 127),(R Z6824 u104 104),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2652,Z7691,Z2652,Z2652⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4981 u32 32) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z984 20),Z6148,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1920,(R Z7012 u108 108),Z1920,Z1920⟩,(R u121 Z2960 121)⟩,⟨⟨(R u71 Z326 71),(R (R Z5401 u48 48) u60 60),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),Z6448,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7243 u104 104),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3382⟩,⟨⟨Z519,(R (R Z5604 u32 32) u96 96),Z519,Z519⟩,⟨Z1388,Z6732,Z1388,Z1388⟩,⟨(R Z2448 u127 127),(R Z7552 u104 104),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3613⟩,⟨⟨(R u71 Z742 71),(R Z5830 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1726,Z6848,Z1726,Z1726⟩,⟨(R u116 (R Z2715 u84 84) 116),Z7735,(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩,Z3833⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z5201 u48 48),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1058,Z6224,Z1058,Z1058⟩,⟨Z1969,(R Z7090 u104 104),Z1969,Z1969⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z366 71),(R (R Z5438 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1232 u96 96),(R Z6514 u104 104),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u99 Z2232 99),Z7314,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3441⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R Z5626 u32 32) u96 96),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6756,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),Z7591,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3679⟩,⟨⟨(R u65 Z840 65),Z5980,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1758,(R Z6880 u108 108),Z1758,Z1758⟩,⟨Z2766,(R Z7765 u108 108),Z2766,Z2766⟩,(R (R Z4071 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4435 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z907,Z6030,Z907,Z907⟩,⟨Z1829,Z6911,Z1829,Z1829⟩,(R u63 Z2843 63)⟩,⟨⟨Z286,(R Z5293 u48 48),Z286,Z286⟩,⟨Z1113,Z6354,Z1113,Z1113⟩,⟨Z2031,(R Z7166 u104 104),Z2031,Z2031⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨Z450,(R (R Z5510 u32 32) u96 96),Z450,Z450⟩,⟨(R (R Z1311 u30 30) u58 58),Z6606,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2332,Z7369,Z2332,Z2332⟩,Z3522⟩,⟨⟨Z650,(R Z5661 u60 60),Z650,Z650⟩,⟨Z1553,Z6807,Z1553,Z1553⟩,⟨Z2626,Z7637,Z2626,Z2626⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4636,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z966 u67 67) u84 84),Z6092,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1895,Z6976,Z1895,Z1895⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z306 7),(R (R Z5342 u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),Z6406,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),Z7217,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3339⟩,⟨⟨(R u76 Z480 76),(R (R Z5588 u32 32) u96 96),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1355,(R Z6700 u108 108),Z1355,Z1355⟩,⟨(R u126 Z2394 126),Z7513,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3575⟩,⟨⟨Z703,(R Z5759 u60 60),Z703,Z703⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6831,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u99 Z2659 99),Z7699,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4985 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u20 Z995 20) u52 52),Z6172,(R (R u20 Z995 20) u52 52),(R (R u20 Z995 20) u52 52)⟩,⟨Z1924,Z7041,Z1924,Z1924⟩,(R u121 Z2964 121)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5418 u32 32) u96 96),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1174 71),Z6462,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2180,(R Z7253 u108 108),Z2180,Z2180⟩,Z3388⟩,⟨⟨(R u76 Z526 76),(R (R Z5611 u32 32) u96 96),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1392,Z6737,Z1392,Z1392⟩,⟨(R Z2452 u127 127),Z7568,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3635⟩,⟨⟨(R u71 Z749 71),(R Z5854 u56 56),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1738,(R Z6858 u104 104),Z1738,Z1738⟩,⟨Z2719,Z7740,Z2719,Z2719⟩,Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5224,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1070,Z6244,Z1070,Z1070⟩,⟨(R Z1974 u104 104),(R Z7102 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u1 Z392 1),Z5456,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),Z6534,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2238 u108 108),Z7323,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3447⟩,⟨⟨Z599,(R (R (R Z5632 u32 32) u48 48) u96 96),Z599,Z599⟩,⟨Z1479,Z6765,Z1479,Z1479⟩,⟨(R u121 Z2550 121),Z7596,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3696⟩,⟨⟨(R u65 Z849 65),Z5988,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1762,Z6888,Z1762,Z1762⟩,⟨Z2771,(R Z7783 u108 108),Z2771,Z2771⟩,(R Z4248 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4448 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z911 u84 84),Z6046,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R (R Z1842 u35 35) u52 52),Z6920,(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,Z2855⟩,⟨⟨Z291,(R Z5307 u56 56),Z291,Z291⟩,⟨Z1118,Z6362,Z1118,Z1118⟩,⟨(R (R Z2055 u48 48) u56 56),Z7182,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z460,(R (R (R Z5514 u32 32) u48 48) u96 96),Z460,Z460⟩,⟨Z1319,Z6626,Z1319,Z1319⟩,⟨Z2344,(R Z7384 u108 108),Z2344,Z2344⟩,Z3531⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z5689 u48 48),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R Z1574 u32 32),Z6812,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2638 u35 35) u52 52),Z7654,(R (R Z2638 u35 35) u52 52),(R (R Z2638 u35 35) u52 52)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4711 u56 56),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z971 20),Z6114,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1900,(R Z6987 u104 104),Z1900,Z1900⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z316 7),(R (R Z5346 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),Z6416,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),(R Z7223 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3353⟩,⟨⟨Z485,(R (R Z5592 u32 32) u96 96),Z485,Z485⟩,⟨Z1368,Z6715,Z1368,Z1368⟩,⟨(R u63 Z2417 63),Z7522,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3591⟩,⟨⟨(R u7 Z720 7),(R Z5781 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6838,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u116 Z2697 116),(R Z7718 u104 104),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4989 u32 32) u60 60) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,Z6192,Z1044,Z1044⟩,⟨Z1937,(R Z7049 u108 108),Z1937,Z1937⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z338 7),Z5427,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u20 Z1183 20),(R Z6476 u104 104),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2187,Z7262,Z2187,Z2187⟩,Z3415⟩,⟨⟨(R Z545 u67 67),(R (R Z5617 u32 32) u96 96),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u76 Z1423 76),(R Z6743 u104 104),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2507,Z7578,Z2507,Z2507⟩,Z3663⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z5958,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1746,(R Z6869 u104 104),Z1746,Z1746⟩,⟨(R (R Z2740 u54 54) u61 61),Z7745,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5237 u32 32) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1075,Z6256,Z1075,Z1075⟩,⟨(R u7 Z1981 7),(R Z7123 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u1 Z405 1),(R Z5474 u48 48),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1268 121),Z6548,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2267 u12 12) u48 48) u60 60),Z7337,(R (R (R Z2267 u12 12) u48 48) u60 60),(R (R (R Z2267 u12 12) u48 48) u60 60)⟩,Z3456⟩,⟨⟨Z615,(R (R (R (R Z5636 u32 32) u48 48) u60 60) u96 96),Z615,Z615⟩,⟨Z1495,Z6770,Z1495,Z1495⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7602,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3712⟩,⟨⟨(R u65 Z856 65),Z5996,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1796 99),Z6892,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u126 Z2807 126),(R Z7803 u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4313⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4456 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z915,Z6062,Z915,Z915⟩,⟨(R u116 Z1860 116),(R Z6955 u108 108),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R Z2875 u127 127)⟩,⟨⟨Z295,(R (R Z5314 u32 32) u96 96),Z295,Z295⟩,⟨Z1124,Z6378,Z1124,Z1124⟩,⟨(R u57 Z2091 57),Z7202,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3321⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5518 u32 32) u56 56) u96 96),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1337,(R Z6660 u108 108),Z1337,Z1337⟩,⟨(R u126 Z2380 126),Z7491,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3563⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z5703 u60 60),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1601 u96 96) u127 127),Z6818,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u116 Z2646 116),(R Z7662 u104 104),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4953 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z976 20),Z6126,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1908,(R Z6996 u104 104),Z1908,Z1908⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5350 u32 32) u60 60) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R Z6430 u104 104),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2138,Z7232,Z2138,Z2138⟩,Z3373⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5596 u32 32) u60 60) u96 96),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1374,Z6725,Z1374,Z1374⟩,⟨Z2432,(R Z7527 u108 108),Z2432,Z2432⟩,Z3596⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5800 u48 48) u60 60),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1704 65),(R Z6843 u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2704 116),(R (R Z7723 u104 104) u108 108),(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3823⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z5014 u48 48),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1051,Z6212,Z1051,Z1051⟩,⟨Z1957,(R Z7064 u108 108),Z1957,Z1957⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u71 Z361 71),(R (R Z5434 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1224,Z6500,Z1224,Z1224⟩,⟨(R Z2210 u35 35),(R Z7279 u108 108),(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3425⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R Z5621 u32 32) u96 96),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R (R Z1442 u84 84) u96 96),Z6750,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2530,(R Z7584 u108 108),Z2530,Z2530⟩,Z3670⟩,⟨⟨(R (R u80 Z808 80) u96 96),Z5968,(R (R u80 Z808 80) u96 96),(R (R u80 Z808 80) u96 96)⟩,⟨Z1753,(R (R Z6874 u104 104) u108 108),Z1753,Z1753⟩,⟨Z2757,Z7758,Z2757,Z2757⟩,Z3882⟩⟩,⟨⟨⟨Z263,(R (R Z5241 u32 32) u96 96),Z263,Z263⟩,⟨Z1082,Z6272,Z1082,Z1082⟩,⟨(R u7 Z1993 7),(R Z7140 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u65 Z422 65),(R Z5486 u60 60),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),Z6568,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7349 u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3503⟩,⟨⟨Z625,(R (R (R Z5641 u32 32) u60 60) u96 96),Z625,Z625⟩,⟨Z1499,Z6778,Z1499,Z1499⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7619 u108 108),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3721⟩,⟨⟨(R u20 Z875 20),Z6008,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u99 Z1805 99),(R Z6897 u108 108),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u126 Z2815 126),(R Z7811 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4371 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4427 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z895,Z6020,Z895,Z895⟩,⟨(R u99 (R Z1816 u67 67) 99),Z6905,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,(R u63 Z2836 63)⟩,⟨⟨Z270,(R Z5266 u60 60),Z270,Z270⟩,⟨Z1105,Z6292,Z1105,Z1105⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z7159 u108 108),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z431 65),(R Z5500 u56 56),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,(R Z6586 u108 108),Z1288,Z1288⟩,⟨Z2325,(R Z7365 u104 104),Z2325,Z2325⟩,Z3517⟩,⟨⟨Z646,(R (R (R (R Z5650 u32 32) u56 56) u60 60) u96 96),Z646,Z646⟩,⟨(R u126 Z1545 126),Z6800,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u116 Z2602 116),(R Z7629 u108 108),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4548 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z958,(R Z6082 u104 104),Z958,Z958⟩,⟨Z1888,(R Z6966 u104 104),Z1888,Z1888⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z303 7),Z5336,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1129,Z6398,Z1129,Z1129⟩,⟨(R u121 Z2112 121),Z7209,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3326⟩,⟨⟨(R u76 Z477 76),(R Z5563 u56 56),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1346,(R Z6686 u104 104),Z1346,Z1346⟩,⟨(R u126 Z2390 126),Z7506,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3570⟩,⟨⟨(R u80 Z689 80),(R Z5741 u60 60),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1659,(R Z6825 u108 108),Z1659,Z1659⟩,⟨(R u99 Z2655 99),(R Z7692 u104 104),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4982 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z987 20),(R Z6150 u104 104),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1921,(R Z7022 u104 104),Z1921,Z1921⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z330 71),(R Z5406 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),Z6452,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7244 u108 108),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3384⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5606 u32 32) u60 60) u96 96),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1389,Z6734,Z1389,Z1389⟩,⟨Z2449,Z7554,Z2449,Z2449⟩,Z3620⟩,⟨⟨(R u71 Z745 71),(R Z5832 u56 56),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1729,Z6850,Z1729,Z1729⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7736 u104 104),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3835⟩⟩,⟨⟨⟨Z194,(R Z5206 u60 60),Z194,Z194⟩,⟨Z1062,Z6232,Z1062,Z1062⟩,⟨(R Z1971 u104 104),Z7096,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z5439 u32 32) u96 96),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z6516 u104 104),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u99 Z2233 99),(R Z7316 u108 108),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3443⟩,⟨⟨(R u76 Z586 76),(R (R Z5627 u32 32) u96 96),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6758,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2544 121),(R Z7592 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3689⟩,⟨⟨(R u65 Z843 65),Z5982,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1759,Z6884,Z1759,Z1759⟩,⟨Z2767,(R Z7771 u104 104),Z2767,Z2767⟩,(R (R Z4072 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4439 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z908,Z6032,Z908,Z908⟩,⟨Z1831,(R Z6912 u104 104),Z1831,Z1831⟩,(R Z2848 u56 56)⟩,⟨⟨Z287,(R (R Z5296 u48 48) u60 60),Z287,Z287⟩,⟨Z1114,Z6356,Z1114,Z1114⟩,⟨(R Z2052 u48 48),(R Z7169 u108 108),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨Z457,(R (R Z5511 u32 32) u96 96),Z457,Z457⟩,⟨(R (R Z1313 u30 30) u58 58),Z6608,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2334,Z7371,Z2334,Z2334⟩,Z3524⟩,⟨⟨Z651,(R Z5670 u60 60),Z651,Z651⟩,⟨(R u63 Z1566 63),Z6808,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2634 u35 35) u52 52),(R Z7639 u108 108),(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4644 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z967 u67 67) u84 84),Z6100,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1897,(R Z6978 u108 108),Z1897,Z1897⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z308 7),(R (R Z5343 u32 32) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1139 7),Z6408,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2121 121),Z7218,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3341⟩,⟨⟨(R u76 Z481 76),(R (R Z5589 u32 32) u96 96),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1358,Z6708,Z1358,Z1358⟩,⟨Z2401,Z7516,Z2401,Z2401⟩,Z3577⟩,⟨⟨Z705,(R Z5766 u60 60),Z705,Z705⟩,⟨(R u65 Z1692 65),Z6833,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2693 116),(R Z7701 u108 108),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4986 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u20 Z996 20) u52 52),Z6178,(R (R u20 Z996 20) u52 52),(R (R u20 Z996 20) u52 52)⟩,⟨Z1925,Z7044,Z1925,Z1925⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z334,Z5421,Z334,Z334⟩,⟨(R u71 Z1175 71),Z6470,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2183 u108 108),Z7254,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3390⟩,⟨⟨(R u76 Z529 76),(R (R Z5612 u32 32) u96 96),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1393,Z6739,Z1393,Z1393⟩,⟨(R Z2453 u127 127),Z7572,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3641⟩,⟨⟨(R u71 Z751 71),(R Z5857 u56 56),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1740,(R Z6859 u108 108),Z1740,Z1740⟩,⟨Z2731,Z7742,Z2731,Z2731⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5227,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1072,Z6248,Z1072,Z1072⟩,⟨Z1975,Z7112,Z1975,Z1975⟩,(R u121 Z3060 121)⟩,⟨⟨(R u1 Z398 1),(R Z5462 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),Z6536,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2244,Z7326,Z2244,Z2244⟩,Z3451⟩,⟨⟨Z603,(R (R (R Z5633 u32 32) u48 48) u96 96),Z603,Z603⟩,⟨Z1484,Z6766,Z1484,Z1484⟩,⟨(R u121 Z2551 121),Z7597,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3707⟩,⟨⟨(R u65 Z851 65),Z5990,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1763,Z6889,Z1763,Z1763⟩,⟨(R u126 Z2800 126),Z7786,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R (R Z4263 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4451 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z912 u84 84),Z6052,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u116 (R u99 Z1847 99) 116),Z6921,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,Z2864⟩,⟨⟨Z292,(R Z5308 u60 60),Z292,Z292⟩,⟨Z1119,Z6364,Z1119,Z1119⟩,⟨Z2083,(R Z7184 u108 108),Z2083,Z2083⟩,Z3317⟩,⟨⟨(R Z461 u12 12),(R (R Z5515 u32 32) u96 96),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1325,Z6628,Z1325,Z1325⟩,⟨Z2345,Z7385,Z2345,Z2345⟩,Z3533⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z5691 u48 48) u60 60),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1590,(R Z6813 u104 104),Z1590,Z1590⟩,⟨(R u116 (R u99 Z2642 99) 116),(R Z7656 u108 108),(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4716 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z972 20),Z6118,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1902,(R Z6988 u108 108),Z1902,Z1902⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z317 7),(R (R Z5347 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),Z6418,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),Z7224,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3355⟩,⟨⟨Z486,(R (R Z5593 u32 32) u96 96),Z486,Z486⟩,⟨Z1369,Z6717,Z1369,Z1369⟩,⟨(R Z2423 u48 48),Z7523,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3593⟩,⟨⟨(R u7 Z722 7),(R Z5784 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6839,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u116 Z2698 116),(R Z7719 u108 108),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4995 u48 48),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,Z6196,Z1046,Z1046⟩,⟨(R (R Z1949 u46 46) u54 54),Z7052,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3018⟩,⟨⟨(R u7 Z340 7),(R (R Z5431 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u20 Z1194 20),Z6484,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R Z2188 u108 108),Z7266,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3420⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R (R Z5618 u32 32) u48 48) u96 96),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1424,(R Z6744 u108 108),Z1424,Z1424⟩,⟨(R u57 Z2509 57),Z7579,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3665⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z5960,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1749,(R Z6870 u108 108),Z1749,Z1749⟩,⟨(R (R Z2741 u54 54) u61 61),Z7747,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5238 u32 32) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,Z6260,Z1076,Z1076⟩,⟨(R u7 Z1986 7),Z7131,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u65 Z415 65),Z5477,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),(R Z6550 u104 104),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2268 u12 12) u48 48) u60 60),(R Z7339 u108 108),(R (R (R Z2268 u12 12) u48 48) u60 60),(R (R (R Z2268 u12 12) u48 48) u60 60)⟩,Z3458⟩,⟨⟨Z620,(R (R Z5638 u32 32) u96 96),Z620,Z620⟩,⟨Z1496,Z6771,Z1496,Z1496⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7607 u104 104),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3713⟩,⟨⟨Z859,Z5998,Z859,Z859⟩,⟨(R u99 Z1797 99),Z6893,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u126 Z2809 126),(R Z7804 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4459 u32 32) u56 56) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z916 u84 84),Z6068,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1871,Z6961,Z1871,Z1871⟩,(R Z2876 u127 127)⟩,⟨⟨Z296,Z5319,Z296,Z296⟩,⟨Z1125,(R Z6382 u104 104),Z1125,Z1125⟩,⟨(R u57 Z2095 57),Z7203,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3322⟩,⟨⟨(R u76 Z469 76),(R (R (R Z5519 u32 32) u60 60) u96 96),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1338,Z6664,Z1338,Z1338⟩,⟨(R u126 Z2382 126),Z7492,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3564⟩,⟨⟨(R u80 Z679 80),(R Z5715 u60 60),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R Z1602 u96 96) u127 127),Z6819,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u116 (R u99 Z2647 99) 116),(R Z7663 u108 108),(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4962,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z978 20),Z6130,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1911,Z7003,Z1911,Z1911⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z322 71),(R Z5356 u48 48),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),(R Z6432 u104 104),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2140,(R Z7234 u108 108),Z2140,Z2140⟩,Z3375⟩,⟨⟨(R Z515 u12 12),(R (R Z5598 u32 32) u96 96),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1375,(R Z6726 u104 104),Z1375,Z1375⟩,⟨Z2434,Z7533,Z2434,Z2434⟩,Z3608⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5812 u60 60),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1712,(R Z6844 u108 108),Z1712,Z1712⟩,⟨(R u116 Z2706 116),(R Z7726 u104 104),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3824⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5045 u60 60),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1053,(R Z6216 u104 104),Z1053,Z1053⟩,⟨Z1959,Z7082,Z1959,Z1959⟩,(R u57 Z3032 57)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z5435 u32 32) u96 96),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1229 u84 84) u96 96),Z6502,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u99 Z2226 99),Z7307,(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3427⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R (R (R Z5622 u32 32) u56 56) u96 96),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1447,Z6751,Z1447,Z1447⟩,⟨(R u121 Z2535 121),Z7587,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3674⟩,⟨⟨Z811,Z5974,Z811,Z811⟩,⟨Z1755,(R Z6875 u104 104),Z1755,Z1755⟩,⟨Z2758,(R (R Z7759 u104 104) u108 108),Z2758,Z2758⟩,Z3883⟩⟩,⟨⟨⟨Z266,(R (R Z5243 u32 32) u96 96),Z266,Z266⟩,⟨Z1088,(R Z6274 u104 104),Z1088,Z1088⟩,⟨(R u7 Z1997 7),(R Z7141 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u65 Z424 65),(R Z5488 u48 48),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),Z6572,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7353,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3505⟩,⟨⟨Z631,(R (R (R Z5644 u32 32) u56 56) u96 96),Z631,Z631⟩,⟨(R u126 Z1533 126),Z6793,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u116 Z2589 116),Z7620,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3725⟩,⟨⟨(R u20 Z877 20),(R Z6010 u104 104),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u99 Z1808 99),Z6898,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u126 Z2816 126),(R Z7812 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4372 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30122 ok30122)
