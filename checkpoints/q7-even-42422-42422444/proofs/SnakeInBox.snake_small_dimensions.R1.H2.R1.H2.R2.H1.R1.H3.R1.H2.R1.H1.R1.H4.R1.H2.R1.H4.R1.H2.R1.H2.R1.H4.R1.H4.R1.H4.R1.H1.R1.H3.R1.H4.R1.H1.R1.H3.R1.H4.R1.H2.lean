import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s24888 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117010364661170262) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 116554675683400) (lf 1351717) (lf 1351717)) (node (lf 1495239061920104516) (lf 6272640663966070390804) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 991297)) (node (node (lf 1269899) (lf 100060390408236) (lf 1269899) (lf 1269899)) (node (lf 7449600047) (lf 136347495776352) (lf 7449600047) (lf 7449600047)) (node (lf 117112082825364) (lf 7674728328156437577760) (lf 117112082825364) (lf 117112082825364)) (lf 3522869)) (node (node (lf 14161207443) (lf 98962489540660) (lf 14161207443) (lf 14161207443)) (node (lf 2039991) (lf 7010510420318724866056) (lf 2039991) (lf 2039991)) (node (lf 105784551419033653416149022) (lf 8560289140584953397286) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3441003)) (node (node (lf 18143888236565) (lf 102261024423994) (lf 18143888236565) (lf 18143888236565)) (node (lf 46734412161093) (lf 6493929530858903093260) (lf 46734412161093) (lf 46734412161093)) (lf 7047274569) (lf 1116991671687872523))) (node (node (node (lf 1204359) (lf 126453166162020) (lf 1204359) (lf 1204359)) (node (lf 6912663591) (lf 116554675683404) (lf 6912663591) (lf 6912663591)) (node (lf 14027448519) (lf 8781695095570539806740) (lf 14027448519) (lf 14027448519)) (lf 3178765)) (node (node (lf 647185) (lf 116553870278700) (lf 647185) (lf 647185)) (node (lf 12953460881) (lf 6051198663690790535176) (lf 12953460881) (lf 12953460881)) (node (lf 122610110881991) (lf 6494019616045590200356) (lf 122610110881991) (lf 122610110881991)) (lf 3547567)) (node (node (lf 14295408773) (lf 1035926877187604532) (lf 14295408773) (lf 14295408773)) (node (lf 104466155389082) (lf 7305703361494888349704) (lf 104466155389082) (lf 104466155389082)) (node (lf 6510288977) (lf 7305793463174249873470) (lf 6510288977) (lf 6510288977)) (lf 3375481)) (node (node (lf 2214846487) (lf 954868679756546112) (lf 2214846487) (lf 2214846487)) (node (lf 98530627489893313900199942) (lf 6272613637970259607564) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1648378493627121710) (lf 864793392365174842))) (node (node (node (lf 4630618117) (lf 7084360458003596869660) (lf 4630618117) (lf 4630618117)) (node (lf 7046832165) (lf 9150548947436481200212) (lf 7046832165) (lf 7046832165)) (node (lf 12396644407632502259728) (lf 8560181045397803286550) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3277079)) (node (node (lf 1695903) (lf 117654187327532) (lf 1695903) (lf 1695903)) (node (lf 169328347856916) (lf 7231799291609604079624) (lf 169328347856916) (lf 169328347856916)) (node (lf 53332287348809) (lf 7453367401470543560740) (lf 53332287348809) (lf 53332287348809)) (lf 3178833)) (node (node (lf 14429905047) (lf 8486367065097252634678) (lf 14429905047) (lf 14429905047)) (node (lf 12819325111) (lf 7453376393276635529224) (lf 12819325111) (lf 12819325111)) (node (lf 1603338648727093284) (lf 8560226107782356140102) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 864776899690758172)) (node (node (lf 12819095703) (lf 954868680561950784) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453641) (lf 7674593209172499939340) (lf 44535120453641) (lf 44535120453641)) (lf 1712305) (lf 1035933476740448320))) (node (node (node (lf 319495) (lf 85768618639388) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 1117010363385905238) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043744303020015894674) (lf 7231889373497756303386) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3309863)) (node (node (lf 11879456909) (lf 819754094670823476) (lf 11879456909) (lf 11879456909)) (node (lf 12819292339) (lf 7674566185375712411656) (lf 12819292339) (lf 12819292339)) (node (lf 1558297154224275530) (lf 7305703377987562766374) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3490139)) (node (node (lf 32437673631771) (lf 8486466144289054965814) (lf 32437673631771) (lf 32437673631771)) (node (lf 5033730115) (lf 5903624713299868942348) (lf 5033730115) (lf 5033730115)) (lf 131407143526599) (lf 136348502523948)) (node (node (lf 1335331) (lf 105559827939392) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 6125012668180596998164) (lf 1663051) (lf 1663051)) (lf 8121147447) (lf 6711509003)))) (node (node (node (node (lf 155659) (lf 1117012563684425818) (lf 155659) (lf 155659)) (node (lf 6778429477) (lf 117654455763016) (lf 6778429477) (lf 6778429477)) (node (lf 1695823) (lf 8781397857995132813332) (lf 1695823) (lf 1695823)) (lf 3260675)) (node (node (lf 42334217707533) (lf 100062269456428) (lf 42334217707533) (lf 42334217707533)) (node (lf 16040468655) (lf 5460866824533992112136) (lf 16040468655) (lf 16040468655)) (node (lf 52232775720983) (lf 8191246169420499304480) (lf 52232775720983) (lf 52232775720983)) (lf 3359035)) (node (node (lf 1220629) (lf 1035926877187440692) (lf 1220629) (lf 1220629)) (node (lf 136352328237236) (lf 7674593206973476683784) (lf 136352328237236) (lf 136352328237236)) (node (lf 122610245099679) (lf 7969876238833885413418) (lf 122610245099679) (lf 122610245099679)) (lf 3162479)) (node (node (lf 1279039888305635340) (lf 954865382027067450) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 46734412128261) (lf 5903651734897633214476) (lf 46734412128261) (lf 46734412128261)) (lf 8121032777) (lf 864791193341919286))) (node (node (node (lf 1335435) (lf 136348502524004) (lf 1335435) (lf 1335435)) (node (lf 819750800901554310) (lf 119853210615884) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966972619) (lf 6272631657866327261206) (lf 14966972619) (lf 14966972619)) (lf 3211535)) (node (node (lf 1187979) (lf 126450682888236) (lf 1187979) (lf 1187979)) (node (lf 3959857203) (lf 7231790284410349322248) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631447) (lf 7969759141945038684196) (lf 122609976631447) (lf 122609976631447)) (lf 3260743)) (node (node (lf 1237015) (lf 9150620987438333214772) (lf 1237015) (lf 1237015)) (node (lf 35738356244535) (lf 8560081958509419560968) (lf 35738356244535) (lf 35738356244535)) (node (lf 6913040483) (lf 7969885257028256448574) (lf 6913040483) (lf 6913040483)) (lf 3539321)) (node (node (lf 4228112411) (lf 105559827742784) (lf 4228112411) (lf 4228112411)) (node (lf 127008023044291) (lf 7674566187574735667212) (lf 127008023044291) (lf 127008023044291)) (lf 16040911055) (lf 1035930178205564986))) (node (node (node (lf 10000343173) (lf 819740900531290140) (lf 10000343173) (lf 10000343173)) (node (lf 1333122666856742920) (lf 116554944217172) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 6107603027) (lf 7010483408616565243930) (lf 6107603027) (lf 6107603027)) (lf 3244315)) (node (node (lf 1140957193) (lf 1035947767908483116) (lf 1140957193) (lf 1140957193)) (node (lf 12148170917) (lf 5903651732698609958920) (lf 12148170917) (lf 12148170917)) (node (lf 66526963769429) (lf 7674737337554715590692) (lf 66526963769429) (lf 66526963769429)) (lf 3375445)) (node (node (lf 14563942551) (lf 1116992771199664182) (lf 14563942551) (lf 14563942551)) (node (lf 12819292319) (lf 8560181037701221892104) (lf 12819292319) (lf 12819292319)) (node (lf 61029942616103) (lf 8191327260602071187536) (lf 61029942616103) (lf 61029942616103)) (lf 85771235917852)) (node (node (lf 53328528777233) (lf 9150539929242110165056) (lf 53328528777233) (lf 53328528777233)) (node (lf 48933703852101) (lf 7305703363693911605260) (lf 48933703852101) (lf 48933703852101)) (lf 974931) (lf 116557292929096))) (node (node (node (lf 1368199) (lf 1116978477548732444) (lf 1368199) (lf 1368199)) (node (lf 1351104630041640972) (lf 119853479100506) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 46734814781461) (lf 6272631663363885400096) (lf 46734814781461) (lf 46734814781461)) (lf 3195179)) (node (node (lf 11879587985) (lf 837768493180338228) (lf 11879587985) (lf 11879587985)) (node (lf 12819292311) (lf 6272631650169745866760) (lf 12819292311) (lf 12819292311)) (node (lf 122610245066955) (lf 8560081975002093977638) (lf 122610245066955) (lf 122610245066955)) (lf 3342687)) (node (node (lf 85232590957989897410068490) (lf 100062269800502) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13356277955) (lf 6493920523659648335884) (lf 13356277955) (lf 13356277955)) (lf 1071984270166999238) (lf 837768496066019380)) (node (node (lf 3422871587) (lf 1035933474257403968) (lf 3422871587) (lf 3422871587)) (node (lf 99739700883462732043010058) (lf 7305604288900155785236) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2039929) (lf 963886877550231636)))) (node (node (node (node (lf 548883) (lf 126452897726560) (lf 548883) (lf 548883)) (node (lf 11074289796) (lf 6711672904) (lf 11074289796) (lf 11074289796)) (node (lf 7449747535) (lf 7674728321559367811092) (lf 7449747535) (lf 7449747535)) (lf 3350935)) (node (node (lf 81000833945388945089052676) (lf 105557948629036) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226791) (lf 6272523563778688778248) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 7231871364596804927524) (lf 52232641372183) (lf 52232641372183)) (lf 3506491)) (node (node (lf 10182836931262867980292) (lf 9150539922645040398388) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1414164371814629402) (lf 8781397851398063046664) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14967038111) (lf 7305793455477668479024) (lf 14967038111) (lf 14967038111)) (lf 3342703)) (node (node (lf 86322065875085) (lf 9150566947541339553850) (lf 86322065875085) (lf 86322065875085)) (node (lf 13222035588) (lf 7010456379322219577356) (lf 13222035588) (lf 13222035588)) (lf 1630363545429098570) (lf 954863185889493046))) (node (node (node (lf 1597603) (lf 1117019160485757030) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 7114326092) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040845519) (lf 7305658333195195957270) (lf 16040845519) (lf 16040845519)) (lf 3326223)) (node (node (lf 1695889) (lf 126450682921004) (lf 1695889) (lf 1695889)) (node (lf 12550856883) (lf 8191020976244990836744) (lf 12550856883) (lf 12550856883)) (node (lf 999917878962176150) (lf 7305703376888051138596) (lf 999917878962176150) (lf 999917878962176150)) (lf 3195211)) (node (node (lf 10256632915856606773254) (lf 837769592691966006) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11732417495893935505438) (lf 7969849198544423469064) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15504007331) (lf 8560181070686570725444) (lf 15504007331) (lf 15504007331)) (lf 3383707)) (node (node (lf 6375858207) (lf 954868679756578880) (lf 6375858207) (lf 6375858207)) (node (lf 1035945575865442438) (lf 6493992581253686394892) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16040911023) (lf 954868683447631936))) (node (node (node (lf 11074117765) (lf 864776897073512476) (lf 11074117765) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 1117009263874310228) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698586323) (lf 7674566195271317061658) (lf 14698586323) (lf 14698586323)) (lf 3440925)) (node (node (lf 2214731785) (lf 126450683084844) (lf 2214731785) (lf 2214731785)) (node (lf 34638307680295) (lf 7231817306008113594376) (lf 34638307680295) (lf 34638307680295)) (node (lf 136903762043093) (lf 7969903257133114802212) (lf 136903762043093) (lf 136903762043093)) (lf 3490133)) (node (node (lf 1319061) (lf 1116992771199696950) (lf 1319061) (lf 1319061)) (node (lf 4362592289) (lf 8191291192222633558024) (lf 4362592289) (lf 4362592289)) (lf 108203214755541699262988326) (lf 98959536521227)) (node (node (lf 10625756967207516225552) (lf 8486466149786613104704) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933166948361) (lf 8560081960708442816524) (lf 48933166948361) (lf 48933166948361)) (lf 679987) (lf 6443040779))) (node (node (node (lf 9731907717) (lf 864790088797028396) (lf 9731907717) (lf 9731907717)) (node (lf 3288719399) (lf 1035947768177016922) (lf 3288719399) (lf 3288719399)) (node (lf 1531270608053633044) (lf 8560027928508030550048) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3457325)) (node (node (lf 1204243) (lf 7822284277342989189172) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 7453223270889304653832) (lf 100617327796375) (lf 100617327796375)) (node (lf 122060489244874) (lf 7674737338654227218470) (lf 122060489244874) (lf 122060489244874)) (lf 3424613)) (node (node (lf 120409073885339) (lf 1035927976699265078) (lf 120409073885339) (lf 120409073885339)) (node (lf 13624729795) (lf 7453151215494289850380) (lf 13624729795) (lf 13624729795)) (lf 1071984270166769830) (lf 98965106982964)) (node (node (lf 12013838499) (lf 9150620994035402981440) (lf 12013838499) (lf 12013838499)) (node (lf 113263322349706) (lf 6272613642368306118676) (lf 113263322349706) (lf 113263322349706)) (lf 16712007896) (lf 116557293060180)))) (node (node (node (node (lf 1204357) (lf 136348502524000) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 126450683117640) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 8560181044298291658772) (lf 6375989319) (lf 6375989319)) (lf 3211529)) (node (node (lf 85771571798154) (lf 105559559241772) (lf 85771571798154) (lf 85771571798154)) (node (lf 3288719405) (lf 7674476113383164837896) (lf 3288719405) (lf 3288719405)) (node (lf 103367511432038939215151126) (lf 7969741127546529169444) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244351)) (node (node (lf 10537312389) (lf 981883681524891700) (lf 10537312389) (lf 10537312389)) (node (lf 105015911211163) (lf 7453250292487068925960) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690018337) (lf 8191246178216592326704) (lf 53332690018337) (lf 53332690018337)) (lf 3424627)) (node (node (lf 86321998758028) (lf 1116994970223149114) (lf 86321998758028) (lf 86321998758028)) (node (lf 1630279) (lf 7674539165976971395084) (lf 1630279) (lf 1630279)) (lf 1957999) (lf 100064887046198))) (node (node (node (lf 1409359877) (lf 810733698323677212) (lf 1409359877) (lf 1409359877)) (node (lf 3288653833) (lf 1117019159478976588) (lf 3288653833) (lf 3288653833)) (node (lf 53331750363153) (lf 7453367393773962166294) (lf 53331750363153) (lf 53331750363153)) (lf 3277077)) (node (node (lf 1302663) (lf 116554944118828) (lf 1302663) (lf 1302663)) (node (lf 12550824083) (lf 5903633718300100444168) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 8560081973902582349860) (lf 1777753) (lf 1777753)) (lf 3440973)) (node (node (lf 84023517546408279781031942) (lf 7822284278442500816950) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953575607) (lf 7969876220142187741192) (lf 12953575607) (lf 12953575607)) (node (lf 1603338648727339076) (lf 8560226106682844512324) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 9060483083)) (node (node (lf 14966595743) (lf 105559827775552) (lf 14966595743) (lf 14966595743)) (node (lf 57729259987013) (lf 8560027917512914272268) (lf 57729259987013) (lf 57729259987013)) (lf 16040927409) (lf 105559559241739))) (node (node (node (lf 13221798021) (lf 1116978477548503068) (lf 13221798021) (lf 13221798021)) (node (lf 102266259726474) (lf 9150566962934502342742) (lf 102266259726474) (lf 102266259726474)) (node (lf 14430134467) (lf 7969732114849716273178) (lf 14430134467) (lf 14430134467)) (lf 3277089)) (node (node (lf 5436088337) (lf 1117019159478976556) (lf 5436088337) (lf 5436088337)) (node (lf 65424633159703) (lf 6125039683181291503624) (lf 65424633159703) (lf 65424633159703)) (node (lf 136354006221012) (lf 8781587017975575740452) (lf 136354006221012) (lf 136354006221012)) (lf 3178841)) (node (node (lf 1777825) (lf 9150539923744552026166) (lf 1777825) (lf 1777825)) (node (lf 12953460897) (lf 8781623031379431981064) (lf 12953460897) (lf 12953460897)) (lf 128108608643239) (lf 6442811403)) (node (node (lf 12953329821) (lf 981890278594658368) (lf 12953329821) (lf 12953329821)) (node (lf 57729796874249) (lf 8560199054298754662412) (lf 57729796874249) (lf 57729796874249)) (lf 1728691) (lf 126453166161992))) (node (node (node (lf 221195) (lf 981883680853491756) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 7114358880) (lf 4228243499) (lf 4228243499)) (node (lf 119311307415701) (lf 8560036935707285307424) (lf 119311307415701) (lf 119311307415701)) (lf 3391797)) (node (node (lf 12013707411) (lf 864790091213045812) (lf 12013707411) (lf 12013707411)) (node (lf 1499317) (lf 8560027915313891016712) (lf 1499317) (lf 1499317)) (node (lf 999919527894007962) (lf 7969930279830390702118) (lf 999919527894007962) (lf 999919527894007962)) (lf 3359079)) (node (node (lf 8043492070650799079562) (lf 864793387868880954) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235375299) (lf 8559955859918876213260) (lf 15235375299) (lf 15235375299)) (lf 57731273498697) (lf 1035926879402246196)) (node (node (lf 15235080355) (lf 6711509064) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921925) (lf 7674566191972782178324) (lf 44535388921925) (lf 44535388921925)) (lf 1818814) (lf 117656804655190))))) (node (node (node (node (node (lf 155653) (lf 119855827910746) (lf 155653) (lf 155653)) (node (lf 3020202019) (lf 1035944469373550664) (lf 3020202019) (lf 3020202019)) (node (lf 1495239061920104460) (lf 6494001592850987663380) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 794689)) (node (node (lf 1400971) (lf 100060658843692) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 1117019159478976612) (lf 11879702699) (lf 11879702699)) (node (lf 118761551593620) (lf 7969876233336327274528) (lf 118761551593620) (lf 118761551593620)) (lf 3359031)) (node (node (lf 12013756563) (lf 1116991671688036404) (lf 12013756563) (lf 12013756563)) (node (lf 1581237) (lf 7231871349203642138632) (lf 1581237) (lf 1581237)) (node (lf 12913153249393756454942) (lf 7453277332776530870314) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3457387)) (node (node (lf 18143888236557) (lf 1116994970222919738) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530505183301) (lf 7231799293808627335180) (lf 55530505183301) (lf 55530505183301)) (lf 66527500738633) (lf 1116991672963498036))) (node (node (node (lf 1335431) (lf 7114358795) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 1035944469373550668) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966989007) (lf 6051225692985136201750) (lf 14966989007) (lf 14966989007)) (lf 3195149)) (node (node (lf 385035) (lf 117653516124204) (lf 385035) (lf 385035)) (node (lf 105564995960976) (lf 6124985639985762959368) (lf 105564995960976) (lf 105564995960976)) (node (lf 122610110881943) (lf 7010528450110397169700) (lf 122610110881943) (lf 122610110881943)) (lf 3162439)) (node (node (lf 14295670933) (lf 98963160825908) (lf 14295670933) (lf 14295670933)) (node (lf 102816283967642) (lf 7453277314084833198088) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332287299617) (lf 7674728344649111994430) (lf 53332287299617) (lf 53332287299617)) (lf 3408249)) (node (node (lf 4228128799) (lf 963875879145504832) (lf 4228128799) (lf 4228128799)) (node (lf 98531217785703672605851654) (lf 7010483400919983849484) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1648378493358686254) (lf 954865384912748602))) (node (node (node (lf 2483200005) (lf 810733701276532764) (lf 2483200005) (lf 2483200005)) (node (lf 7046733833) (lf 981901273442500692) (lf 7046733833) (lf 7046733833)) (node (lf 14027440272) (lf 7674755344256643710998) (lf 14027440272) (lf 14027440272)) (lf 3293463)) (node (node (lf 1695919) (lf 117654455762988) (lf 1695919) (lf 1695919)) (node (lf 1387137825643986964) (lf 7305586267904576503816) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526963769431) (lf 7674728330355460833316) (lf 66526963769431) (lf 66526963769431)) (lf 3211601)) (node (node (lf 7896026205551422750854) (lf 864791191127326774) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819325103) (lf 7674737322161552801800) (lf 12819325103) (lf 12819325103)) (node (lf 1892455) (lf 8191327255104513048646) (lf 1892455) (lf 1892455)) (lf 85771235688476)) (node (node (lf 14966579351) (lf 954868680830386240) (lf 14966579351) (lf 14966579351)) (node (lf 57730333745223) (lf 7453250294686092181516) (lf 57730333745223) (lf 57730333745223)) (lf 15638077617) (lf 1116998269764829248))) (node (node (node (lf 581639) (lf 1035913683048071196) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 1117010363385938006) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 7453250302382673575962) (lf 1744981) (lf 1744981)) (lf 3408169)) (node (node (lf 14026940557) (lf 819754094939258932) (lf 14026940557) (lf 14026940557)) (node (lf 12282388647) (lf 7969714090555602108424) (lf 12282388647) (lf 12282388647)) (node (lf 1558297154224275482) (lf 7453277330577507614758) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244383)) (node (node (lf 50031738724379) (lf 9150548930943806783542) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033746499) (lf 6051198665889813790732) (lf 5033746499) (lf 5033746499)) (lf 131407143526567) (lf 136348770959404)) (node (node (lf 2617548835) (lf 1035933474257371200) (lf 2617548835) (lf 2617548835)) (node (lf 58829174317131) (lf 6272586620770541846548) (lf 58829174317131) (lf 58829174317131)) (lf 7986798679) (lf 126450682920971)))) (node (node (node (node (lf 286731) (lf 9060515936) (lf 286731) (lf 286731)) (node (lf 55528894341157) (lf 1117010363385823304) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465227) (lf 7305703368091958116372) (lf 5436465227) (lf 5436465227)) (lf 3285391)) (node (node (lf 42334217674757) (lf 1116992771199516716) (lf 42334217674757) (lf 42334217674757)) (node (lf 11745452199) (lf 5682227753418909384712) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 7969930276531855818784) (lf 48934106488855) (lf 48934106488855)) (lf 3391803)) (node (node (lf 29139004465171) (lf 1116991671688069172) (lf 29139004465171) (lf 29139004465171)) (node (lf 1531963) (lf 7969741112153366380552) (lf 1531963) (lf 1531963)) (node (lf 14967070927) (lf 7674755355251759988778) (lf 14967070927) (lf 14967070927)) (lf 3244399)) (node (node (lf 1279038238836817932) (lf 954865382295502906) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042021381) (lf 6051225687487578062860) (lf 55531042021381) (lf 55531042021381)) (lf 16712016103) (lf 100064618414134))) (node (node (node (lf 1597579) (lf 136348770959460) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 1117012562409111628) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714443) (lf 6493992586751244533782) (lf 16040714443) (lf 16040714443)) (lf 3244303)) (node (node (lf 1187975) (lf 136347495497772) (lf 1187975) (lf 1187975)) (node (lf 3959873587) (lf 7305577260705321746440) (lf 3959873587) (lf 3959873587)) (node (lf 118211661586583) (lf 8191120070829955956772) (lf 118211661586583) (lf 118211661586583)) (lf 3293511)) (node (node (lf 47830836371475) (lf 1116991671688314932) (lf 47830836371475) (lf 47830836371475)) (node (lf 34638576148527) (lf 7231979435594699227144) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181475939) (lf 7969930293024530235454) (lf 7181475939) (lf 7181475939)) (lf 3187075)) (node (node (lf 6375596059) (lf 1035933474257174592) (lf 6375596059) (lf 6375596059)) (node (lf 963883583311200390) (lf 7969714092754625363980) (lf 963883583311200390) (lf 963883583311200390)) (lf 1958095) (lf 1116994971498381370))) (node (node (node (lf 11074084997) (lf 864776895194464284) (lf 11074084997) (lf 11074084997)) (node (lf 1333122667527831560) (lf 1035944469373648980) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 6107619411) (lf 7231844337501482516506) (lf 6107619411) (lf 6107619411)) (lf 3277083)) (node (node (lf 2214731789) (lf 119853881704492) (lf 2214731789) (lf 2214731789)) (node (lf 12148056213) (lf 6051225685288554807304) (lf 12148056213) (lf 12148056213)) (node (lf 66526426865737) (lf 7969885242734605287460) (lf 66526426865737) (lf 66526426865737)) (lf 3391829)) (node (node (lf 1237129) (lf 954863182198439990) (lf 1237129) (lf 1237129)) (node (lf 7084410014100092207262) (lf 8781541966586139164680) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 57731273252903) (lf 8560262142076933308496) (lf 57731273252903) (lf 57731273252903)) (lf 1035913685531148316)) (node (node (lf 53330676293661) (lf 8043744292016778559552) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729796874309) (lf 7453277316283856453644) (lf 57729796874309) (lf 57729796874309)) (lf 974899) (lf 117656804573256))) (node (node (node (lf 1630343) (lf 9150620974244193681436) (lf 1630343) (lf 1630343)) (node (lf 1351106279510409228) (lf 119853881753690) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 48933972254741) (lf 6493992592248802672672) (lf 48933972254741) (lf 48933972254741)) (lf 3260715)) (node (node (lf 14027071633) (lf 9150422829054728552500) (lf 14027071633) (lf 14027071633)) (node (lf 12282290327) (lf 6493992579054663139336) (lf 12282290327) (lf 12282290327)) (node (lf 122610245066907) (lf 7305793449980110340134) (lf 122610245066907) (lf 122610245066907)) (lf 3514795)) (node (node (lf 102815008792731) (lf 1035927976699232310) (lf 102815008792731) (lf 102815008792731)) (node (lf 13624713411) (lf 7010429357724455305228) (lf 13624713411) (lf 13624713411)) (lf 1071984270166999206) (lf 98965106786356)) (node (node (lf 6644097059) (lf 105560230625344) (lf 6644097059) (lf 6644097059)) (node (lf 99740291179273090748661770) (lf 7674539170375017906196) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8121032793) (lf 116557293027412)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126450683084811) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 98967120789636) (lf 126450683084872) (lf 98967120789636) (lf 98967120789636)) (node (lf 5302214727) (lf 7969876226739257507860) (lf 5302214727) (lf 5302214727)) (lf 3547567)) (node (node (lf 81000834017446539126980612) (lf 954868679756480556) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 6493884492663606050824) (lf 16040452263) (lf 16040452263)) (node (lf 65427317907479) (lf 7305658340891777351716) (lf 65427317907479) (lf 65427317907479)) (lf 3522875)) (node (node (lf 10182981046450943836164) (lf 963869282746941492) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1414162721943142426) (lf 6494019600652427411464) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1004422578034032798) (lf 7969876242132420296752) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3482023)) (node (node (lf 720662262378037388) (lf 102261293056058) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 116561454579844) (lf 7231817308207136849932) (lf 116561454579844) (lf 116561454579844)) (lf 1630363545429098538) (lf 963870384875814966))) (node (node (node (lf 7158066364012550996100) (lf 1117019160754192486) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288653861) (lf 136347495694412) (lf 3288653861) (lf 3288653861)) (node (lf 1712209) (lf 7674593214670058078230) (lf 1712209) (lf 1712209)) (lf 3178773)) (node (node (lf 1302667) (lf 136347495530540) (lf 1302667) (lf 1302667)) (node (lf 12282388643) (lf 8559955857719852957704) (lf 12282388643) (lf 12282388643)) (node (lf 972895731106496662) (lf 7453277329477995986980) (lf 972895731106496662) (lf 972895731106496662)) (lf 3260747)) (node (node (lf 10256777031044682629126) (lf 9150422830154240180278) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11732412989545260630046) (lf 7305793433487435923464) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 126459072495778) (lf 8781541999571487998020) (lf 126459072495778) (lf 126459072495778)) (lf 85771235328007)) (node (node (lf 10805829787) (lf 963875879145537600) (lf 10805829787) (lf 10805829787)) (node (lf 8486466157489704943750) (lf 7453223273088327909388) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1958121) (lf 963875882433953856))) (node (node (node (lf 13221601413) (lf 864776897476165660) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 9150621005030519259220) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916739) (lf 7969714100451206758426) (lf 14295916739) (lf 14295916739)) (lf 3490077)) (node (node (lf 3288473609) (lf 7114326060) (lf 3288473609) (lf 3288473609)) (node (lf 30239992635415) (lf 7305604282303086018568) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384981) (lf 8560199067492894195748) (lf 14564384981) (lf 14564384981)) (lf 3539285)) (node (node (lf 1220745) (lf 7896161326730020814902) (lf 1220745) (lf 1220745)) (node (lf 12953575601) (lf 8560226073697495678984) (lf 12953575601) (lf 12953575601)) (lf 108203214782563847118569510) (lf 102258474057739)) (node (node (lf 10805829789) (lf 963875880487796800) (lf 10805829789) (lf 10805829789)) (node (lf 57729259970569) (lf 7674737324360576057356) (lf 57729259970569) (lf 57729259970569)) (lf 1666396739890462770) (lf 9060515912))) (node (node (node (lf 79174032212100) (lf 98960878764076) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228259887) (lf 9150621008329054142554) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522401300) (lf 6272640670563140157472) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3506477)) (node (node (lf 1543675923) (lf 7896071253637961613364) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 7674584199774221926408) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060489244826) (lf 7969885243834116915238) (lf 122060489244826) (lf 122060489244826)) (lf 3457381)) (node (node (lf 120409073901723) (lf 1116992771199893558) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161600707) (lf 7674512144379207122956) (lf 14161600707) (lf 14161600707)) (lf 1071983720075411622) (lf 98965375418420)) (node (node (lf 15235063971) (lf 1116998268758081600) (lf 15235063971) (lf 15235063971)) (node (lf 119860593516682) (lf 7010483405318030360596) (lf 119860593516682) (lf 119860593516682)) (lf 16040845503) (lf 1035944471588290644)))) (node (node (node (node (lf 1335429) (lf 136348770959456) (lf 1335429) (lf 1335429)) (node (lf 3691307043) (lf 136347495727176) (lf 3691307043) (lf 3691307043)) (node (lf 7449731143) (lf 7674755343157132083220) (lf 7449731143) (lf 7449731143)) (lf 3227913)) (node (node (lf 85771370446980) (lf 105559827677228) (lf 85771370446980) (lf 85771370446980)) (node (lf 4362477613) (lf 5534689829625983565832) (lf 4362477613) (lf 4362477613)) (node (lf 122610110882003) (lf 8191102056431446442020) (lf 122610110882003) (lf 122610110882003)) (lf 3277119)) (node (node (lf 12147990677) (lf 8486484157588052852788) (lf 12147990677) (lf 12147990677)) (node (lf 102816351084699) (lf 7674611221371986198536) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510338129) (lf 8560181059691454447664) (lf 6510338129) (lf 6510338129)) (lf 3506547)) (node (node (lf 87971467526284) (lf 9150620990736868098106) (lf 87971467526284) (lf 87971467526284)) (node (lf 47833655337027) (lf 7969687071156861091852) (lf 47833655337027) (lf 47833655337027)) (lf 61030076833871) (lf 100064618643510))) (node (node (node (lf 2483101701) (lf 85768618213404) (lf 2483101701) (lf 2483101701)) (node (lf 7046832167) (lf 136347495776332) (lf 7046832167) (lf 7046832167)) (node (lf 101553310987325458780586000) (lf 7674728322658879438870) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3162391)) (node (node (lf 1433735) (lf 1035944469373550636) (lf 1433735) (lf 1433735)) (node (lf 6863008549520194945170) (lf 6051207670890045292552) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332287348821) (lf 8781442902787499622436) (lf 53332287348821) (lf 53332287348821)) (lf 3457357)) (node (node (lf 12282159251) (lf 8043645207327418089526) (lf 12282159251) (lf 12282159251)) (node (lf 12953575599) (lf 8191237149027105013768) (lf 12953575599) (lf 12953575599)) (node (lf 1603338648727339044) (lf 8560262135479863541828) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 810733704162213916)) (node (node (lf 10671579287) (lf 1035933474257207360) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 6272640659568023879692) (lf 40136939708425) (lf 40136939708425)) (lf 16040730801) (lf 105562445185088))) (node (node (node (lf 1105927) (lf 1116978477548535836) (lf 1105927) (lf 1105927)) (node (lf 102266058326154) (lf 117654455844950) (lf 102266058326154) (lf 102266058326154)) (node (lf 14430134419) (lf 6272640667264605274138) (lf 14430134419) (lf 14430134419)) (lf 3211559)) (node (node (lf 5436219409) (lf 136347495776300) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578662) (lf 6493974564656153624584) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 8560262117887677497380) (lf 1794139) (lf 1794139)) (lf 3359067)) (node (node (lf 1777801) (lf 8043744286519220420662) (lf 1777801) (lf 1777801)) (node (lf 106115624206496) (lf 8560289124092278980616) (lf 106115624206496) (lf 106115624206496)) (lf 131407277777095) (lf 9328918572)) (node (node (lf 106113677893777) (lf 8486484164185122619456) (lf 106113677893777) (lf 106113677893777)) (node (lf 57730333745161) (lf 8781559983183671934988) (lf 57730333745161) (lf 57730333745161)) (lf 15168323762) (lf 7114129419))) (node (node (node (lf 352267) (lf 98962489376812) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 136347495727200) (lf 7449468971) (lf 7449468971)) (node (lf 118761551708356) (lf 7453250305681208459296) (lf 118761551708356) (lf 118761551708356)) (lf 3424565)) (node (node (lf 14161191059) (lf 8486367063997741006900) (lf 14161191059) (lf 14161191059)) (node (lf 16711606453) (lf 8781388844198808289288) (lf 16711606453) (lf 16711606453)) (node (lf 1826911) (lf 8191291208715307974694) (lf 1826911) (lf 1826911)) (lf 3408231)) (node (node (lf 8043618172539944263818) (lf 7822284280641524072506) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1613893) (lf 8781316788803793485836) (lf 1613893) (lf 1613893)) (lf 7047274597) (lf 98963160465419)) (node (node (lf 12013887651) (lf 126450682921032) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921869) (lf 7969714097152671875092) (lf 44535388921869) (lf 44535388921869)) (lf 15973728446) (lf 117657073123414))))) (node (node (node (node (node (lf 286725) (lf 119856096346202) (lf 286725) (lf 286725)) (node (lf 3557138469) (lf 1117009263874179144) (lf 3557138469) (lf 3557138469)) (node (lf 1495237412451287052) (lf 7305658332095684329492) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3187075)) (node (node (lf 1663115) (lf 981884780365135916) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 136347495776356) (lf 11879702695) (lf 11879702695)) (node (lf 1761367) (lf 7674737335355692335136) (lf 1761367) (lf 1761367)) (lf 3408183)) (node (node (lf 14161240211) (lf 98962489573428) (lf 14161240211) (lf 14161240211)) (node (lf 2039989) (lf 7305658325498614562824) (lf 2039989) (lf 2039989)) (node (lf 12913148743045081579550) (lf 7969786166841337839658) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3506539)) (node (node (lf 15944730714125) (lf 1116994970222952506) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042054213) (lf 7453160222693544607756) (lf 55531042054213) (lf 55531042054213)) (lf 8121032805) (lf 837769595577647158))) (node (node (node (lf 1597575) (lf 9329000548) (lf 1597575) (lf 1597575)) (node (lf 127005338427555) (lf 1117009263874179148) (lf 127005338427555) (lf 127005338427555)) (node (lf 16040730831) (lf 6272586621870053474326) (lf 16040730831) (lf 16040730831)) (lf 3244301)) (node (node (lf 647215) (lf 6443040812) (lf 647215) (lf 647215)) (node (lf 1466419) (lf 6493920521460625080328) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 7453250307880231714852) (lf 119311441649815) (lf 119311441649815)) (lf 3211591)) (node (node (lf 117110136348821) (lf 1116991671688233012) (lf 117110136348821) (lf 117110136348821)) (node (lf 855786745484361882) (lf 7674638242969750470664) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510223393) (lf 7969876249829001691198) (lf 6510223393) (lf 6510223393)) (lf 3449251)) (node (node (lf 6375612447) (lf 981890277923422272) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768226848774) (lf 7231844329804901122060) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 13503516619794991923246) (lf 102263910301754))) (node (node (node (lf 4630683653) (lf 810733701544968220) (lf 4630683653) (lf 4630683653)) (node (lf 7046832137) (lf 981901274113589332) (lf 7046832137) (lf 7046832137)) (node (lf 1728595) (lf 6125039693076896153626) (lf 1728595) (lf 1728595)) (lf 3326231)) (node (node (lf 7600842271574581133446) (lf 1117010363385823276) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1387137825643986964) (lf 7674521149379438624776) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426882121) (lf 7969876235535350530084) (lf 66526426882121) (lf 66526426882121)) (lf 3244369)) (node (node (lf 1237141) (lf 9150449851752004452406) (lf 1237141) (lf 1237141)) (node (lf 12819325087) (lf 7969885227341442498568) (lf 12819325087) (lf 12819325087)) (node (lf 65428391796839) (lf 8560262136579375169606) (lf 65428391796839) (lf 65428391796839)) (lf 85771235721244)) (node (node (lf 14966841503) (lf 8486457142587358347328) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964745) (lf 7969759128750899150860) (lf 48933166964745) (lf 48933166964745)) (lf 130857454665904) (lf 1116998270033264704))) (node (node (node (lf 1122439) (lf 85769021292572) (lf 1122439) (lf 1122439)) (node (lf 1351106279510458404) (lf 9150621006130030886998) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 48933972369477) (lf 7674611231267590848538) (lf 48933972369477) (lf 48933972369477)) (lf 3457321)) (node (node (lf 11879456905) (lf 9150404814656219037748) (lf 11879456905) (lf 11879456905)) (node (lf 12282388631) (lf 8560009900915381501960) (lf 12282388631) (lf 12282388631)) (node (lf 1558297154224209946) (lf 7674638259462424887334) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3277151)) (node (node (lf 85231410240267290920763402) (lf 981884780768084022) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5570617411) (lf 6124985642184786214924) (lf 5570617411) (lf 5570617411)) (lf 127008828350631) (lf 819754097288069172)) (node (node (lf 2885984291) (lf 105560230592576) (lf 2885984291) (lf 2885984291)) (node (lf 58829040083011) (lf 7010456383720266088468) (lf 58829040083011) (lf 58829040083011)) (lf 7986798647) (lf 7114162187)))) (node (node (node (node (lf 548875) (lf 6711672843) (lf 548875) (lf 548875)) (node (lf 98967120789636) (lf 119853210615880) (lf 98967120789636) (lf 98967120789636)) (node (lf 5436465223) (lf 8560081965106489327636) (lf 5436465223) (lf 5436465223)) (lf 3318163)) (node (node (lf 42334217805837) (lf 102259682132012) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226795) (lf 6051162634893771505672) (lf 12819226795) (lf 12819226795)) (node (lf 52232641470487) (lf 6272640672762163413028) (lf 52232641470487) (lf 52232641470487)) (lf 3440955)) (node (node (lf 29139004465157) (lf 954862083492184116) (lf 29139004465157) (lf 29139004465157)) (node (lf 34638576050203) (lf 8191102041038283653128) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070879) (lf 8191264189316566958122) (lf 14967070879) (lf 14967070879)) (lf 3285391)) (node (node (lf 1279039888305586188) (lf 9150539925943575281722) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14228693186) (lf 6125012663782550487052) (lf 14228693186) (lf 14228693186)) (lf 16644907238) (lf 100064886882358))) (node (node (node (lf 1335443) (lf 126450951569419) (lf 1335443) (lf 1335443)) (node (lf 1035927981061849222) (lf 6711672908) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972615) (lf 7969732112650693017622) (lf 14966972615) (lf 14966972615)) (lf 3260687)) (node (node (lf 1302673) (lf 6443073580) (lf 1302673) (lf 1302673)) (node (lf 3691405347) (lf 7674512142180183867400) (lf 3691405347) (lf 3691405347)) (node (lf 122609976533143) (lf 8560054952304818077732) (lf 122609976533143) (lf 122609976533143)) (lf 3342663)) (node (node (lf 47832446984211) (lf 837769591349788726) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638576148511) (lf 7305766411889671651336) (lf 34638576148511) (lf 34638576148511)) (node (lf 7181492323) (lf 7674737355146901635140) (lf 7181492323) (lf 7181492323)) (lf 3219847)) (node (node (lf 4228112407) (lf 105560230395968) (lf 4228112407) (lf 4228112407)) (node (lf 1035941177349128326) (lf 6125057699778824273932) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1958063) (lf 105562176553024))) (node (node (node (lf 13221568645) (lf 8043645193033766928412) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 116555346870356) (lf 1400875) (lf 1400875)) (node (lf 5839151171) (lf 7305631313796454940698) (lf 5839151171) (lf 5839151171)) (lf 3293467)) (node (node (lf 3288473613) (lf 1117012562409111596) (lf 3288473613) (lf 3288473613)) (node (lf 99517749035156) (lf 6125012661583527231496) (lf 99517749035156) (lf 99517749035156)) (node (lf 66526963769417) (lf 8560181053094384680996) (lf 66526963769417) (lf 66526963769417)) (lf 3424597)) (node (node (lf 14563860617) (lf 100062001201206) (lf 14563860617) (lf 14563860617)) (node (lf 1581121) (lf 7674755336560062316552) (lf 1581121) (lf 1581121)) (lf 61029808136231) (lf 85771235967004)) (node (node (lf 10625612834976808796176) (lf 963875879816708160) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 44535120437257) (lf 7674638245168773726220) (lf 44535120437257) (lf 44535120437257)) (lf 811091) (lf 117657073008712))) (node (node (node (lf 1122313) (lf 1116978477548781596) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 1117012562409160794) (lf 1433647) (lf 1433647)) (node (lf 1531272257522516036) (lf 7305649331493499338784) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3309867)) (node (node (lf 14027202705) (lf 864790089333997620) (lf 14027202705) (lf 14027202705)) (node (lf 105015642841255) (lf 7231862342004387381256) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245001371) (lf 7674728331454972461094) (lf 122610245001371) (lf 122610245001371)) (lf 3375461)) (node (node (lf 120407194837147) (lf 100062672453686) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161584323) (lf 7231790286609372577804) (lf 14161584323) (lf 14161584323)) (lf 8781695141208057757862) (lf 98961147199499)) (node (node (lf 11208532131) (lf 1116998268758032448) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385788735498) (lf 7969687075554907602964) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1693419988264484952) (lf 116554675683339)))) (node (node (node (node (lf 1106053) (lf 9060565088) (lf 1106053) (lf 1106053)) (node (lf 98967120789636) (lf 7114326088) (lf 98967120789636) (lf 98967120789636)) (node (lf 6375989323) (lf 7674737328758622568468) (lf 6375989323) (lf 6375989323)) (lf 3383707)) (node (node (lf 702640716170477700) (lf 963875879145439276) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040583343) (lf 7231754255613330292744) (lf 16040583343) (lf 16040583343)) (node (lf 65426780905495) (lf 7453232293481722200100) (lf 65426780905495) (lf 65426780905495)) (lf 3162431)) (node (node (lf 12147925139) (lf 9150548929844295155764) (lf 12147925139) (lf 12147925139)) (node (lf 105015911276715) (lf 7231889363602151653384) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690018385) (lf 7674737344151785357360) (lf 53332690018385) (lf 53332690018385)) (lf 3359091)) (node (node (lf 87971467575444) (lf 102261695709242) (lf 87971467575444) (lf 87971467575444)) (node (lf 116561454579844) (lf 7305604284502109274124) (lf 116561454579844) (lf 116561454579844)) (lf 1630363545428901930) (lf 981884783653765174))) (node (node (node (lf 1089541) (lf 136348502524010) (lf 1089541) (lf 1089541)) (node (lf 2617548809) (lf 126450683117644) (lf 2617548809) (lf 2617548809)) (node (lf 53331750412361) (lf 6494019608349008805910) (lf 53331750412361) (lf 53331750412361)) (lf 3195157)) (node (node (lf 1433739) (lf 981901273039798316) (lf 1433739) (lf 1433739)) (node (lf 12282388627) (lf 8781316786604770230280) (lf 12282388627) (lf 12282388627)) (node (lf 999917878962077846) (lf 7674638258362913259556) (lf 999917878962077846) (lf 999917878962077846)) (lf 3342667)) (node (node (lf 10256777044238822162438) (lf 864791188845625398) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 106115691405495) (lf 7453367386077380771848) (lf 106115691405495) (lf 106115691405495)) (node (lf 57731139264581) (lf 7969903274725300846660) (lf 57731139264581) (lf 57731139264581)) (lf 100064618266635)) (node (node (lf 10805829783) (lf 981890277923455040) (lf 10805829783) (lf 10805829783)) (node (lf 44535120453701) (lf 7674584201973245181964) (lf 44535120453701) (lf 44535120453701)) (lf 1958065) (lf 981890281211904064))) (node (node (node (lf 11074183301) (lf 9150449837458353291292) (lf 11074183301) (lf 11074183301)) (node (lf 837765199679471754) (lf 1117009263874359380) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14295916691) (lf 6125057707475405668378) (lf 14295916691) (lf 14295916691)) (lf 3178785)) (node (node (lf 5435957257) (lf 136347495694380) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 7674539163777948139528) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885015) (lf 7969930278730879074340) (lf 16711885015) (lf 16711885015)) (lf 3424599)) (node (node (lf 1777813) (lf 954863183003811894) (lf 1777813) (lf 1777813)) (node (lf 12953575585) (lf 8191327221019652587528) (lf 12953575585) (lf 12953575585)) (lf 131407277777123) (lf 9328721964)) (node (node (lf 106113677910173) (lf 9150548936441364922432) (lf 106113677910173) (lf 106113677910173)) (node (lf 57730333810761) (lf 8191246158425383026700) (lf 57730333810761) (lf 57730333810761)) (lf 1859795) (lf 126452897726536))) (node (node (node (lf 1138699) (lf 98961147199532) (lf 1138699) (lf 1138699)) (node (lf 7449485359) (lf 1117012562409242714) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530437) (lf 6494001599448057430048) (lf 119311307530437) (lf 119311307530437)) (lf 3522861)) (node (node (lf 1812127763) (lf 8043645206227906461748) (lf 1812127763) (lf 1812127763)) (node (lf 855784546461073558) (lf 7969732104954111623176) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122060489179290) (lf 8191246172719034187814) (lf 122060489179290) (lf 122060489179290)) (lf 3506533)) (node (node (lf 120409073868947) (lf 9150620988537844842550) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235342531) (lf 7969660049559096819724) (lf 15235342531) (lf 15235342531)) (lf 1908841) (lf 98962757812235)) (node (node (lf 11476983971) (lf 119852807848008) (lf 11476983971) (lf 11476983971)) (node (lf 119860392116362) (lf 7231844334202947633172) (lf 119860392116362) (lf 119860392116362)) (lf 1949918) (lf 1117009264881107028)))) (node (node (node (node (lf 1597573) (lf 126452897726564) (lf 1597573) (lf 1597573)) (node (lf 3691372583) (lf 1117019159478976584) (lf 3691372583) (lf 3691372583)) (node (lf 7449862223) (lf 7969930269934786052116) (lf 7449862223) (lf 7449862223)) (lf 3260681)) (node (node (lf 139275) (lf 105560230330412) (lf 139275) (lf 139275)) (node (lf 3288702993) (lf 5682263782215928414216) (lf 3288702993) (lf 3288702993)) (node (lf 119311441748167) (lf 8560036937906308562980) (lf 119311441748167) (lf 119311441748167)) (lf 3309887)) (node (node (lf 14295474325) (lf 9150566944242804670516) (lf 14295474325) (lf 14295474325)) (node (lf 104466155454634) (lf 8781415865796572561416) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332689952801) (lf 7969930285327948841008) (lf 53332689952801) (lf 53332689952801)) (lf 3539315)) (node (node (lf 1302559) (lf 1116994970223198266) (lf 1302559) (lf 1302559)) (node (lf 47834058006599) (lf 8781343810401557757964) (lf 47834058006599) (lf 47834058006599)) (lf 61030076833839) (lf 1116992772206690358))) (node (node (node (lf 4630585349) (lf 85769020866588) (lf 4630585349) (lf 4630585349)) (node (lf 7046750217) (lf 963886874932985940) (lf 7046750217) (lf 7046750217)) (node (lf 12396576851988690042896) (lf 7674737329858134196246) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3211543)) (node (node (lf 1695879) (lf 1117009263874179116) (lf 1695879) (lf 1695879)) (node (lf 1482805) (lf 6124994647185017716744) (lf 1482805) (lf 1482805)) (node (lf 48934106603593) (lf 8560145024297365651492) (lf 48934106603593) (lf 48934106603593)) (lf 3490125)) (node (node (lf 12282224791) (lf 864791190456238134) (lf 12282224791) (lf 12282224791)) (node (lf 12953575583) (lf 8560172030501967134728) (lf 12953575583) (lf 12953575583)) (node (lf 13134550210374361710628) (lf 8781623064364780814404) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 819740903416971292)) (node (node (lf 12819095707) (lf 105560230428736) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852103) (lf 7305658327697637818380) (lf 48933703852103) (lf 48933703852103)) (lf 1908945) (lf 105562445217856))) (node (node (node (lf 73735) (lf 9150539909450900865052) (lf 73735) (lf 73735)) (node (lf 26941055131685) (lf 1035945568885276758) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569923) (lf 6494019610548032061466) (lf 14698569923) (lf 14698569923)) (lf 3227943)) (node (node (lf 9731940489) (lf 819754093328646196) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578646) (lf 7231844327605877866504) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909840411) (lf 8781623046772594769956) (lf 52232909840411) (lf 52232909840411)) (lf 3440987)) (node (node (lf 972865490509791368) (lf 963870382258569270) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1597507) (lf 5534689831825006821388) (lf 1597507) (lf 1597507)) (lf 131407277777063) (lf 6711246859)) (node (node (lf 12953329809) (lf 981890278997311552) (lf 12953329809) (lf 12953329809)) (node (lf 99135754527523827993837576) (lf 8560226075896518934540) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 8121147495) (lf 136348502523976))) (node (node (node (lf 614411) (lf 1116991671687872556) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 126450951569504) (lf 4228243495) (lf 4228243495)) (node (lf 118761551708308) (lf 7305703374689027883040) (lf 118761551708308) (lf 118761551708308)) (lf 3473717)) (node (node (lf 10403111059) (lf 864790091615698996) (lf 10403111059) (lf 10403111059)) (node (lf 1581239) (lf 6272640657369000624136) (lf 1581239) (lf 1581239)) (node (lf 53332690034775) (lf 8560226090190170095654) (lf 53332690034775) (lf 53332690034775)) (lf 3457383)) (node (node (lf 8043618172539877081226) (lf 864793389479493690) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55530236715075) (lf 6051207673089068548108) (lf 55530236715075) (lf 55530236715075)) (lf 66527500755017) (lf 1116991671687872519)) (node (node (lf 15235113123) (lf 136347495530568) (lf 15235113123) (lf 15235113123)) (node (lf 42336231399437) (lf 6125057704176870785044) (lf 42336231399437) (lf 42336231399437)) (lf 15973728446) (lf 1035945571099918422))))) (node (node (node (node (node (lf 548869) (lf 1117012563415990362) (lf 548869) (lf 548869)) (node (lf 6778363941) (lf 117654187327560) (lf 6778363941) (lf 6778363941)) (node (lf 1495239061920055308) (lf 8560036929110215540756) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3195139)) (node (node (lf 1155085) (lf 100062001020972) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 1117019159479009382) (lf 12819243183) (lf 12819243183)) (node (lf 52232775721031) (lf 7969885240535582031904) (lf 52232775721031) (lf 52232775721031)) (lf 3522871)) (node (node (lf 7748434236364146507923) (lf 98962758008884) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2040001) (lf 7453232278088559411208) (lf 2040001) (lf 2040001)) (node (lf 14967070935) (lf 8560081977201117233194) (lf 14967070935) (lf 14967070935)) (lf 3539307)) (node (node (lf 18143888187405) (lf 8043735281518988918842) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042086981) (lf 7674521151578461880332) (lf 55531042086981) (lf 55531042086981)) (lf 7047258185) (lf 864791193073483830))) (node (node (node (lf 1204363) (lf 136347495727111) (lf 1204363) (lf 1204363)) (node (lf 127005875298467) (lf 117654187327564) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198023) (lf 6125057705276382412822) (lf 13893198023) (lf 13893198023)) (lf 3162383)) (node (node (lf 81605370723245044590002182) (lf 6711476268) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691421747) (lf 7010429355525432049672) (lf 3691421747) (lf 3691421747)) (node (lf 122609976631495) (lf 7674611236765148987428) (lf 122609976631495) (lf 122609976631495)) (lf 3227975)) (node (node (lf 7822230220957683957892) (lf 1116991671688265780) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564735) (lf 7969786148149640167432) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 7674737351848366751806) (lf 1859683) (lf 1859683)) (lf 3506553)) (node (node (lf 2080595991) (lf 105559559307328) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768159698950) (lf 7305631306099873546252) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1958119) (lf 102261292744715))) (node (node (node (lf 9463472261) (lf 7084369465202851627036) (lf 9463472261) (lf 9463472261)) (node (lf 1333122667527847972) (lf 9150566961834990714964) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 5839167571) (lf 6272613645666841002010) (lf 5839167571) (lf 5839167571)) (lf 3195163)) (node (node (lf 1187857) (lf 119853210615852) (lf 1187857) (lf 1187857)) (node (lf 169328347742228) (lf 7969669054559328321544) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332287332425) (lf 8560172045895129923620) (lf 53332287332425) (lf 53332287332425)) (lf 3342673)) (node (node (lf 1319063) (lf 100062001168438) (lf 1319063) (lf 1319063)) (node (lf 12819292335) (lf 8191246156226359771144) (lf 12819292335) (lf 12819292335)) (node (lf 61029942616135) (lf 8781623065464292442182) (lf 61029942616135) (lf 61029942616135)) (lf 85771235885084)) (node (node (lf 1318945) (lf 954868681233039424) (lf 1318945) (lf 1318945)) (node (lf 57729259986953) (lf 8560054939110678544396) (lf 57729259986953) (lf 57729259986953)) (lf 974947) (lf 5100863495))) (node (node (node (lf 1237127) (lf 1116978477548699676) (lf 1237127) (lf 1237127)) (node (lf 1351106279510458380) (lf 1117010363385987158) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 48933972369429) (lf 6125057710773940551712) (lf 48933972369429) (lf 48933972369429)) (lf 3522857)) (node (node (lf 14026940553) (lf 8043618184630142189620) (lf 14026940553) (lf 14026940553)) (node (lf 12819292327) (lf 6125057697579801018376) (lf 12819292327) (lf 12819292327)) (node (lf 1558295504352788506) (lf 7969786164642314584102) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3318163)) (node (node (lf 85232590831888008332066826) (lf 9150566945342316298294) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6644359235) (lf 6272559594774731063308) (lf 6644359235) (lf 6644359235)) (lf 131407143297191) (lf 819754097556504628)) (node (node (lf 2886000675) (lf 1116998268757999680) (lf 2886000675) (lf 2886000675)) (node (lf 58829979623499) (lf 7231817312605183361044) (lf 58829979623499) (lf 58829979623499)) (lf 7986667575) (lf 9329000524)))) (node (node (node (node (lf 286739) (lf 9328951392) (lf 286739) (lf 286739)) (node (lf 12080947362) (lf 1117012562409111624) (lf 12080947362) (lf 12080947362)) (node (lf 6376005711) (lf 7305793440084505690132) (lf 6376005711) (lf 6376005711)) (lf 3326211)) (node (node (lf 80999653353768227677749252) (lf 1116994970222805036) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452267) (lf 6124949611188743929864) (lf 16040452267) (lf 16040452267)) (node (lf 47834326425623) (lf 6494001601647080685604) (lf 47834326425623) (lf 47834326425623)) (lf 3473723)) (node (node (lf 46732801187861) (lf 8486457135990288580660) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414164371814629418) (lf 8560036922513145774088) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14967038159) (lf 8560199070791429079082) (lf 14967038159) (lf 14967038159)) (lf 3309935)) (node (node (lf 88521223397517) (lf 9150548933142830039098) (lf 88521223397517) (lf 88521223397517)) (node (lf 116561454579844) (lf 6272586616372495335436) (lf 116561454579844) (lf 116561454579844)) (lf 61030076604459) (lf 954863185621057590))) (node (node (node (lf 1597587) (lf 126453166194790) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652230) (lf 126450683084876) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714439) (lf 6494001593950499291158) (lf 16040714439) (lf 16040714439)) (lf 3293455)) (node (node (lf 1433745) (lf 6711509036) (lf 1433745) (lf 1433745)) (node (lf 12550840499) (lf 7969660047360073564168) (lf 12550840499) (lf 12550840499)) (node (lf 999917878962176198) (lf 7231916400593078714404) (lf 999917878962176198) (lf 999917878962176198)) (lf 3490121)) (node (node (lf 47832447049751) (lf 8043618185729653817398) (lf 47832447049751) (lf 47832447049751)) (node (lf 96111964126363120197550110) (lf 7674701293364533772296) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007363) (lf 7969885260326791331908) (lf 15504007363) (lf 15504007363)) (lf 3416479)) (node (node (lf 6375596055) (lf 1116998268757803072) (lf 6375596055) (lf 6375596055)) (node (lf 1035945575395639430) (lf 6272631652368769122316) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040911055) (lf 954868679756480519))) (node (node (node (lf 10000375941) (lf 864776896805077020) (lf 10000375941) (lf 10000375941)) (node (lf 58827831877675) (lf 1117009263874277460) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430150867) (lf 7453205266386399789082) (lf 14430150867) (lf 14430150867)) (lf 3375389)) (node (node (lf 5435957261) (lf 6711672876) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 6272586614173472079880) (lf 1499191) (lf 1499191)) (node (lf 12691792317210438565960) (lf 7674755351953225105444) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3473749)) (node (node (lf 1777815) (lf 100062269636662) (lf 1777815) (lf 1777815)) (node (lf 35738356162593) (lf 7969930263337716285448) (lf 35738356162593) (lf 35738356162593)) (lf 108203214782563847118798886) (lf 1116978478823964700)) (node (node (lf 10625756950164884652048) (lf 963875880085143616) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57730333745221) (lf 7969786150348663422988) (lf 57730333745221) (lf 57730333745221)) (lf 811059) (lf 9060483144))) (node (node (node (lf 9740205138888510980100) (lf 819754091852234796) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288719403) (lf 1117012562409193562) (lf 3288719403) (lf 3288719403)) (node (lf 1531272257522515988) (lf 7969732118148251156512) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3375405)) (node (node (lf 7674638256168252833928) (lf 864790089602433076) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642841239) (lf 7305649318299359805448) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410684874907) (lf 7969876236634862157862) (lf 120410684874907) (lf 120410684874907)) (lf 3391845)) (node (node (lf 120407060603027) (lf 1116992771199860790) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235326147) (lf 7305577262904345001996) (lf 15235326147) (lf 15235326147)) (lf 1044962122311188646) (lf 954862086109429812)) (node (node (lf 11476967587) (lf 1035933474525855808) (lf 11476967587) (lf 11476967587)) (node (lf 981897982089117834) (lf 6125039689778361270292) (lf 981897982089117834) (lf 981897982089117834)) (lf 16712016089) (lf 116557561462868)))) (node (node (node (node (lf 1138821) (lf 9329000544) (lf 1138821) (lf 1138821)) (node (lf 12080947332) (lf 136347495694408) (lf 12080947332) (lf 12080947332)) (node (lf 7449731147) (lf 7969885233938512265236) (lf 7449731147) (lf 7449731147)) (lf 3178761)) (node (node (lf 79174300680324) (lf 981890277923356716) (lf 79174300680324) (lf 79174300680324)) (node (lf 1450033) (lf 7305541231908302716936) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 7674593222366639472676) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211583)) (node (node (lf 14295408787) (lf 981883681256456244) (lf 14295408787) (lf 14295408787)) (node (lf 105015911276699) (lf 7305676339897124077576) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338137) (lf 7969885249331675054128) (lf 6510338137) (lf 6510338137)) (lf 3391859)) (node (node (lf 87971467575436) (lf 1116994970223116346) (lf 87971467575436) (lf 87971467575436)) (node (lf 14228693124) (lf 7453178237092054122508) (lf 14228693124) (lf 14228693124)) (lf 1630361895557480490) (lf 100064618610742))) (node (node (node (lf 872488965) (lf 136348770959466) (lf 872488965) (lf 872488965)) (node (lf 7046750245) (lf 136347495727180) (lf 7046750245) (lf 7046750245)) (node (lf 53331750395977) (lf 7305703369191469744150) (lf 53331750395977) (lf 53331750395977)) (lf 3227925)) (node (node (lf 1695883) (lf 116554675683372) (lf 1695883) (lf 1695883)) (node (lf 12550824099) (lf 5682272789415183171592) (lf 12550824099) (lf 12550824099)) (node (lf 999917328870719638) (lf 7969786163542802956324) (lf 999917328870719638) (lf 999917328870719638)) (lf 3375437)) (node (node (lf 10256777044239291965446) (lf 864791189114060854) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953575611) (lf 7674728314962298044424) (lf 12953575611) (lf 12953575611)) (node (lf 57731139018789) (lf 7969930296323065118788) (lf 57731139018789) (lf 57731139018789)) (lf 9060319243)) (node (node (lf 12819112095) (lf 105559559340096) (lf 12819112095) (lf 12819112095)) (node (lf 48933166964805) (lf 7969732107153134878732) (lf 48933166964805) (lf 48933166964805)) (lf 16040927441) (lf 105559559241735))) (node (node (node (lf 13221666949) (lf 85768350007324) (lf 13221666949) (lf 13221666949)) (node (lf 95668988559498) (lf 981902372954128470) (lf 95668988559498) (lf 95668988559498)) (node (lf 14698602707) (lf 6272631660065350516762) (lf 14698602707) (lf 14698602707)) (lf 3244321)) (node (node (lf 3288604689) (lf 136347495727148) (lf 3288604689) (lf 3288604689)) (node (lf 65425170161703) (lf 6051252706886319079432) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711885013) (lf 8560226089090658467876) (lf 16711885013) (lf 16711885013)) (lf 3490135)) (node (node (lf 1319049) (lf 954863183272247350) (lf 1319049) (lf 1319049)) (node (lf 106115691323553) (lf 8560262102494514708488) (lf 106115691323553) (lf 106115691323553)) (lf 128108608643271) (lf 5100634123)) (node (node (lf 10805813393) (lf 981890278326222912) (lf 10805813393) (lf 10805813393)) (node (lf 48933703852041) (lf 8560181039900245147660) (lf 48933703852041) (lf 48933703852041)) (lf 1859763) (lf 126450682888203))) (node (node (node (lf 106507) (lf 954862082686615596) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 126450683117664) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 7305658338692754096160) (lf 117112149942421) (lf 117112149942421)) (lf 3375413)) (node (node (lf 10403094675) (lf 864790090944610356) (lf 10403094675) (lf 10403094675)) (node (lf 12953510069) (lf 8191093033839028895752) (lf 12953510069) (lf 12953510069)) (node (lf 120410617757850) (lf 8560181054193896308774) (lf 120410617757850) (lf 120410617757850)) (lf 3539301)) (node (node (lf 6862900449933387776138) (lf 1116992771199942710) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161633475) (lf 8191020978444014092300) (lf 14161633475) (lf 14161633475)) (lf 66527500755045) (lf 98965375451188)) (node (node (lf 12013854883) (lf 6443073608) (lf 12013854883) (lf 12013854883)) (node (lf 981897982089117834) (lf 7305631310497920057364) (lf 981897982089117834) (lf 981897982089117834)) (lf 1949886) (lf 1117009265149542484)))) (node (node (node (node (lf 1138823) (lf 126450683117579) (lf 1138823) (lf 1138823)) (node (lf 6912598055) (lf 136347495776328) (lf 6912598055) (lf 6912598055)) (node (lf 14027448523) (lf 8560226080294565445652) (lf 14027448523) (lf 14027448523)) (lf 3326217)) (node (node (lf 253969) (lf 1116998268757737516) (lf 253969) (lf 253969)) (node (lf 12953460911) (lf 5903624711100845686792) (lf 12953460911) (lf 12953460911)) (node (lf 119311441748119) (lf 8781397866791225835556) (lf 119311441748119) (lf 119311441748119)) (lf 3350935)) (node (node (lf 12147925125) (lf 98962758172724) (lf 12147925125) (lf 12147925125)) (node (lf 104466155454618) (lf 7231916385199915925512) (lf 104466155454618) (lf 104466155454618)) (node (lf 6510338081) (lf 8191291214212866113584) (lf 6510338081) (lf 6510338081)) (lf 3252619)) (node (node (lf 2214846491) (lf 105558217130048) (lf 2214846491) (lf 2214846491)) (node (lf 56630687899719) (lf 6125039685380314759180) (lf 56630687899719) (lf 56630687899719)) (lf 13503516619794991923246) (lf 1116992772475125814))) (node (node (node (lf 1409392645) (lf 1116978477548273692) (lf 1409392645) (lf 1409392645)) (node (lf 3288637449) (lf 963886875201421396) (lf 3288637449) (lf 3288637449)) (node (lf 12396644407632502292496) (lf 8191246163922941165590) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3227927)) (node (node (lf 1433759) (lf 981902372551442476) (lf 1433759) (lf 1433759)) (node (lf 169328347856932) (lf 6493929528659879837704) (lf 169328347856932) (lf 169328347856932)) (node (lf 66526426882133) (lf 7305793448880598712356) (lf 66526426882133) (lf 66526426882133)) (lf 3539277)) (node (node (lf 14429708439) (lf 864791190724673590) (lf 14429708439) (lf 14429708439)) (node (lf 105015911309471) (lf 8781532959386884407304) (lf 105015911309471) (lf 105015911309471)) (node (lf 1603336999258325028) (lf 7969930297422576746566) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 837755301926486044)) (node (node (lf 14966579355) (lf 1116998268757835840) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874311) (lf 7453232280287582666764) (lf 57729796874311) (lf 57729796874311)) (lf 1908913) (lf 1035933476472012864))) (node (node (node (lf 188423) (lf 981870487116922908) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 117654858498134) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 7010528444612839030810) (lf 14698569875) (lf 14698569875)) (lf 3260711)) (node (node (lf 10805715085) (lf 8043600170231632674868) (lf 10805715085) (lf 10805715085)) (node (lf 11437512780695877238806) (lf 7305631303900850290696) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 50033349713947) (lf 8560289139485441769508) (lf 50033349713947) (lf 50033349713947)) (lf 3473755)) (node (node (lf 1269787) (lf 963870382527004726) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 5682263784414951669772) (lf 4765294659) (lf 4765294659)) (lf 128108608413863) (lf 7113900043)) (node (node (lf 864779649745649808) (lf 9150566950839874437184) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 99135754527527676485861384) (lf 5903651739295679725588) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 8121147479) (lf 136348770959432))) (node (node (node (lf 1155211) (lf 864791188308672556) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 1117019159478976608) (lf 7449468967) (lf 7449468967)) (node (lf 972894631594852500) (lf 7305793446681575456800) (lf 972894631594852500) (lf 972894631594852500)) (lf 3506485)) (node (node (lf 12013723795) (lf 9150449850652492824628) (lf 12013723795) (lf 12013723795)) (node (lf 16711688375) (lf 6494001586253917896712) (lf 16711688375) (lf 16711688375)) (node (lf 53332690001951) (lf 8560262118987189125158) (lf 53332690001951) (lf 53332690001951)) (lf 3359083)) (node (node (lf 1286173) (lf 9150449853951027707962) (lf 1286173) (lf 1286173)) (node (lf 55531042021443) (lf 6272568601973985820684) (lf 55531042021443) (lf 55531042021443)) (lf 8121032807) (lf 1116991672695062580)) (node (node (lf 8338730055520019054755) (lf 963886874261880904) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388872717) (lf 6493992585651732906004) (lf 44535388872717) (lf 44535388872717)) (lf 991329) (lf 1117010364392734806))))))
set_option maxRecDepth 524288 in
private def p24888 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ba0b2c07902c9059e03c816682d301e40b443a380c60e8a047c077011d0fae03e83ea8743018c1d043a780c60e9a1d2c0630749088e03082228273017c09c413380be04ca09ac05f026904de02f813687d301f41f4409180ee0242129c07b04a51b6e39286da8dab1c9436a46f18e4a1bc231bc71f0c6d1bae395872e8d431cac38446938d421a4a340c6a10d0119d635086748ccf1a8433346e18dd61b8236bc6eb0dad1b4637586d08d7b1bac35e46af8dd61aba329c6eb0ca51c0e38987028dfb1c4c37e46bb8e261aea379c7130de5183e398860e8dff1cc437f46f98e621be234fc69f0e211ba634f86e88d8f1a7c36346e78dce1c3a372c70d0dc9196638686588c0f1cb430345d38e3a174a38ac71b0ba5183e38a85d28027183c00946098c12004a303c607002538fe18681a904f20cba6e6c0f500be3732717c4211c5d38160348e049b37020c6cd4d978106365a6ccc0831b31357e0358d5e813701fc04d409780fe025a114c06904510fc604283f087eb02141fa423180d208c2116c069045908ae034822a845f01a411742558106095212bc08304ad0966041825884b7020c12d43ad80d60eb20a1c0670285025603f8094813301fc04c4d578102355a0bcc08102f105de0408176875f01ac1d743b180d60ec21d5c06b075535de1b88d769adb012c6b64e3d81ce377a71dc2951bfd38e61348e098cfa19c638986709be7011c06e8d6a8c9701e43254dc3857a08321d9c06b07651a666eb86988c9705a41298e090c951a76373869c8d6b1a7c35a46279b86088a302c0d700fa37cc29186050c4d04c607981309abb02040df863e8c5b020c6ae40a78c5a029a6f9c40b1be538de011801b00e5373e0768421018918fe076862188460312049c621012518e638686388c570174053805d0c561c7c31f8dce9c6b01ec6fa4e338d46185a308c05d00fa184470f4e318c8e1a92717c0690abe0ec2716c36307d91ac639686b09c57020c14180c487e702141f94e298a36140a713c05d1c4d37560538dd502651a9e05386270c561cac38f86170d4e389e037800707410fde04283f69c4b01a414280c49bef37dc0e84e23835201e407a82d51be9387e205805d06c6387a710c05d1c3f0f041d146318c62029a70ec05d02650fb62c783ec9c3714747084e198c361b12397c627014d1c5e39787170ba5385e02e803d07a601ba70ac51d08811a6e386869a8c93375c3244dc98026029c6e486068cdb1b9c33646ad8d3e1ab2310c621014d384e02881ef041918a631480a69b970c340538dcb02c9359e0538d670875384605384411acf359c3134e0f83da374a128c30d04a1383622584fd09c536fe0348dbe8d171cbc3454e0b80ba03440d081cd0262375c32b4e098e1a19aa703c0e1054537b603f80e11bd9381614282288ccb19f438986649b7f0a146df4df1855208146f8462f8c5e029a365c72f0d95380e15482c09c030aa415f4dff884a03126fec2cb041937ee1548df09bf3079c2a682228cbb1c7c32e4df78cae186e38f861a9beb017c0538dd5027137ce06d80a69be30afc6d883108d131cc434446238e5a188a6f7c53b1aeb174c6ba86ec9bdb014404a46698e5a19a26f5c0a701221886313872b0c4137a602380490331184635680a70c2218c26f3c62b014d379638f86a69bc70d8c24883a69bc3017c3054ddf809635aa6eec05f0261376e042841f018937666ea80a68c17182c0534dd78e3e18fa6eac63f0e3e18aa305c60b0c5918ee395863a9ba70a446e8c06905ce08a2320c70d0c95182e30586410261373e11482cf026137360d381308c8f1cb432346a38e561a8a6e5c6471b931cb431446058c0a19540e7417b810205ea6e3c0ad0545197e320870d0cbd371631d872b0c2d18d639686349aeb1cc438a42178106085a330c0851ae9183630686609b871984053860d0c5d085e1468258841f083c00d82169b8301a41488dbf83da08a26dec04d1ac105f6040817c8d0f169c2fb46138c261a1a6d8cdb10d1136ee0fb81f90bb519e639786789b73178c1cf84969b6f07c401946838e621a0a0ebc1d7023a06526dac44f09a636ce08e847c9b631cc433b4719854e088416d46db8e32174a366c7250d99185630a86db09c11a4637086eb0d2136be3648dad8e621b6a6d5c58b0be136a607482a29b4f138c6d2c5d30dba1c9438c4da3863e0c8415b82569b4336742ed467b8e4a19ea6cfc35b053f0a8414f80c49b3b00b401785329b3707f414782569b330a3412a4d978516095a6cac4bd1b27111c2364d91863e0c8c6c7c08303de0a3412b4d8d866e0c7a6c5c4ad094e041a6c4c085084e0dc41fb4d879b0e2d3c1df8b449b0f36145a983c316851a5639586949b0b0f541de8b489b0712cc6b74d818d5235fe38686409afb01ac2138d7b875a35e62ab85da83e702dc05e803283e307c40f985da9aef01ac21383aa9aeb10a41fb4d73886203126b8c0fb08c135be0dc85129adb019407280729ad701940394d698d46359e39586c087df02141b583ee9acb10846b1c06b06d20eb26b0c06501ce01ca1f7c41f07dd357e21083aa9abb0a3c12c459587ce16526adc7230ddf1cbc3774d5987ce139a6abc10502f1355622984550065354e1558329061d354627e844b09c1353e6a784c3098a269a6a7c9a3099a27326a6c221048d) (q (ReplayFast.packedGroup 6 0x8143b1468b8b4e17d216ec4e309f617e2094c10b006e1e8439f80270166050c09480b500520d2c3b382ab029e1a2c3a7830505761cec3c482dd0d0a19e415f82090e911e262f2874b0bee17e42f884a90aab15542ed47678d161cf2085c0370f421cfc01380b3028602d4054802901020c9c3da87951516058c5c481df0f4a2e4426a85f70bf217c425484ad029605141828f1704520aec2ed8555174601843e087890ece072c5ef8ac9189a0f1408547c1865208843e04ba380fe02046228be1030e2e325c8c79f06521f125c4c73f006e1ed43ca87a11516058c19383070bee16643cf82ab0d0e20cc41b852d0ec62a7612783130b261c0c3474a8b8e7a1d3c19483070e811ed601380b31e22050a3cac8090f2a0ca418387b4900b1bcc29c47b1840e3ada3c8c07f010602045c78c47030e2f8a345c145028e032230cc5ff102d0cb62ff875a819301fc040832d019100de0a780b3004e050c788803710090cb65d58bf3030a2e8a086c68b0d0900de05980270286051474d87a10e7e00dc3d88f1302c6051c78b40c99722312201bc1470166009c0a181451d361e8439f80370e7a1e440b18f16806f0d34059802702863a6c094807f0102052c1818f1502c63c5c2ff87ef0ee6132c0878b5f153a3c3c5ef8037019201bc1968df68217021403f807501060204086810b189e2e245cb8b8d15162e3c5ca81c90c31313e0428075010602040c38c47189e2b246228c4d0192186603781e706c6186278bc07f01022fb46298187173520162ff88049e2b17fc3a34f138c021d023ddc5ff0f753c4604280811e191e662ff87989e1f178415582c11afa0b723c8c79109921e623d8c6010f6213243dd47a58f760ca43cc47a180fe02040a3814503251e163e2860310351cfe0a287850e7e01fc040819303b21e8430187a49733061c0c08b988f0b02cc05a8be50f560c1c1a587850f412f962ff87a497232f940c38b90975706040c18b6a8f5306145d54785804e02cc0a28147029e1e140a180b500fe00a4040830504520aec2fb85f90be21e9425481cb0bb615543d48221173e31140c28bee9e1b115c28384f89e170a2c0fa822a9e13385c783cdc51bb93c161428efa9e07014c04b44978b8e173424b4e218282113c23d84b11c4212ca780c689061d07ee0fd81fd0bb53bfe2ed81fd06453bf603d826f0c5d3bee0f6822a9cb703a472d4ef9882e0d8c2a683a69def15341d24ef581ea1922779ceb107ed3bc628c852316a13bbe0de831902ed3bb607481b701893bae07481b901893ba621783b09dcf0a0c0f782549dbb019c76e4ee588ae3a5a771c52b0a7d3b861fd83f916d93b7e71983a09dbb01ac25a4edb885e17d276cc0eb01be2dca604c27104ea302276bc3c107493b562218aac9da7020c14680c49da30fbc5b84ecf82060c5c766c50702f9375607980f516bd186630386188c93017c6ea4165834e059432481329d9701640194ec98a5e176a763c41b0a8e0e8a762c0c3016238de71b822a9d8706ec07e81429d83128475fc42d07613aae2138eaa9bb306846ec81369d7b06f418c828d0695366618c8d989d77038404b4eb9866a0ac418e4eb78a5214ea75ac447097611ba759c6f90dd937be2948dee9d63115c2794eaf81ee05da756c45108f53aae1b883ac872f14e43788700871b0e3400e83969d530a9c753c681057d3a96228847c9d470abc1914ea18d961bbc29c85cd08d93a7e22884809d3b113c23f4e9b889e11f274cc6ff0cdd3a5e0b884f29d2b16b40624813824a0b32201c40310253a4e33a8268903f05540ca47e38d761b7a3ebc2a90625100e03e8077103e1c143f186bd080610dc3eb4e9183de095a747c07d00f63a32416c1cb0311207e03e807b103e20b4746c52b0b2d3a2e22484e69d1301fc06f80c49d0f0da41d54e85861a0cca741c1b901d61882740c05f09221c746c08138865f09cc1a7832e812709cc1a7862f0d3a0cba020c0cd07fa01040494e7f807a0eec1d18e339c6601ba73ece7b1a2e0f446884e7b87760f146894e7988ae13c273bc1bb01fa05da73ac4eb1aad39ce0728e71809a35aa737c1ad05aa37722b0c5610bb539b629985da9cd70dd41b985da9b9701ec13c8dca9cd310841d64e678db61b742704e658b5617d2731c2870545398670482649cbf005c6b54e5d83820a1c1a982e90695396e1ac82a29cb307141a54e57850e071431f4d73838a35ca72ac523087538ee0e080671c75394e1b683929b87370c08842ef85de176a6b9c2951ae5393e2168e4e9ca318dc3124e4f895a0ec2726c369094210b41d54e4b85520c3a724c2c90425391e099865f0445391621084429c8700c41c84e4183e20842716c1330c7618ca711c491027138862168d629c3b04cc32481668c73121428946098c72182270ac30b069537f630786769bf30d2c14a85f49bc70d7c1d14dcf892e1b5e36b87149b0f0b6c30985d286df0da41c9436d86de0db42ed4d8580a2025a6bec6830ced1a5e33486968c5701a4315409380ee024a6bdc06b1af5184620986108e630dc46be425180f60942397c40f1c290fb603e83ec8e5b01f4716472b883a1412392c27d1c451c7e0318df88e3b10546f1471b8aea361a098c1a1026101ce03580728e2701ac6e7471183423872387c40d1c411c3602a8dfc8e130f5c6c2406f80ba) (ReplayFast.packedGroup 6 0x136c5f28ad109da2cd41b183e88e6b01940338ac1034201a458180b900421fcc568817d1e3a1cd459585f3167e09fc3fec54d0b451fce03c87251dea2cac13f85f3167d1f560d38ef48f9717fc418473580b60b5413e87351bb11f0e2ff86030f851efe10585408f67009400a83908f0f024472881128e131c242f783070e121f2c26a83010fe61e1c3d98f130faa1efa3f9c7cb0e12135418086030ff23c4c4088cfb1e2d1f561108f168fa719ec15f47cb860e3a9a3b7c5290a711dae035876b07820f34607476b80d6019455583b515511d96035806516aa0f046a147098e121dbc182830100d601a400a80230ed61d941e08cf3046a084c665476580d2019400a80231616084c57a8dab0ec91dae03480150046084c68f8c990ed608243e94709860a0c043ea876f00d6019400a802304261c243e583bd07ae2bbc11985bf16411c2603580650e12347a3eac7d50edd1fc62458c268fab1e2c3e5c5210f9d1f261af8e7e8f1f324c11f8ce08f1701ac0348065077a0f5c582476f80d601a40328db916a20c041828f2b0ef21e2c3ea876f161233c41e287cb1e1e1f223b7c5f11b5611142db85f7064e1ff4787878f0fe61dbc3f885e50a520a9c6c347fd817a02e428984510fd21f2426087ea8fab01ac03384b31e4a1f2e035806900ce01945848c330ffa33c23cdc06900ca2c2464b823f19c91e2e03580670f1612cc3cd84bb098e1f2a3cdc7cf097a1fe23c5c7791b561e2c3cb879b10211e2e6d58779098e1e2c3ea879b888a0054011821308c601a4012801507261e6c2638771101608241c28c908f3717943b587d3054e082429487939bfa0afa3bccd1f0ef236ac67d84c1098e1e4c78787f28ef3150c1108cfb0982131c3c98f0f0f1d1d963b282090f36088440e47658eca08843bc4f2b860a36e47954b27846608d459347498e923ada795c5f100d2019400a802304263cac5858cf91932170c11f8ce69e57005401185f10426019479582351e5a2d3a795c06515ea335411c8f2a9e5f33e468ec2391a393cb603480651616005401185c3164e084c1198af49e57005401185c3042632da794c2a7041214a475b85e51ae93c3e0358067089e12ca68fc78b1b563c3a67dc797044220425a8cdb900d217d42f88b510b6e33ea5a8cdb916a217c42fa82390b7236e42f885f50b6e347a793c30504252d466dc85f10bea01942db8b508ffb0f1424587ca8f271ff411087929e4b02f40558442965308cc5944f2382e20652790c33706b53c76034806706820ac417a4f1980d2019478c8f1d1e3f325c11e8af29e3b01a4032823704862c2278cc06900ca2d4c78accfd046a335a787c2210fa936e626a806b00d217bc18383011e2a3c3c6dc8f190ff23c6e30187b29e333a9c78bc06b00d216041cf8cf69e2b3c4c6dc82210f2e180c3c34f1380d601a4787c5a70ae13b3611a8b529d4f1f3c30187ac9b73204430187be8daf178c36b8db89c4f187435483c11c4d0cbe0d1832e9c3b17542ec81fe970f2e1c12a4df783e60eb26f8c42f0759328e2af8efa99430dac1fb4c8d89d605f2632c3371d99317e6dd822898ab13740b44c4f80f601e458d831915a931260d380f50271311e1bc85da988b13b46c44c2584ee088a611c05707212fce08084ab02852fc60d6813897cb069c07a81811c392eae215837907e12e4638186de97131bfc33b4b8785620c7a29ac6770d02183c39485350bd92e0e034822b00520312412c44f0bb50b0e1c284730d9e1b4c37986810a7e173c16147a1870a172e29585388b9317242e587a08fcf0ce42fc44b788ae13c475584b68f33065c0ca804f012d1e4635e86f4872f14ac1cb85908f1b081c14d826a8eef14ac3a6c53b0e933a9c37b4745864e1a1a39fc3270bed1cf6103854087f70fec5c383f917050fee1fd83fd18751cce0148228865b1c54085c6d108d900de183810b006e0cb230cc53b06ab1bcc33e420d854e0b0201bc307021600dc5f2408b882e02262d186e70c5d00de01b8307021602241aa80b5005208a418187990e9a005c014820d01061ddc5c44089806e0c1c085874900521d34044870d0f223c52044c7e70e7e1d3405a80290452021403f8075010618643c68ca1175632945d78c8d18d230a4138873d0e661d141f183e50112022c0d080f5043637223f3c73f0e9a02d4014822901060d4c3c68b8917561cf23c6c3030eed1d3612786188e7f1cfc127807f002e00a404087e70e9a08445c888248e7f02d40148229010a01fc0418081171e309462d8c630e7e315c1318c5d06a6170462f8c6505aa0fec3c64777840a081c3bb4be3840e2f7e295853a8f23020c3c88bdf030606145f84bdf8f2201fc0418b6703022e825d5c07f01062ebc0c18c68972302341038b8a9713328c61482d519192a2e295824f0b251d3e1f384e082171eac01b810b0e921d3c0b188090f3e0aac04280811e2213dc40084510fee0c0c3c1810f058219fc3688eb510351f061f38ca48f6b14ac12787a587ce165a3d0c46f0f2b0b043c4c6810da51d9e22884f68e9301fc04081d9032d042e0858763060637c43c1410b8ec61e7c05a802901021cfc114810b040a0c0c3c1473f802e00a439dc303041904a62258d588217315416a8c22806f02cc01381430e7e1e8401b810b02523c4418183070f061d3c40481631bf6))) (q (ReplayFast.packedGroup 6 0xef424387f902a2146239ac06b00ca13ec76e806716862d1456185150e691e1e0358aaf06ce1e1c1eb8ab1847234523c3c06b0f0e0d9a557c069078a0f047974aa7847233ca418cc37047230c23b2c3c3079e2cca16cc06b00ca0b643b28aab155e0edc3d98aa88ecb0b643b283bb078a1ecc60947658e3601ac60b83db0b86306238dc06b0e361d9460b83d718291d961e283c118391c6e035806517ca2aaa28cc51915c10b6616c81ea8e1b1c3469783db1a611c361e883d31a8915f61dd83c7078a34ea16cc06b02a23c943d985bf0afa0b643b2457d8afa0f14386457d80d6019438d857d0f9713ec76e806700ca2b8c5a78ac70a3a12443fc476589f63b74035806700ca2b7c5a28ef115861cd624487f88e1b0f041e38d4a8c4f082c16385a186aa15022bec06b00ca12565a483b716790d9663f83c1190107ae0f5815506ca1684384881900d601a44188495078e0f143e5862710223c3c3fc85df0e6a17b224ac8310b421c2440c8065092a3c4c408857d0e1a2d5a24ac83106ca1684384881900ce01942ba870d158e1d9431388111e1e1fe424a85ed0aea01ac03487358e461bbc39a85a70ae5189e1cf862690631684384881900ca1fac265883108722ce41c2880a9063168438488190fd6132c1b28025002a0e4c3e5c3c707760f040348d3b1a6e33bc2e182391cf50d962d08709103207ac035806900ca0d9441887eb099605545a28cf31a5e0f341e98d3f0f963512418c1eb02aa0d9405e80b900d61c346a1847b089e20c21b2c5a10e1220641b281ea8e1b1684384870d10311e2e33c820c88f30b546934365804a00541c7847906ca1c3626286279e1e1fe21b2c0bd0156110c0128015071e11e41b3806b00ca008c5a2870d046a0d921b3c06b00d233cc3c58cf086cb332c1eb8cc885b30b641eb83d91a890b6669f83db1a8107ae0358025002a07ac16c8c1507221daa16cc5a103d60b64032806b155601a439b8c0485b301ac60c8709103215f4789881083d707ac79283bb07821ecc60841eb8e1201942d0881903d62acc169c583101507ae2d080651562189c40c8739090a01a455180671536016c2ba81eb155a10341de8aaf02b22a7c0d080d90c160b4c55385f3156907ae242806500d22a8c03580670b6e2f5455a8a9f0a9a05644088b290ae507a60f581e90c1d0b4e2a6827f1bce37941d3801106ce0d946fa82d905a617b4307872097cb2abc1de8aac8c4f01940338a9b0b42189c54f8159155e122c3fc462780ca019c0e3815d0972019c0328a9b034201a45518ab10b4202f405c806b00b61c2439c87f90a26206426c839f091e12541ce8451102212047928aad077e03642f687230dde1cd42ed8573054a17cc38b8aa703d609f416a86268e6b0dec29385391015168605e80ab00ca10d439a85a11da92f560338065153606840348aa300d62aac02d85c30b6e2a9455a8c0901ae106c2a68b55074e0034008864896ab1aa46f28d7f1bce00240994b3b87722cda594c5d509652c3e5948b0e8b431cd479285a08e4f1abc3934765817a02e4032847b089e11442898b55076e2cea2d0c4350e1201940aa85a1169d1cd639a81550ec92d46358865a8ecb2d441e287650e6a10d403480230e1a2e9e5d38235047e33e42e18ce6974f326466a82390b8632da5a8c7090b421d9421a806b00d234fc67987cb8b861e1e11c8d168ecb1cd43b2878702aa0f6c0358069047a33ca3c3c7090f0e12e42d0478780d605546a24765878a1cd40aa83c7017a02ac21a84431a951cd621a870900d21cd43b283c7183e301c7898787184215343e5478780d2301c2dd823918191d9639a806b00d2301411e8c188e6b10d439a806900d6301460a87378b8608e46054735886a009400a83bb1e4a0e4460845a1899a131c26087f51e1e1ffa21cc025002a0e4a21ac73500d6019c21a8b51187d10d639b84350f661daa21ac5a10e1210e421b8735086a1cdc3b284d908c60564055806b002a00e40798b51191206843c38bd5174e05fc04a4ba780d201ac67a80390176044c31b8657039a08e41a68e071a311e1e0c3878696a310d42d087090e6a1cdc3b284d9017a02e428984510f66120259acb35189a06145d34b35830e06045ca4765879a0f5c05e80b900d6009400a87651a5e144c75283928e6f054421a83d70e6a01ac0aa8525190d168621a83cd07ae1cd40358069004a005401185a10e6e0e4c6758235042232fa39bc0bd00d6019c03284d3089e1d940ae8ea51b051b5e10e86ea8b4310d41e683d70e6a1682305c2d504fa37622d0c06b004a00540aa8d2f1e1e0e4a21ac7350e1201ac032843509721334263852309821ffc3fa8adf02a23a6a21ac4370e6a01940358b470e6e01a45828067158610d421c80bd0172016c0128b4502aa05645558adf01e606845a884850a26136c59a860b0c5218c416982d50d621a7c59685f3169616842d1852d0dae11341f483f116812cd6034806b00ca2cd45824b5180ca01ac0338ac3034203cc0348b050c922cd613f827d169617cc596483188a2144a40ec47509b11cd61da83c1077a10d421b84390e1202f405c80650f662ce459d8735103a134c289481d88a2055424047f3817a00941f8473580ca0ed403383c115820ef459c84d902b205542428add0ed6068407981330c7a190c35886e70e6a) (q (ReplayFast.packedGroup 6 0x5600a8039004a0e42021c4ed02f100e679280130072086c032839b158209c405e8159158e035c0d081eb01e6016c04a804301220f6c0e6817f030e032c54a409180ca01f43f98b4c8087086c13880d701760194011834f165e010c03d8c4f04aa2c6a021c065166e01141af81a1043603cc02d81310c4618d404886071636078c1ee8af3022604441c082bd0086384c54a41318c7a0e743144095802600e410d806507362b0413880bd02b22b1c06b81a103d603cc0558015076a0b640e8834d069e2cac09881cf02fe061c04a8a9483a309c406b81a100ca016c01181d10cae0f6c6eb807b00f239bc58a8ad11b322caa098c1a101e6019402d865707b6375c03d807902622c5456882cf1d790f76032802102fe06047778ad487b7195c32a8dd70dd60e761ce8132873700e42e085bf15890d966c083a6843701a40328a99160500e67928038811f01dc03e8bbe8073004c1e383c103d602f40ac80ab00d20d9401c808f19fa16fc6c2879a811f0f0411c808f043608d41ed421b87823c6201cc3c1078e01a41ee803917822f742df8239179900e61e083bb00d200e43d98cec8073061c03b803901e6016c00a8023043618f431a8dc284370684068803901e604c4388821d04360e6c1ce8dc887bb0f1c1e080691e2a0f041ee85bf0f350f761e0823504720f6e2df8cb486cb0eec03587b306c90df623085da85a7061c0c08b9a817b004c05e837d05a613ec2488edd0ffe0c1c78d42d3802602f41be82d3078a07ac1e0810900ce0194384815d1e4a1f0c0348cf906b234721bec81907b61c2205ec0bd0156110c1be43db89f6124476e87f886fb0b4c00983c107760f1469b837d1e1e10e21bec01305a60f041e283bb1a6e07ac08480bd01720df42488d490a263a9421c437d8bfe1fe2169c01303d60424034806506fa0ef42458f2516120b4c3fc84cd0ffe0c043bc42d380d6019c25a8e9b09f61c2416984c7099620621bec0131e4a01945a783b50f662ce21b3c4910265004e009806b07ba0df41b38d1707ae0f6c68a85bd1a350d9e1be801300d601a41b3843507b608e467b43678b7a08e41b3437d82b20df221ac06b00d22a9a1eec06b0b7e3c943d983d387ba0f341e98d4087bb34b41ec8d3086fb004c035837d086a31f4035806918ee0f7411a8c6c87bb02ec055801500460f7221ac01306fa01a4035823918ed0df6009806b00d2019c792837d087e10d40d08830886b004c0358069086a004c0f580d1007201ac0348067079a0b640e786570c6e11e411c8c3108d633aa23cc06b00ce344461b846b887203cc2318112887f02ec055843f06a60a8a21fc1eb00260df423583cd07b2124c24680f308f20d3421f449380d601a42df8cf6891b01ac03385bf188111e6068803900d6068470581cd05aa195c69086370226118c21c446b86fa3c9400981eb00d601a40338cf1187a03cc21f834d06a611e4705443f817602ac15143dd8e760a8a1becf25002607ac035806902fe061c1be8cf117a610fc6f683dc887f01ac0348435956233c21bec17f03d6061c03580ab00d200541be809517790df60f5817f00260f640c3806b01962f5c2df837c87bb08d4664437d84722f2201fc2351961004e032806b00ce2b0c0f58013007e2b7c0d080f30266375c32b8f251686036416c81cf02fe061c0658a9685b3147421a41e984662c82021c1870085032e05580150129024603d81e70c0d010e0658090807f01ac032803f02b22d1201fc03f08c601ac032846b08722cca01fc06500d6019c25c81090172008416c803f152e010c5698179031e0572021c06500d6042416c803f152e02ac00a809500ca01ac0338ac301e6069c099863d0c6a00fc54b817f0226010c577808f8156361201fc06500d6019c56180f3007e2b4c0d38e2d03d100fe01f806500d6019c56180f300d22c1405d80b9004205e40be817f022618cc31b863b0c4a39bc0998b2d013e068418c808f15be2c5c12f8e5b16410b6625c806b00ce3a943f484b509f61c24169c7eb099a1fd20f4c03f030a044a009cf2500ca01ac0338ac305b22d140128015002617bc26b83931589004e032806b168607ac0338ac305b22d140ac8adf07ba1474207848d092603640798069160a20641698045079617b439081e90e72016c405838306fa10fc363801287bb01ac032806715860b645a2848503d6042405e80b9168e1c2421a851309b2206422885df09020dec169c2d30bda1c9c1ee42d9891213042628709103107ae035806503d60b643d987370e6a2aac03287cb0ed601941dc8aa88ed7019c032815902aa2a6c54f849117a91cd63d987370e6a1daa563c06b00ca2b7457083b515bd2b160358065158a2ccc5a183cb16912b165568b3d076a2d4a54cc3b516112a5654c83b515292b0658f83b516492aae0aa8aaa956709c45594ab580ce019456083b515892ab61df8b3a8ed701943b58aac956709dc5894aaf859e04da554c15515651f2e0aa8aa88e6f0b6403580690f961cdc0aa8c048e6f2ad455783d30f960b6403581550e6e306255acaaf079a1f2c16c806b02aa3052557c7cb0f660b640358155181d1f2e16c87b307760f040aa8f2518211e1e0ac819a8e6b055416c471b849e354a28cc6d30d020b1a16cc1eb05b23c9438d87870e6a14640a887ca8a331cd427d8edd00ca) (ReplayFast.packedGroup 6 0x4241624baf870e3a825cec0b101860a8a5cdc02d04ad2e5e2bb82a70e912e565b7849116ed195e1aa8ace811f195c0478b8f885617d25c6c6010bfe22625c5c24d1d191e563ca8472969b111c3074b3b80363812597c205159d2ca625c85f096470a9c2f2860e96431c04378863496370d541634b1989aa17c258ac96f15aa23522c1c5830f412b761308e8c95ab0a9c10582be95a310143c8853e959f0a9c15f4ac786ee311a562c1a10c912a9e1058387154d2b0e25f84c914b52b0607682a2956b082c046826895630a9c162433585620cd418f4aad953e213e2ff8601109d2aae2c885990be92aa637a86f70d021b4416285d108e12a9e1ce87910809244648885ff12191fe63fc87758bfe1dd254fc8670c06215254dc9bf0c0628ca54cc2091d6d2a5e20f83f0952b0d042fc49ff94f612ec5314845870e364a41dc2b11d9120e61b88831884e0fc2411cd2b1a520ed46924819897e297a3f2c0af01621f923eec0130fb9203634883128fff1d743bc47f993e6180c54047f38fe617fc30088f68fe7249430188fe8583042416047ed8da21bd23f4cb9109cd1f9612a803107ed11be39186790d960b042e8846e8fc30cdc2fc47db898613344ff47d788b6176a3e5c4491d1636bc23647c38a5229f23d9c7d71b6238023d8c6db0e02165a3d4c3851b291e9e301860115011e6e15386da8f1f1a04106477b8db61c023bcca4f0c0227023bac60113c91db602f8dd88ed7131c2648a1e8ebf0e1477145198a3211ca3aec6030bfe27223acc4c70976268a3abc1f5051609523a9c0af015a095401681768ea3131c26484bb1415077e0d981de8e77132425d89148e7301641c847378352372a397c0d51c4d1cb62698e208e570714767471f835e3a0238ec2791d09184606a86108e1b175c18f439b88660e6a35fc3c7155915f62be870c8d4f06ac62a467388363bda31ec2871dd9059607a816484a309e4128456d81b21cba1f6c41707d912be209872c836306c439542d984f61c7a12dc0630e39073e0fb84ae8323016410d418f8816073a021c1bf0085037e072807281bb0abc18e4095837e0b6203bc5590129013e0df8e74808f011c027807700fa18f435f820f1765026e1f983f108a20dac240404f8c7a011c03b807b009e02c42b683f10062007404d408f87e60fc401883771d2e096a027c04f008e01dc03d863d041e023a04dc215011f1afc5d7404f809e006c00e825701860fc2027cd6b011e00c402783f101860962047c63d0226011c03b8257042a0a0c35f8a8d175a08e45d8404f811e011c03c8077006207bc1f8842b009e2e2c18c85fa809f1afc31e40478c7a023c027804701c6037c07080dd00fa01dc03d809b1a1a342c63d851d0eb21a9c406409b815e044c12b81ef0e75011e04b805100fa01ec02386bf1949011e04b8051008e006c089825705061afc03e8cb315e208e464a404f8c7a023c02780b101c60fcc1f88031003a0dac1bb84f30ada026c0c884810c7a026c10a818e809f3c0c04c809700360074028804f07ea0fc4061841f04ae063a32bc17109e61764191418f8cae01e403d86730d7e315c6558ca7031e31a428e880d070e1fb235fc209040a1d72339c07900fa01dc03d840518c21adc35f81710d1219d4339873681bb195c03e807700f60372339c07900f61f5a027c01d009e3a7c1fa456d815e02c412b803107e103763af8823041609a433986bd080a0e0c3ed408f8e72023c107807d00f601dc5e18ca501ba16fc75d8d0f008e090c58c40dd80f601f465280771786340c3a880dd0ad91d4603b807b00fa2f0c04b80470adb08fc58c408f8e7201f403b81130ada02bc12b81ef0e7616fc0708bd9011e08dc5d9473b80fa01dc3a980dd0e7515b608987390ea215b410787568adb01e403b807d172e06fc089808f0b7e16d41418bd917b6095c2a4802303fa100c715842d0ad91d5e03b807d0ea72ecc047823317951d4608980970036011c028825705061cee03e873b0ea22bc411c8cb28ea308cc11a8b228e773254671823f160d1ce603c807700f610a41f883f3006200741bc837109da085439c8b8f18ae025c75d80dd18ba08fc567473980f201dc0898257015e0a3c04b8b9d172a2e342a6857308051cde03b807b0f4e1d4c39ac20b04d11c9e0b881ea8e0f07b411446578cae1f82353ce8f04163a4c383465780ee01ec3ab820b0fca09a474c8e8e8c7b1dec3ba8e8f0e0a1af403e80770eda10143a8807b0e0e19d431e853704d118f63a887750ef63a3c38086f117c518de19c85f68c6b15ec3d84633850a08ba312c2491d6e188e37786628adf1a9c000800d1dbd12be171822c89273a6c1c6448d83da08b223cc5d70add11ae6e2806e887f0abc18f443981c6026221ac1e718490f7622b8507095d0f6e2838eb0873b0e1c77142d385a61ea4629439b87820f4a16cc1051919086e0f7821083d7114427941e38bb60db40e8c5310065073e1b083f907d104c62ad8df0822707d46cb40cb837a0c6414682e901fa050c1a5814f02fa115c63284ae807f1e3c11c803e817b02f441c8209107502f61028207108902ee05d89c1097e279a05dc4bb0986272204ac5d51b760246142822a80b709cc06d8e10802b01e407a81a71b91004e00a80131e4a1ecc0338ab507760f0461d4039889211b2012c4db0a25)))) (q (q (ReplayFast.packedGroup 6 0x1d323c6c20712020a6c2c38cb30b7e334a384c9170e1228323acc8ad1ca2289c4a68a291c42241225ec52b113226dc47b89cd127a269c44a820b0bce112c1538383176511b632b808f860a0b0c180808f11a6293473f84059462248c4b68a6b070e082c567867d0cfe1bcc36887bf165200e2047c08f060a0b0c1808c610a56389c107838d0f1a101443d88c1110e08243ac4405936a14ac23684b90be215d42e586ed0dea1bfc35e84bd07ce101466044bd94ae12f4506446d936a14ac23687cb07ce0a94660820b1c0d1e364a689f7120a0824384c5871815023e1618305060226f40b881971a32021c04785750b6613ec285850d0bee1c241a18e89032a04244e989b508e21e3422388c0936b0e1c4da478d8b961bdc33a878c93a731b448649bd913223dc4e689c1127a082c3ac44998932138a236ca571452111c1c3846c936b0e144fb474d8be215d43a64759854e14ac2238e2a88db081c23687ed1dc50b0e161860306020c146da8759112a135c6098dc90be20dec63484450aea16cc0af85f509f6138c36e86f10b96360c2a047e38fc6100247ec5e70896376244ec4230a2522564da893b1396225c4ee88f5134a179c105852b054e0e0c29f86ed0c1e11146e447598586195e2288dc885870c141618e810c060c043ac84d50be215d432b89bd1716277232bc6030cae11246c2899f070e0f9c69585cb0a2e185630a86ec8caf26d449d88f50412195c1ce475998c2180c3ac889d137a23f44ee89d3041612ec6c38d488eb3180c2958aa708920e343ac8e851a2e083c1048895070e0f9c6604aa78c0626d449d89cb11ea0e1c15384bb1367179c68a48958b0e267a161ce810c0605c463b808f09f6142c2868709060a065c68c8759010e15d42d985f706863a240ca8109112a23f44d68d830585225630187591d0a111422384f711e626cc44a83e1154d3a163018d851a56267a740c603138e26c4449830112720c14478820b054e0afc33e86f31dc60e0c4d04c15986e30542fc4e7f91a6248c105830112da2b3c33f86d1146231dc52f8a4d070e365450a4daf87ce36ba73dcee307062802728c90515aa25320ccc199121938b65148383141938ae2f38dfd159d30de61b85f89c4f290c4868a3d12aa0664710c44b1c27179c1538dfc9c23275c3e589b6833322dc56a8954832f06640a881969c0f245c4708913121a240422585e7097a0e141964c6d92aa31b46054b298aea2ca25e9c44517a537b615385e70db537666d28d5097630c8c0cc82a51761372e1bd853e9b93047426b847c9b8b14ac2c94dc384d236c45ef4db99dfe2f6a6d8c6750ded0b06160871698172b3c1aa8bde8a9f08842a74499981612626d7ce8b1b3f2e442c8446180621182238c4710fda172a655ccab1901366e2bc8eb69b3326e44d48c8913d5365e4dc84371351361e2c389ac971726b444e84c7040e35223e5c3e7070e00e43e586cf02be1c0c5c583229b0b131c3d04d8393d6082447e4d5b9b5a1bb26a9ce6b076530fe6d686ff187d35261c380391a871fb42a04d2b870e042a35bc52d0d6d347e54d8d1d8c0226da68dc681165d1f4e15387d29a33207c2f84d1791da32244774d15888e0cb2688c2af1a1f05c46c88d0d82360b32047c171011e13d2685c0c1088533ee19b80dd187a095a649c599192533d60b584310a2533962cc873e99c710a41f94ce188b2176a655c6dd0d9a00e261fc3e71ab213942e68aab89f62aaa40fc159103d182619b8c3e855b10a41f84111855a182408847d38fa61b72652c14117b9324e27d85f4991b07640b58c8c8d6f183c36d86770d6e1c0415f8405880a09842cb4c8d8a1e367a644c44907ce131c1c0843708da100435dc6bb0d9d320622484e298ff28cc3ed8a6d1ab22a0217ac14105e90e3e00d8031071d31f61a082b1152a17dc2d58d9b0a2612a42ed4c778a0e3b92266c4cd138131b610288b68fb729b42248a4e8ea311c452744cd899a2682262c4c50ea21f6c63644c5898a31f463b44c5947a293c2628a0098fb12fc2658a0698f702040148bda98ef285c25e8a6098db29042608a0498d304740eb8f030331319619b87e10bee10c428980b3182931861f98b8f88522e3a62ec917120a35644914c57863e0c8404182b898ab13ec3f04c538102020c1904c4f886235ba626c0b10a25311e4668e0d11890ae615b82b9006530fe1908083187d30560df8c149883112c4ae4c3f866e368c1908c3d851e17da61dc5df0bc225725eec2b106822f7417a4c378a2610c42fb4c338186144a618c31d1b36176a612c36b07e130860ed835a858311142e882c10901307e10282be983b057c6ac4c19888a11ea60bc42f0755305605f81c51b45304e26b8c0898230ac41a0831e981f0934606c2b106820c721fac36b07e9302e36a86dc981304742414c0794da301630189de97cb14c42ed4bdd82260c725edc323063e0a3412b4bd9823a1202412c2b110490f3e1ea83cf078634b25e9c67b0de20b145e9853e97af356c2f64bd588a211ec752836b18450836084820c96372c6c7714bd386f604242404bcd82123a925e5c05900aa1202192c2b106492f2630188fc97870a9c3c9410b8216172a3d0c3850f42042e08586f49783111c52c4bbf94f6180c4f64bbd8bfe18044f04add8d761c0c1ce8add08092ece6ba8ee29763) (q (ReplayFast.packedGroup 6 0x446181810b811e2efa05dc0bb18ee0444085812d06fe182419b87e10bee02040af816b09f6143c1c58ca50d76234c43d88c7110e14ac22485e10a691aee35d881505851aee29582c30d0e1dc440187971022082c22485e1054e15dc6ba8eb68a6b0a9c6d3438b8c12020429a437f821604441c5811106fe04b408580bb18ee023c3fc86010fe614ac4eb820b0892329428bc93d087f17845e1438b8c0222621bfc12d021602ec63b8111055e023c3fc86010a56275c68f8e1108920e1c2f584710a72042437682cd1b5a30746c8412d817604443f587ef025a04440478778821702ec63b8111011e2a0452788d514da1f6c1bf838b0c121f84085815f09f6249465284e304161f4c4b7438b811e2a04295881b071624942fb85f90b3216b427d8da302be138c36e86df0cf61c0c58a8c0f0b250e2e21f815f0bee16646d78d1e86ff04440478a81149e23541a0837f124a082c58a867d0de60e74519437f866e04440478a810a56293c05d8c7714da235468f83e7070e0dfc0af8e8b0dba1b7c3788adc86ff0abc3ed8a810646364412682cd0b2e042438086cd0ea104462ff80bb011e1aec1bf84990ec61d84088437f8d7602ec1bf838b0c06145a1c5c37f01761aec36a8449011e0e2c30487e1194a17dc040815f02d613ec28784e30dba19ec384820b057e0a9c3ce82c28e131dfc1614517811e31dc3e289f30bee16b46d1815f0a2d1b560478c77180e31dc40488070223044430446bb811e0cdc24c8337011e02ec63b837f0716301c301833711fe27cc10583370d76131c4d746bb937e0e1c1ce87ed00710e2e1578c7b071614d630483370fc205ac2fb850f19f6008c161438b8bfe0e2a290cc7d17b9145e29589df0bee26fc2cc8dae8933180c44f438b855e31dc04787f90c06301c22489bf0f960f9c1c385170a421f8c270437f8bfe02ec04787f70fea1d74096c609066e044664687e082170abc30483370fc2057c2fb80dd09f61664618824d088a37145c884e2817702ec304817105fa04441bf812d18761aec0858a5f1182244c4ae8a570a56082c15384490f25042e35d80bb05fa04440968c3b06fe0cdc25f84470716042c4b684990d0e1f0a085c0bb066e04441bf812d0d760e2c22384bf05fa30ec29584990d0e25ac2bb810b070a251a24cc2a70c1e0cb429a8721057e14dc2f6438b888e12fc4918687124215dc0858385120104b605d860902e2044417e808f1502235453087db12de14ac2f38303025a24921bfc0bb0c1205c408882fd011e293452788b7147a290c4aa852b1876112c35d890d025b082c5e1411181760bf4304817102be0cdc047817f0bfe04b435d811106fe296453388c512c61124295820b054e1a1c53285e50f250dfe304817102be0cdc1bf88db14ea25dc10587d31c190dfe22384bb0a560dfc27e8e0d19561b741c28ded12910dfe22388cd12ce179c15386870c1e29cc3768634825b17fc5208a55148e2564295844b1c1a1b746f683031221044648a891d0f021df449588e50e76111c27e8e0d0a56179c65584990dba0dfc1c5812d0d9a1b6c0888eb48d770c0c05d446d9bda1b7205dc08f08da02ec3fc87790fe614ac35d86d50c0230ec44c89cd127a082c2238bc28dab298422386b68d7730440b886568d6f25bc7098b14817711b404786b70ff217fc30187f30a56275444f80bb088e082c35d8657128a0a9c71546bb888e05c460889bf128a0e1c15385e706591ade047875c8caf0d046088a95092f33d42fb446d811e0abc688846d0ff2347c3bc84970c02235408d82cd040e36441ce815f0dda36b463f449793ca273405d8e1088db3444157808f0eba17fc30189df13aa27cc4df80bb0f95023e183808e880b356c77142c38b5a0a7c61080c483330f9c47e41978c1205c4632408f833236d40478197145a29e40cc8c7714d20f9c5088c61119e29241c68381060a247c1078205198106660478197145a0c044b488cf14f2296c2f38199060a247c15382c314d20f9c22584d7182636ac1bd86b714ed0b0e32b8199811e065c52d8a2d060225a44678a49060a247c50883811b2a346c3694197811e180c0cb8c771b6a06620cbc08f0602180c49f830511f20a9c4dc89eb139e26a4260819713b20f9c27e8d5111fa1b74293852d0daa27a424b858b0b4e0e642b441978c06023c4e786570c06023c4e181971b3227620cbc08f0c06270c4dc8171032e365c4d480870702365435d8406833327646cc89c2811f023c63b830505860c046308db50332234c2028a4c833336d4236819910f6231c45b838d04121c220cccdb508da1d64105838d0eb6225437b86810e12066244ac39d1cf51d6e44a89648eb336d42368917121a0e341038709870e0f9c1078cc088db22b47288a21120a082c33e89b50de63b8a047c08f060a0b0c180846d11a628c4491896d142a082c1c18acf0cfa1bcc3df8575097b135c2f8446d86020c14161852b08da1d6425e887b118e1d6c4608887114a0a9c60a85e708960e0c38b83270c1e1a1437682db1dc608dc2e544bd85860c14180852b08da1d6425e896511c2251c1f3820b07063b8c56886ed0dee021c37f8c3f0d02165c0af824d176112f61618305060214ac2368759011e12f46308708912b245c716820b159e1e361aa8ee28e1314ac10782070e120f9c3c682a709ae) (ReplayFast.packedGroup 6 0x249a437c86f11c60814444486f8412081c43747338e660312568c03b00dd2aae1e28cb0954f36ec1154a7380560e42532cb4709ba2d0252fc429194129660fa855d0455295e28080f109b605e2521c5590bb528fe20f8c24945305dc4f5c01913d50c461558310944f06fc0bb49eb805e0e424eec031005e0aec1b649d38096084a431c8490442218a4e7c1f5051608a24dec42706e20eca4b5c3bd1ca90dae1b582ac92a30a4c117492b8b4e15a221ec40b0879244626885f086f3175427984f706f20ab2416c1251d49193e155882d0652193c344831091ff01643bc46918a0e39e2271c69109c5231e25381fa9183157c6b148ad839e354a310c0e700ca0714310489588260d8c1d0404381fa010a41ac1af1c45004e301801290530eec69c48178bfe004a307c2a90c1d205675985508f9f0aac19482da8027004c3e74811851e07ec5c3480f8ace1332405c2f904251c760d4871c856f0adc18e460b80c2182a045c07d0115024e0d18092900f017c5aa472f879a00f403747118e5e0f046bf87110022000c76f480380f21f523fac04b1b6d1fbe29783aa8fdb1bbc2a045b18b6217da3f5c5ab1d291f6e1448eea8fa70cf419d80c48f97020404284f68ea315f459c875116ad05f6228845502f91f0e66d8b57046a33fa132c24f04c91eb612787090f4b2e242c9479d8d021ca42f64779810a1de23cdc79b1a0a2f3c1308cb68f371e6c12e826317891e6e5db825f19511e5e05480b505451e4e22b85da8f1b093c1874787815a342a3c0c0bf1b8d1dfe0de817c8efb093c3d9477986d600ca3b9c22114951dc609980090dd5073606881cc8ec731044b2476186ee0fda3aec29104551d6e21683ac8eb312443ea475187722d1239ec2ad09ed042e0858bc1148d1cee0b684f28e4f0ad42ed4721840a091a384c2051c010ad615982b481e703cc70542b5856a00ca2b7c42308851336149822a83a705b40e981948997133426584c9134d03ee031856e81f303e407d85da8e0b1e1c23e46e185520a9c49846dd886e0e042638d368dab168415f46cd91b2082c49446bb995233442c78cdc8d6f0da41d745918a56164232bc7230bd917ae1a0868689cb0e1c2724535866e0d6c2da85f68a2f36c413544e5870a27f224bc3850b0e1cf21c5c34306ff16b42fb416b889637f2085c4490896290205dc0130f59023e05d816b1016203c0478a7b02162ef20cbcb911ab105ae2ff816a82e3130c51f416b8176023c415882902162efa088c2a711f902ee04781710176205440b87f902170cdc30485f702d6044205dc0bb032e0dfc08542dd8f1a0afa085c2dd0c02042c0cb80bb0a5605c428b410b832e05c408582af011e1dcc3b884970fe50dfe6da838a85bb05c4047819702160abc492837f0175065e16e80ba82e317fc0cb808f106a20dc0b887f9092f0cdc30487e1191a0e2a0b8c197011e05c430487f888db17fc49541978bfe065a0ccc591172213920cbc0bb1b6a065c0cc438b866e182424b87e0833302ec295810b05620a94047860313aa251454d82dd0332301a16ec10b0bb21c9c0b884f70a16047404d410b821631ec19b8d8d063a05ac61e8257004604442fb410b811e1fe405d838b05ba042c295846d0c02145e44c820b1b6a18044eb8657139a112c28b446d81760e2c16e810b011e0dfe6da8a6d0a56298432b844b0d6d074629781d085bb042c04780bb05ba248c3fc812506fe0b3216ec0bb08da042c047852b05ba12e42f585350fe60cdc6c6831d02be05c4482824d122e0f9c2cb87010e0a1bc4370853918ba0dec60c45358bd612e42958601021604941668ea508fa0804222853b0dda36b46c8815f011e0dfc4eb8d591a3d0b7629580bb08da042c04782dd10f61fcc19b8d8d063a1a1c0b88905049a248448b83e716423a3216ec10b024a0b346c8816b02e20b34100860106fe0b7449e85e10b0a2f5c29d446d8216023c23689248a4301641c88031042111b6085808f017604941668d9102e229b40af8201150236d4530844b08da1bb46d68d59146511b65ef8587142d042e2ff810a85bb1484606410b817636d408542c78de219ec16382bf0212173c6e5848082171aec17e86bb0a6a136c04782dd1b1a057c366810b11b6222c4628c470a56112c236410b82be082c36a8963066e0a9c085831c8dab383436e86df0cf61c0c36a8acf12ed1b56225852b1bda0cdc18e8951049a1e92366c92b122a14ac70683370dbe0c74381824d0b2e0f9c48546bb8a6a136c32b808f05ba14d43fc86bb011e14ac30189d5128a2a6c15381988d77023c3f945358a6a0b7404780bb0716233435d820b1b1a0cdc17e831d12ce0a9c085c1d902151aee05d808f0716247229ac0bb011e301c1c5c17108a236e216ec0bb0bfe0c0c16e437f99f60cdc0f7831c85bb023c3fc808f024a0b346c8817102be08042958603180e26fc1f382dd0a761bb46d686ff1556139216ec587135d04b65a686ec8217093418c835b052e398415f40bb8176042c0968a7914920dfc48f838b0c12057c0b88a6905ba0bf44b442dd88920cdc2f082a70d0e29dc29686db0dba0b721c5c0bb177a042a1bfc303177904b62ff810a822316ac161410b8176023c5288a850222249c0858609066e057c0b88a6f089204b436e868705fa2a0c4b9852d0bca1e6a096cc551901))) (q (q (ReplayFast.packedGroup 6 0x2d8c5b58b5d15ba2bf61198b6495bb036c17980ca8227003413a80db081a018c31886c702261102355cf0b16cd12a611f8b6282270d8c5b8835d055a146c5bb405b881a018c1df8245047609045448b6516c6055c7078b6116d6068c0898ec706ba00341b1805b16e214741568b76822709045b182451512055c5b0823b16ca383c5b581a301b609d420680631bca379c03d811316cd032e566819f034a068c5af8b7716d63b0c25480cb179e2d92065cec3095a032c5b38b6f02962a240a78b75078a1214355872b8be62dea355c6ab0ce6001c71946ab8836153403d827f00ce01841d182350d5637943568b630c1a187c16c82cf15a6379c0a387c900de2d845b68035033e06940d18b5f16ee2dac04080fd1d8612a40f8872b06da00ca569c0d1159b051c5b04a93803a3582548c54d06be106c1d34a8f88fa36cc757492b92562ce41e08d3692570ed41dd8b4e905f2ef45df44998932235224ec49d0bb520862538dba9037206c130825d1701206e5be825f18550fe61fc8c1b07fa2dca1fcc3ff07f22dc2400c42f101e159c01883b28fef068424581368fbf103429183bd08811f6600e83ac88f301ec23c47cd80b20e523e2c3f9087a163c36186b107d51ef602b8126887b0fe421e47bb81aa0f5c2208e1900dd1eae324880700220e823d1c323037a0c723cfc15b0e851e0e3a5876998ce08f456b474b848608dc56c4747820605da3a1cb0f0e8e20243a18b0f0e8e20245754747961e0904121823715fd1d0e11d8ae68e830f041da8b3c81930f2c69f401f803e1614064874305fa00da064c0c9003d1cce2ea892a85a718043dd40cf85a62ca2064c6010f79007e064801f016e00ac00b83ab089e134c1c8847a8193007c064802b004e005c014868b1bed032606780c88a6f0f9c6cf84e0819f13ec29b88370fee206c00f8399105614ac2d3874110021ccc25d8447019e1eaa3a0c82b0fee02140158017010612843ef8393098e0e1469e8d090b1e34d2399c399100212ec22387330f3e18dc3e247338bce0aac6e740cf962e033c3c1879f054e179c6e74537816e00ac00f83ab0aea2c6223cc2791bc10f4e1278d028193007c01580170052009c6fb407f8bae15a203ac575078e0f4a00fc07516820c043a58575047a17c423c8305016a02cc1a5801f016e02a4399807f0102135c0aa8159032603243a086030e8d032603f80810fb203245d187a3061a1da223cc5750be208f400f80b3016e02a405a873300fe020c040815502b2064c19184790f9a14da3a5c2ff0e95202611e82450486323a3fdc7091c1209923ecc07f0106020462d8bbb03060614639815118011f365d187a3030206145cf474b806e1d0e19b8c528dc72cd456e469795221a5c546825d15251a5e12f826115d514de3a585810e850f0e05a80b3006e0d2a17dcb630a6e2db203ac075042702a472f41e582b617c2067c08301020d04192407580ea2b4c4048c5518c2151c2a582cf016a01fc00b80830052020417d822b04262b9c57e8acd151e2c440f28261019e2c0438e869704a1033e17485f3157a1b8c586407595a6202405a8029046202140418075019e2c1c62b8b110a8e20ba03ac075019f152c410854b0fb101d662a8027016602d4014823100ea2af40a18485078501d605a802904620214583841300fe2a3c0408acd01062bf403180b7016601d407a81a70dc62c342f98b0104f20c341e184850a26136c0b48641014e03340678aff0b762c221e1c02b002e15d43e6857907860ee441587fb16162c0c26883928f9b1f7c58c87cc8dc7020456681a7010a2c1c1b184130056005c24884dd0a0a1b8c6f283a107720e445814c5795fa163c5884ad395a61a1a5a0c82b0b0e1f7a58bc08301023a8a589c25b1c621a9a569c5750b4e02d40148dd10ae12a465488ae904c62c4a404cc5d10122d042f98b1690130204569808510112c5e0408ad301062c5c00f802b002e2cb462b830d0f552d060418b17010a2d045a5858f106d317618080b5005208a45828017046e3172630c57b10551f1630187c494cb115c27c480989ea29944044c5d9e4e2bba62ac8210fb3161c3ec4a27806200bc15d44f189ee289c2784c4b8a0e17d2623c5ff1279310619b8339006d30fe2ff88e0983b07b44074c1981a601ba60ac4ed1add303e48f820710f530361048205119d302e2e782be948329042ff8a3c97f703440374bf7840e21da5faca01021e215a591c52916452fbe2878e6497db180c53f4be992de1fa630189448b2b06641f385950b9a1fa20ccc3e703312f9e1548721849e0c4a2a7c5e50a9d1996332872097c306e43f0431b8636013c6184bdd8412302a5e7c29118bd2f161bb84e907ed2f0e57983c519912f0600d8e4297670a441738c5e8fb710c43ed45118a2217e25d8c2b503c52e9622b87609727088415582da961f2e2c5878af897172e2c11c823519712e2e64e823f19d12ae60d3819f15712e262278141096518562fa8e570bed14e6224852b070e14e41f386148e9f112c3a74b55852208a25a6c28f04a91f3e2f282210f9d2d1e21083b0962b0e0c29c4187830e06140c08ba4830f2e4c0c38c4a95bb2c545b747a395ba2d923b4c7a3021e1da2594cb7517da060c5fd4b2197ce060c5fa4b1597ee060c5f44add97c2060c5f748e3803235aa444c205040e) (ReplayFast.packedGroup 6 0x1aa2456c491074903d605c8b79151203445b5819d017e017407a82cf0e0e273c1178b6316ce157c2ae823f16de2dec5b4841b1676186c56883c1174903d605c8b79151203445b580c1017e03d45b1823f16d216e45bd828110162dbc2af822b1e1622b45b38485104201ec5bb841d0ed9202e0ce828108361cac2488b77037e2d7c6ea87d780f23782395c8070eda01ec15ac00d16ce0e9c2a18f0a81eb02e45bc8a8901a202fc0f6870719463bec5b785430aba2dec20d87c916da016440540b9951203445b5819d017e02e405980f516f615941218b6303da1c1c7828c1d05c60b3c2a1856316de176c1e382b516ee06fc5af8dd51b9a3c243228d7f16da1ab430e83eb00de117c003870f07462dcc2098ed08acb2da41228a8881eb2a2406880f516be06fc2cc85fa856b03440ce83c70922106407d8711050209cc5b98b7b03c316ec5b440f583c22a2407a8b6f08360ad45e240f5951203d415ac1ed0e5503d607a81e115122f14208841716e62dc43958371033a030405f80b9003e2a2438382cf1e122db402c8d650ef20ad42b287d707552f1607a8079033a02fc31541e1951209ec140827516ce2dac5b481e10e57090c5b146a5859e08a20f0cdbf067e3b9a095c1f516ce01ec0f68b6316ba1cac148849116ee07140f085430d4a2f145b8812b19432dcc0768be5847e2da25e2c0b103ee2f145f246a596c62d742488b7703c200a4011801b018a108c2148b7316e204ac303cd6b151104ae1b180630076387c30886a50256181a395c1f516ce07b45b18485006200a4011827b16f61cac6b98b7709222dbc2b38c8d885e0eca395c27b16f609bc5b48c450e5532060e0814298ff09cc1408b6916f603b42128e2498fb122c6ee8b75034205645b04c7b81ca0a1417e82a286cb0a44073815716c206841098dbd1ad618845b6801b16ee0d7c11584910a860d9409b4c739cd60eb2636c295026210bc01580c498d3150c1458b67050a2da41498b7b00be09b477e86e70b453196186816898c306b402f82d50016379c6fa865d001e088a005c0090016391a62ec26d050a0a1c5b28b6b03ce0b54624c2230cbe312262dcb7b0836107420b8b6f16ee2dc42838d8898af0d3c37586550c5e1a7416782eb065e38fc5ae830b16be37840e680f1169d31560d081a316ba0bcc5b54c458aba2de405880ad015e02a46228a8917021a82622c55d04862de260dc5f316ed305e0768b7308161034207841116e22dbc5bb8b7b06e212b460b472b81ca2a240768b73015e08d45b2872b0fca08aa395c0e5151208d45b280af0e562dbc60d822a8e5703a45b080e51512068403d805d01da2dcc06383c10e2212445688b770c2e186c3758b3b04f61cac5b54c1b806202c41d647e5881610342078b7116de2ddc41089bc85db103c70d428d8632025403581c5085a3b4c1468b6901ca3b9c5448b6305da08d45b242ed939e3c2c17687538aca176a146c319085a0714769828d16e213b43f2428d863210b40e28ed3051a1d4c5ba84a1075600c412a475380be0c64302817f0ea530066ef8b62977f039c6ef8b63046608dc5b48bbb8b862de25d1c04b16c608cc5b4814b01ca055c5b0815b046e2de400e813116f609fc5d18ba58b862dca5d1cb5d01b22e8c2088b711aee109c242880316be31145d284b08ee31b143608dd70ee12e8e205807d01b239c46b58b6d1dc200740988b7b173e2d94030827f02b6052c5ba8b5d0a460f240d08d66973f157c76283ac9703019407280c48f772d84033805d018e2dd417582e916ca2dac13e81a30dd600043dd4b7d86162d3e0bf81769683068c13986ea967701ec13c8de69623106420d872b16ed019e588806716e52c460a0840d08162dbc6bb8b7080cf019c07680e716d22a244b5c2eb027b08e45b24067828204f4033814b15120bac1728b6512d62dbc7358d5e92d71024209841b16e22dec04280c505121ce611c8b688b3b08d421ec2eb16c90fae1b68eca81b7036c1da86c50879053659a80d900c6102c03e814d16d2296459d86c51bce06845ae87df0e71053606c8363081601940728e731dc22c445bb83eb034606840cf8b6b16ba2d7c0a6808116ea35cc4b58b7b0d8a379444a83a3090a153476182f316c90fae7398ee101b20d8c20583eb07463794362896b16510fae7398ee1165203641b18063081601f44b586c30d821ac437583eb0b3a16e45bd4b119ce63b8406c840b0a3a10ec3628de516212cf62a6872a9677379444a815b16ea122c0a58b5c94b309b4137827104ea2d9c5b28a5916f52cd61de8b2982b62dd2588c8950922121c5ae8739829a2dd2385cb630d4309045b444ff816203945b48031075a157c1208b7882270b3c09a404380862d940f680db0d421b043858de50dce106c03183c10882044c2a18f0b1df62d9c1488efd16d606b45ae82eb0459044e1e0841b0e1e387c1d2811316e213fc39c8b76961f2cec6b54b07847a090c5b2870716c52c061b08e7116d92bfe1678b671d7a2d7a56ec23304722d8c5448a5f808638f45b940438a9a106c06d82391512056c0ab8b7516c21f7c1de86c51bca0e8c1d283630226121c5b8804316ed071e11d8b788087071c0d0819f16ba2d7c0cd80428e73103452f870b1bca0e8c1ae835f0e722db252fc275081a168a39cca5f09da2d7c39c81a9034e)) (q (ReplayFast.packedGroup 6 0xf041ec83d716de2de45ba80770abe12741d74501835a017c06a8001000e000c01d8ddd16c619146eb8f050d5a150c3878b6f0ace2dec27cc4110502379a235cb6b035a2d740d18acc888310bc05182891702005c06f443b80fa103c06a842f02ae2d8403280a30912182c5b5829507f22da40728b8118da007c5bc43f98912018403e81a5081e148c06a80a304e2181431887d50c9205fc3748a5716bd0f5624284db0a010d9e1448dfe85db0bb45b2827d06cb2b745b442ed807a0d7c20d83b70a860e8c356861f0d5235fc1768c1916d10bb61db803d17f62d8414285c3028e2de45ae8e17160e122c04f8aae84fb0e642cc85c30ae1087e2c785a481af2ca406b821f16d22de407382a2843f108c07380a316f2007c099ce2502662d9206bc0e70846028c06b8b69042638940ddcbbf16c9035e6de8e3d01ce108c0ce8b6f00ca028c5b6835f076e06ec5b88085018a29640ab8b6101ae2d8c0a58b5d0342122c0e1841b16f60a4c57e41c3900e0e820ddc19d16de2db41db8a5902ae2d8406b807d0826052c5ae81a109161eaa0cec19d003a06ec5bc8d61031f007406f8b6914b2055c5b080d706e22dc403e836916da0dcc01780a316e60fe4205815b16ea148c1e4843b0f8e1b0c36086b10dd62d040c781a1033e2dac26d8b5d16be393c256814310761dfa0ddc19d06e20da45b681bb07f2056c5b983cb02ae2d845ba852313ed06ee549819d885a055c5b0875b0756121425084ad16ea2d740ce8b650ace157c5bd8b79003e06cc0dd81c316e506ee20881ba8367028c13682750365070e5bc801f0146039c6ef8e250e1506ee0d0805f01aa148c1ea87710881067621683ab095a2d7425384850eb6150c0518bbf16e6067406a813316f2156c6bd8b7b04fe200c6308b5f1d9e2daa0d9cb8116d106765df8b7308222dec098813316f104fe2f98b6a826708dc11d8b631ada2da205cc60d0869028e05c8a8901461fdc5b980ad02b62dd473883c916d902e605187f716e603541b28b6f01722d9406083d7079a0f645ba8b6d16f2358c7438e4d0a86156c24284a516ee2dec5ae8ca504fe31844018b6b037a2d7a06cc13116f1028e3fb8b7301460d945b7840b10722dc2051c7f716e6067406c8b6101462dac0e081bd038a2d746ea8b77027e2dd424481330c8a1b1c2b6413f8366056c54440a38fee2dcc06a813f014603645b080b916ca01840ce827d03762d740e182ed16ed06ee05c8b6500c21fdc5b980d50146067413e8de70cba0b54111800f1bc1028e3fb8b7301aa0d945b780b916ca030403e807901462dc45af8371037606f45ae8b6b18c212141d541b38fee2dcc06a80b916ca06cc03c800100122d7c0dd81bd16ba2dac2358e6e836702e45b281b3036b08f45bc41b381722d940d98b7b036a09c45d241b581820d945b781b316f6156c6b18b6d0fee2dcc06a80b916ca01840ce8de70c361cba0d9c7f716e603541b28b6f01722d94030819d018209fc6f3861b0e5e01bc5b6803500060da41d5836f090a3a6c32484a516b903663fb8b7301aa02e45b2819d036a06cc0db87d716b9035606a80d906cd04fe2a1821f1512055c5b0836516de1fdc5b980b916ca03041d683b11d560da41b9848516e201f4770813f16ba182c5b581bd038a2d7c27c8b7709ba27d210fc54306ca2dbc060821f075a0da44058b6c843f02e410f8b6490171fdc5b980b916ca01840ce872f0c2e088431d86eb00f200245af8ddd03762d721b2c36516ba1c960e081c30bf10d963fb8b73081a02e45b2819d0e4a2d8406c836509222ddc0e281bf0faf2dac5af8dd504fa0b543eb43658fee2dcc3928b61081a03643888a8906ca2ca2392c7f716e6103405c8b6502ae06cc0dc81b715122d7c5bb8b6b01aa124439243658fee2dcc20680b916ca122c1b28b6102ae06cc0db8a8916be2dac06a872486cb1fdc5b980d906ca191436387de8fef02e45b280ad183a2a246558b79046e30021b2c0b916ca1fdc1b2880a994b10646528b6e995702e45b28c1d151238f45b182330fc9329620e841516f62dc41b88130983b02e45b28c1d16f208e43f24c1d81722f1611e8b6483f707ec12a480b85aa2daa2cec0d701a60d9e5b0815715110d960ce81c1037a07145ae8dd506ce2dda12dc55f045502e612d8b5d029602e212dc36504b602e21b2c0bf0452006c0568d6b01710d660df85f884b7096c2a180ad06b215742af8b7b16de106c0568e7116da0b3c0ab8b610b3a2dcc1b28b6b1016035c3f2c5c316d1167620d835f01b20ed440583a316d61aa40de81c51afe375441a8b7686b32de463d8b6905470904600425b815a02fc71b40f588362dea05cc19d017e2a2405c8b7904b63bec1158f0b045e2d8c5e28b67059e08fc2ce8b7b00f609ec5b48b5d05ce170c07a8b7316c21f9406a81b31baa378212dc0b916f22a2402e819d0a8615742af8b7b16de106c12d8b5d038206ec0da8b6b16be2d84140807901a2022212dc0b916f215745bd855f16de106c151825b16ee07140dc8c1c85472a2405680bf045207b45b1823f16d20a8c544823f16d20d641a98c1d81ea2d8212dcb6f0922150c0ce80c1059e04dc32286ad04b60e9c5b8835d07e102e654480bf048609145b18b690e0e0bac1738b5d0172396c5b04bc596c6090c11f8b79174b16e45b44ad18dca) (ReplayFast.packedGroup 6 0x3c4017818d050a0a1c1418b6516d62d9c1d583ad090a150c5f882518cbe10d20c6c07316ba09bc078802f0042009c05180c50e262e0406380e916e62a245b081a11bba37846bf8079000218745af806f020604141ec8d7b16f104ee3028b7b0ace08aa080c28501ff00b435240fd859e08b2053c64d0d3a19b40f382d504a20a6c71f4073814e01cc5bd828916d20a4c5b28239031901ce09d80a701fa2d7c03c810101fe09bc0398b69050a2d9412982d102962a2411e8b7904fa35e45b7427d96ca018420d862901aa09f45b942d184a6029c0398b69050a2d9403080fd16be04ec03c826f0aca18a40a58ad31511094e07e8b5f014e01cc5b4828716d60a0c5b3830d050a2d940f3813b018609bc078802f0cd2191c12981690b1e072626d81ab87ee2dc2039c07316ca06ac544802d01fe04041228b7905d6290c11641ab814e02bc4714073814e02bc00c823915ba2a240398b6e829308cc52f8b628277029c06180fd16be0084013819f03522d845b581570c7a0a44544813d16d1029e01381c902762d9408080ff005e09ec5bc80a71af62dba053c0270042028c0e480c5018e05245b5813b16ca018407e8b5f00f209bc078802f03562dec2a68add08362da45c0863d01da2a245b08b73033e029c3088e5d0c822dc4185816909b60fda0d5c02f01fa03fc08081c9004e008405180c502762d9413d8b790aaa1054063814916d601845af807904de17cc5bb81ab014e1b94168849d16e10b460d584dd0b6e140c28d8b72839305245b5813b16ca018407e8b5f00f203fc1378027016210240e48b9b05ae2dbc1988b7b1c7610c421582d116e50cc656e8b690646397216bc13b16ca07245cd8b6703ce1024058814916d6018407e8b5f00f209bc078842d084e10bc5bb8b7116f606ac26e858f0c62192c35a830b07da2c0454482391cba2da2168cb7716e206ac26e80a70dca38a20e4c13b16ca03540d88b7316f610845b78add16d2059c0c6c14b1511059e11e8bba81970ba4065414981fa2d7c07f80f1005a0c9c0a481c90c820634218842b02ce2dda0c6c14902762d9408080ff004e06342aa8b7904f7028c11d823d16d22e04544418d8392190407e8b5f03520c9c07f80f1005e00b4279818d16e209ec3308b6709b631920c6c02f029206c407e8b5f04de06a409d8b6500c203fc080841503921a6c320832701e200b413d8b67061a1cdc38e85db02d20cc416b82d10a4e137c36d865106a20632279c0fd16be00bc07f81010392190419380f1005a2ddc24e816796e21a9c1868166893b13cc1fb44158ac22ddc20c841516de2dc424e8c8c8ac315845b782ad08262dc22b0c4ad191907260a481b101fa2d7c0d4813b16ca018403c810101fe09bc01780a703922ddc335840d08162dbc5b884ad0ac226f2335c02f01fe04040a480fd16be06a403c826f02762d9403081b1014e009c01080a3081203140e48b7716e618fc073859f96d2145611c8a88839310645b785611be106c601080270146031c06a80c5084a2dca0a4c0fd16be06a4193813b16ca03fc0788021004e00b40518b7b0a2a031c06a80c516e61084211841f16de2ddc5b884dd0362121c5ba81490d6612bc0b3c27b16cd052606a8b7308462ddc20f8b7109ba028432086e502ce140c0e4814916c106c677c8ad10361159607f80fd083a106c20b8b7716de2dc46c589bc8a2b2dec07e8b5f03520c9c09d8b6500c201e407f826f01e200bc016827b16ce079c186851504a6163c5b88565014e19040b484db0cc217f22b2c0ff01fa00bc20e841108362ddc5b98b6f1b16357a28ac07904de03c433586690c8218a40b4841b082e136c5b78d8916e109ee18f8254827704ec13d44f996e603b4073856485e700b4115427b805a08a2137c51504da00b4114851504de2dec13d8b670eae0a041a08b6a84df145413680f1005a09bc212842f086210ac5b98b6f16ee2dc42cf8231059e16bc1798b5d092220d46c0889485e700b428a826d0b3e08c407e810105e62dac40884f88b5f0f0459a8a888b3f16bc13743258e3e2d72137c51504da0084013802d01460314192825516ce09bc13c8b6916d608ac6228b6305ce36fa192c02704da008428a802f003200b415c83250456158e2b185da864b00bc013802100320ae4185851504da03c4016810108be04145ae83f716be2dc419285430ace2dbc18f8b1318350c961188341170e0c9228acb6504ee2d9c1368b9a893b10ac77941f985d22daa044c08910422ddc0fb81f9093a2dd40fa803100360eb45bd8b670162109c5b8858f0c0e14541eb8a14811300c41d740238b3214c401182270b7e15aa011c5310b32028c0118bf316e636ec2e1856a8047006c051802316ba2fcc0f88dbb16c62d9406f86aa8047104406a85430062017c011808916ca07d45b3807b04f618bc373859f0b1e20c45b84089804600a4051808900f601f45b38b71050607bc2138b6317021aae11a8a88811309fc02f841101aa0222011c029004606bc0d081ad16ee2d845b5842d0c79182e13f84910a9a3122302c4110836105c5b98b6f16e2021438945a596d20a4c1228b790aba140677d84a889f309e45b34011835a017c06a850100ee185c30d86a30c7604dc6ee84850012004427c8b7b10022dbc206870f1676150c355407781aa1cbc5b6836d00de))))) (q (q (q (ReplayFast.packedGroup 6 0x10a460a40ff80162ddc0128b5f014601f45b8809d885213b4289409180162ddc03f802516be01cc5ae826f01e20084013802d01462dcc741842316c203140d080e715120244242851309da2dc403e862a8123002c5bb802516be00145b7807316ba09bc078864901f601f41dd8b7116da13b41f7407f8042009c05180c701aa03142118b72801700b40058b6500fe0a44352800b16ca01fc148807316ba06bc0028b6f092200945af826f01e202446fa807b16ce0c643ab4091805a02442a1822a80ff2dac0028b6f01e201cc5ae807f106a19143568dd700162d940d7849100be09bc04e8df516760ad204ec02516be04142ce8b69050a2a9c2a1809080ff002c5b2810116d21674167807316ba06bc016822d18d208a2005c07316ba002c16a807f16d5002e07f8b69000a2dbc0838b7b0a9a04d40398b5d035e124413780f10122002c6fa407f80fe2d8407f8b69000a2dbc0128b5f00e62d7413780f100320b3c1a98ebd16ce01ec04e80c701a2181a04ec1af0922192203fc0ff16d200145b7810716f6153409a807316ba06bc248802516be09bc051807f00f602740058b6718c20b3c5b5835306320d2a09ac00516de01cc5ae80f105060a1c5b38b6b05aa094441a407f82ae2a2407f8b6900fe03540b3410781fe2da40398b5d035e00145b7849104de03c414481b10c92029e0128b5f005e00b403d807d16ce029c5b840ff80e62d740d7800516de124413780f10b3a08e4544815716c2041c5bd8649005a01ec5b380ff1699041e0028add16dd03fe0128b5f000a2dbc0398b5d01e20c2c18c8b6b05aa20d434c832e814f10ac12a817507ed01fe0398b5d04de06bc0028b6f092203c43244025814e00945bd807f16ca01cc5ae81a700f200145b7826f01e2008401380a3051206c407f80c501da2dcc20687591bc209f45bb40ff804a2dec0398b5d034e01e40028b6f00be09bc204842b086210943188b7116ee2dcc3568106814f00945bd807316ba069c03c800516de017c1378b690b3a03fc31886ad014e10ac218842516e22ddc5b9810786c612442d783a0814f2da42ce807316ba069c137807900be03fc31886e900fe2d9405382d516d600945bd85f316ee00145b7807316ba12440d3802f0a0a136c26e81aa81ff01cc5ae807f16ca029c16a8b6b004a2dec0028b6f0832306a053cb69014e167403f8b65020e00145b78021004e028c204840d018a2dcc0738514814f16740128b7b00fe2d940398b5d034e00145b780f1005e030c14a828f16d62d9c16a830d014e041c0b484130391009603f8b6500e62d740028b6f01fe00945b4859d029204d454482d506622daa012c0ff018600145b7807f16ca15340398b5d034e03c40518283050e2d9c5b581e718ba0c3416a860b090a0b645bb865b0c8e00940b440ff800a2dbc03f8b650a9a01cc5ae80f10042009c05180ff0572031c06a859d012203145b98b6905aa108c20f8b6b16ee2dc41a98e1516250ae60398b5d00fe2d940028b6f0836069c137807900be18bc37387fc826b001409a8b6e81ff00145b7841b00fe2d942a6807316ba069c03c826f01e20b3c6f08091800a2dbc0398b5d01e2008401380a3018e03540628b730846107c5bb871f16e101fe016807f01fe16740488b6881ff01fc07f802d01fa041a07fc00516de008401380a30812106c20c840d16f62ddc5b982930c7e031407385a5151101fe0028b6f005a01fc14880ff04520b3c5888106843f0b3c6f040ff8a8600145b7807316ba03c40108027005a028c06380d50b3a03145b98b690846107c7028b7716e20b3c38f407f80fe2de407f80d50b3a1f945b940ff8a862dac03f8b790aba03fc0028b6f16f604d620d810780e62d7403c81a701e209bc6f040ff800a2dbc5bd841b00e62d740d3807900be09bc078802f005a0b3c0808b690b3a08a44e786290c5e030c5b386470dce0c340b484db07ee087c5b8407f96d6057c0028b6f00e6008401380a30aea01fc14980ff0812103427c80c481ff01cc002815f0aea01fc14981b116ba069c03c805f04de18bc34e80ff0e3a0ccc5b3830b0ead01fe03f85690baa041a002c07316ba001416b8b6505aa2dac1688a89026a0b3c01780190042009c051833106a22da41a9834b057208f411a8b7916c6155c2ed81051b210d46168851486630a1c39c42d785a22a2409a8005059e00b42af8e0516f209145b442d180e600bc00c819d1ad602c41d5845b02b612c20b3c16716e509f616a813e831b01cc5ae8021004e028c0c64135805e04d41d6418d9cae03b45b58e2505aa2d9209ac07316ba09bc0788409085a109c2108b7716e22dcc0d7807d01aa19240178485075d0016002842d16ee01cc5ae8409035e10845b980d501e209bc2138b7100fa3782002c019000a2dcc09a8d61151104d609a8b69005e0eb411c8b650abe04ee1228b78826b00145b9802f0756008401380a3031a03b41b38c5a800b00bc1d68543075609bc06a827d16ee12845ba819d15120b4409a83d716d2190c6bf813b0c1a18745b2806f000a088a168c02f075604d46bf861d04a604f213ec0d5005e0eb42a183ab08b612140398b5d04de03c40d7840f1bea01e40058b5f16ca040c3a942538b3a1cbc1228b6d11822de209dc02d01460634142813a826b01cc5ae80f1090a04d20c6c07316ba) (q (ReplayFast.packedGroup 6 0x3c60068b79003e019400280f116d208ec1208b6516c6012c0f6803306e60dd44e982c90bb503c60068b79003e028c0728132801b03f45b9814b16ba04145bd800d16de156c0988eab0062063c5b8880f16ee2d9421d8b28801b04045b48a5902962d7407e8b7302ae2d8406a8b29081a06841de848b01e200343d5410582022da452c80fd16e603540ab8b6102962d740d0805f082204145b7815b16ea1f7c245877081e30ef4078410581fa2dcc208859902022da452c80d502ae2d840a58b5d034204145b2810700f601f403c8b6716e22d7c6bb8eab090a150c6308b6b051a17d2083c11301fa2dcc06a841102962d7402f810116d229640ab8b61034218c4374810516ca14740838b711aee0f546c4410782022da407e8b7302962d740ab8b6107f22ca2082c55f173e3b140e7837519c20ec2080c213020a04045bd410581fa2dcc0ab8b610146110407f8b6f029a2dc2080ce7316da03941098d6b02b6041c00e810502022dba082c0fd16e62dd41e48485082203540ab8b6102962d740d08399029a0d7c0e181050969041e7398b6d02962d740ad8b75020e122c2448b6f022706745bb410781fa2dcc5ba83c902ae2d842918a06820b2dc421481b281fb1f9407e80e71ad600745cf81ba81fb29642ce8575010a2dec0a58b5d02ae2d8406b8b77083a06845b78d610922006c026880716da2a441af8b65074e150c07e872a82032e7c5d18b6481ff10ac1448b80813b2d8405181a5033e2ddc04e8b5e81e3068424581c281a310341da8de28113022412d40b9814610b405c8285014e2e0a05cc42d16d202e41d98485095a20845ae82530c2e18ec116822b059e0a4409b81ad16d502e67608b7507ae0354018835d06d20dc45b68b7108163c2c2668b670f8a2dea039c0b916d20a1413c807b18aa0344167806901460bac0088b5d16e601cc3b684791baa02046ae8713172901ce0768285014610243028e2500e62dea05cc27900f6315406882cf00d2017400280a3048a08fc5bc8b6318ae07b420480b9020201bc0788b6d00b203fa080c40900d2001401a803d16da03fe3bc88c116e2104c5b740b9869e185c05c869506160cba078c3bb07a232945b78b7516ee157c76040b9800a028c30b861d0d2a196471f81cd169e2d7a053c63301da2dcc008c2cf05d60b9c1718b5d00222daa050c03b17f62d8411f80e916d1024620d82750b3a02445b3807b0202027e5ba83c51c1e12345b582eb16ba122c0d687aa81233c2c08040858b6e2de203fc01f0b3a2da406a8b73014601b4042871316de03445b08b5d00fe122c0ac8b7480ff007c2ce8b6901aa2dcc051806d010a01fc5bb863f084601a413d8b6480ff2d7400f859d16d203545b980a300da02143898b6f078e028404f809100fe22b4034854b16c902463548d7f026e0b3c5834085951216745b48285178901fe05180c701aa2dcc00f859d16d20d9c5bd8713018a2dbc20f807f06c62dc203fc3c71d8d0096076836680432a24010802503c1008603980a300420a2431f4073800a00a400b802b010a007c5b88b7908262dbc2ad8df6804b01a409e402195122da411c85a516c9002e38384a8800b00bc0028b6f004a2d7c00584090832104c0838b76801704145bd809116ca002c5bb8021004e01cc5b081570fb6167a039c0b9020a2dec053800b16ee01fc07f807316ba09bc0788ac4820b002c5bb80b900fe03fc0128b5f000a2dbc0398b5d04de03c40108027014604145b48d5d16e6044c5b081a10e222a245c0842916e201f432441138172002c5bb8021020a2da407f807316ba02445b2807f04de00145b7854d18c22dac0138eeb06ae2e72082c00516de0244080cadd16c902e607f809116ca00145b7807316ba09bc05c810116f615346308b6b050e0d9205cc0c301fe02445b2800b16ee00145b7807316ba03c404f80d50b3a2dcc5b4818d05120a0c09c8b7b16ce190c2a680b8820303fc0488b6500e62d7413780f1052a0a3c5b58b67035a0b5471a40ff81222d940058b77000a2dbc0518485020203542ce807f16e62da4061818d05120a0c2898b7b16ce153421a8b5101fd04060028b6f00e62d74242809116ca002c5bb802516be03c40108027020a06840d6812f16c22dac0ab85f3151204045bd8b710a9a0d8c0898e8316e61c3c3548d7f18f9044e05780c31ade0cec0b781de820b04140398b5d01222d940898b6b000a2dbc0058b7700be09bc318869f167a17cc2d18b7a822701cc5ae809116ca0b540398b5d04de03c46f0810580162ddc0128b5f005e01f45b884290209041e5b8810589da0fda048c09100162ddc1458b6705262dec03d826f050a2da42ce807316ba017c1488b6b035a18c435a80ff018603c405186390c9103fe0128b5f000a2dbc26d84ed095e2dc2048c00b16ee00945af8105020601cc5ae826f01e200b403f80ff01222dec2b180a704620b3c6fa81ad027d024607f8091000a2dbc0398b5d01e200b40838a8907820bcc2a183a50d5235fc089822881ff02440058b7700fe00945af8105020601cc5ae826f01e200b407f8a8902ae2d840d0810716f6158c053821f0461041e0128b5f020a00145b7802f00320084013802d045208ac393855916f231ec02d8b6881ff01cc5ae848500162ddc03f826f01e200b407f862b035a2dac0168dd08203) (ReplayFast.packedGroup 6 0x1ba02dc04b00f22d7c03e8b7100f62d9c0068a89004a02c41228b791e16156417185db09de1d82025c2cf00162d740d68025018e02bc0068a8900ba1bac6f386551bca375c02d804300962da45b68245047e2de45b18ca31df62dbc2a180d080b7002c5ae81ad004a031c0068a8900ba00140518b731db203b45b08b691b9a0d3c0498b5f16fa0732025c00d1512009405580a9000a010c5b482e3095207b41f54043801a00445444035859e002c5ae8b6b035a009406380b1001a2a2402e823504722d8c5b480ed16e6003e01186eb1bce378430b865d0006003c397806f04462db41e085431ac62dba011c02501da2dcc0058b5d018e0034544807b00122d9c6ee81911afe2db430e872e8017008c0a0800b00862d92005c025001603a45b0802300962dbc2568b77034a03b45b9840f094a2dd4291800d15120f5c01a80c700ba251c3e886d6809700d43518025001603b45b98023090a003454483c1081a19cc03483a4808700d43518025001603b45b98023090a02bc0068a89014e150c62f84ab16de305c76b40358016008c01a8b6500862dd424f8dbb1c0a00d421e4043804a0034544800b006a2d9430b80ed16e6031c05580a9000a0f5c050872f16c62db46df81ed05e20faa01ac6d90c2e009400580e916c203b45b98023090a031c0068a89046a2d8c0a78b7507ae148c5fd872f099e00d45b6846303222d9c1b7827716de103407d80cb08d5002e0068a8916d204f4011814116d20094057800d00162a22011c0050146050c21e802300962da2011c0050146050c0fc802316de0014051814300ce0b3c0218b6500b61534034c54b00c72dec2dc8b7880b70094063800d151208d45b180e916c2068c02e87c916da06440318b668087001405182eb0285008e0a780050146050c012800d1512008c5b980ed12d62da2011c0050146050c01280b1001a2a240118b7b00862da400882e516ca354c2ad81b48047008c0218b68804700345448b7507ae00140518143004a031c05880ab015203a45b0852305ca1eec6a98e6b0c2e008c019803500dd010e0068433004a0a5c0a380ee804b00940218b650097003428a4043804a0034544806b04da0a4c5bd806916e610440258b6f047e2d8c021805b0a86168a02dc00d151200942ce806b04da0a4c5bd828b16ce01a45b9804b16de08fc5b1805b16f2104403d809f0bde1632025c06916e601ac1458b6705262dec06180250b3a003454480731182157c5b68eab00962dc2039c025001a04ec5444069804a0034544813b00d22dbc2af8e2f1cd20dd40e78ce080d300345448069004a01cc24684a880e70034544806900d60a4c5bd828b16ce0a445b5802500e62d8411f8b6302b20242034c06b05262dec1458b6700f60a445b5826d016a01a40128225010a2dc451f8b6d06be01fa042cb7b16ce01ec1b1807f8a86106c2ce800d15120174002823f16c601fc5b683bb05da0e8c5ba8de5029e379c0d68b5c80ff016472483ea80d701a4012859d001a2a2402e80a300d62dcc6ed8b7100fa01fc5b7841306c6091411f8b79010a2d8c5bd8efb1c1e1c1c17582e304ea150c2ac8b6b16ba176c0d68de71bca0e8c1d383c5077612145ba8b6d0bde207203fc06b16e601a40518421018a00ac00f8b790abe39a2035c025001a2a2409d8025001a2a240358b6f081a01fc2a1855d16f609d411f8b630086168a03fc025001a1404544406b8abe02242af80a3085e2e0a012c02516d1018e59d865d0869012e20b83cd06c21f1201ec06b018a00ac1d64025804a16fc5bc4025804a150c01e4025801a2a2401280691789009600f800d151200140518025047a090c5b28b631c4a36fc0f682eb1c1e1024171807f07d62db402587c916dd012e21685fc804b007c0518289004a031201ec00d151208f41218b651e0a2d8a012c0a3003e00945b9800d151210ac5b8842f16de387c356861f08622ddc1ec80d500962d94037800d15120014001803d00762db45b18dbf03da0fac16782f10649012e006823d151100360518065001a2de400f806316f6027402580d716d20a242d480c481af03f4025c09d0a8603c45b7806316f600345bc801f00ca001405780e501ce2da45b9840d077e035c5b2824116c6012c38381ed05c600cc2b183eb06ba0ddc5b683a316e2379406d40d7801a2de405880af003e09ea04ec00d16f2007c04e8b6501ae02bc058827a81af03c45b7800d16f202745b2854b00c62dec00f815716c2019405180d716d2009414480ff16e603145b8840d077e10c41b18b77074635a42b640d796ca00340e3409d80c62dec14984cd1df6006c5b18d6b001a2de407286a080c700345bc80630a8615242a38b6516de035c5b18efb015e027206bc00d16f2018c2a38b6f0a922d942a180d7015e13fc11540d7801a2de403185430a8e2dbc2a48b65013b35ac76287d880c7018c5b9800d16f203c45b78dbd16da0ee40ad8b7501ce377c17d80d716ee121c0a584b51411018e5948101080603c45b7800d16f20efc06a841b00c6007c0ab8b610fbe1b143638de507460e941b18485090e2dc45bb809d085206cc318410181e22dbc00685990ae200345bc805b16d2039463d8b0e81e300345bc80f1016210842138b7316e204045b48d6d1ce22db477082fb079627e2080c0f1016203f600682a316f1))) (q (ReplayFast.packedGroup 6 0xe436786c90e0636b42c88c9309c1096e1f383870a72324c1cb402d805a1182129ca0d0bfe283a128ca1b048b17fc5084243930609062ff8980847b28142728a1a84770e1c4d042378e7601a2118c507096108b60af881e844f176425941f9824a07e44094225824a204c2ec847c843b0aac10e832b05b5088e6018aa5046a2ffa10fc08d04d5004e00988170fb9004e1838012842715ec794420d8af61dba0ffc235185d07e62ec848081770dec7564013802602ea0fbc23f1615003637686f70d1219d4340800c83eb142c0f541ed83da2a0c2c38a1c83db16042bd8a1a820b04145a988291a81079e2b785f4820b0e6c0828b4883c30aac15488e083bf17bc65b41cd8af635320e4cd7d05bd021604287d30bed071e53c824f1325070e6068c0e830306040c2818317f106060008181175106ee33a8264836b21dc43984c710f503261dc80c8836734ec6a283b51a9504ae065810f025506c627484290ec106be3ae84cd0bed06b622f845d006501ee1fd807b170a0ffc62141ab95722b240d08ab6834f27ec5118385146906966538bb504be32d209bc529041204da0d1c3370639067e2fb87db0bf10676105807c80870a6c10380428323175c2b5418f8af214a458a418d80ee15ca09bc57b0a79043609b810d0f9d028626880a082ef180c4cb41758c0623b20b7c603141905a63018a6882cf1e74701414d86d2045c1d641498c0225f20a3c01714e505060db8068827f0c042c64127805e0074093413d8b0a16244d4413b82c6112409cc4e3062104de1948310826b1d1c6d081768267115c28383db1cee12c2098c60313d104be4f584f082571e241624121896e128c73b8eb0822f143c76d400f89fa10dc0074113822e0484019410798a6368a082c3bf0e8104064048b8a80cb01943fa405f83ea0ada00ac05f002903fe08e870481fb0cec61e40fb80aa36da008c01101eb24ac1e283bd076e2cda008c01101ea0f441e48b4281eb34b41eb8b328023004469740f1852208ba068c5290aee12fc06840ef8d1601cc343400b8246002a06dc92301b62f22074c5e5172503962d3863681b70c1c236892281b3142c73240d181a2364a06bc22703fd0356294854e81a320143674011802234fa065c10f08e50316284873a80f301e440d8b7e8163289c73540ab860a21cc1808881054e02ac33e86770dfa1a0c05885750b16229c4548529044217942a780b999ca0b6a058c0ab0cfe1b4405840b5845e0a4418e40b1821217c458c88a309ae229475a88a081570c144398301041a2202053c2a9058902962c586870b4e0b9c2b540a39122180c45240a1889e3a6c23d805707220da40a284b2813f198c124409d85561c5a049c20b0dde19e4605853a812312ec422408996320c22043c2a90da902163e985110fd501fe2ae895080fb15dc3a4407b87f630e203cc087103630a41318c3480ef39ac1d5407385223962037c0571ca501ae087851880d337e42fc4067870e11c2031c0f702f1016e02d806315b608d463a4063847e08cc56c405b98d62b5c11c8c66809700b400c82108087145c29d403b838a1a1a01ac03500761da4021851d1e3d010e64d823d15ed00ee3a58243046e2c3428e8b08806b00d46388cdf0a3a335a01ac035007608d463c851d1a0100ee572851d16b500d67668cfc804b246443c86351235008e2278e9b171211ec090811707522ec2010c62317bd001e0038bd1177209745e3401192560f345a2400f87ce1f8c3a7400d8552082c5f3824f0e6a0614162400b89a63a6a004c4bf1089001e0038d0704c232e2003c26304be32b2001c3090bde0572000c001004a02c405780a900062d94138827f04f6018c5b440038002029401280a9001a2a24051800316d609cc63f8b6916e60044004400380020294003400180162da40068a8904722d940058b690002003454480030951002e000800b16de009405880af0152028c076860516e62dec205800f16e22d941b8827b01b1003e0058b6f001a2a24207841116ee2dec2b380b880170034206841b08322dcc5bd802116ed000e0f68025015e0034544822b00062da41228b791946157407a8b6e8007009405780a301da18145b98b7b081a159c5b740018002000c5b2800785ce002c5ae8025018e02bc0068a89045208bc6e08b63047e090c5b48b7901da03a42af8b7316c22dbc0958710800b0abc16640038002002c5ae8025018e02c40068a8900ba08e411a8b6916c603b4074835316e62d840d0800f0dd6379c30b8de50e5e00145b68007000637843248221090a1c3c7438b6e801f002c5ae802501d22d840d0807b00f22bfc0114005804a031c058800d15121cbc0378b6d07ae0f0402c8b7516de0dbc2698e868003002c5ae8025018e02c40068a8900ba2dac0d6800516d203b45b9800116ca0b5411a800f16c500060028b6900022dac004c00d151236fc5b1803b004a002c5ae80ed16e606b4063805d1c0a273c0fb8b671676186c03b400580020034544823f047200145b181ed16c9001601280af001a2a2411c822916c900065b58025015600345448005006a2d94025807b00fa2d9c5b881f500022db447f8b631942001403d8b6703ea01f45b88025015623fc5b1800d1512010c5f240018096002400082cf00162d740d68025018e0034544805b16d203b45b983cd1e0e) (q (ReplayFast.packedGroup 6 0x70425a427d8c02311a13dc2ab056d09ce2ef85e112c1097e087879484b7048c00240f781ee3a9203ac0750d7e2ccc1e58b42849b180c4b442458bfe2782120c589000d084e2ef85dd0c022742108c34706fd03e66ce80f883eb00c400e8210827b04f40ed416d83aa05b43cc40c588ae03120edc5850b120ad209ec0e5027906ee74f8a2903d503de22884f101ee13da0d1c5ff038506760ed819482eb11442ed415d85d205720b8c171149104f6300813c81df15c42b5842d0fdd00362ea84a70ad1001e0038307001902ae155824f01dd00360038301001900e615881bf063d00360038039001a067422884d70be215d412d80ab02ea068a006c00d00720284003400d800e00e426b85f10aea36ac182825b0346180c4d189a511da003449a41a3928e28545ee8900801b00344d5419d860a001a048c68b05261a1a006c44b0425001e12f800d1436001c19b8687011e182450f82b91206007c4a481ed17b9007e19b87e7003e18da003c00d000e21644558983143600e44fe82b91206024450f82a9011a14ac1278269025619bc18986ff02be058c2cb8a0f07c21d9a003c00d1156260c50d825f007227f450f8303120602440ce89490c6e18b4003419d849e04ac72583270d0e2874155831302be17940ce8a0f08a207d427b8c2517b10676127852b0f6a0f9c3808bd30f6104ae295868d0d1e1bc433887030a7e1cd41fe859680fb0aac47e401f86363ae2006c25f001a0cdc34382450572023c13985ff114a27dc5098901011a14a42bb820b0a761bdc33a826900fa093415281a2801b091412f801f059e18dc17b862d000e09cc2ff8981114a09ec4808a150a5215dc105800d0a75007e00f824500720ae412085ff114a28344a38901033a082c228815f058e13dc38083e1052a285200fc24504be090409582cf0c6e1664316801f05ee058c2ff88a504f6240450a852905522a7200fc25f057209cc003c6370b5a16ac19c85b50b660d6c0ea81bb04a2083c00f80070ea904ae1208245057204ac0b1827d0bfe067615588a51202082c0ce87451bf504ae139803904be090415c811d03b206540af812b0bfe229450a81c30ef906764528a13033a240215cc30304bd0ade12787b0832f058c2258196856b15fc50c40ef87ce112c0b1880d09cd01de216807680b301640774197832e1ed2151c5070bf10a8637686ff1b890a7e077847c852b093c7464293838a0a3e619834a833f0d5c0cf428d86720f0c131428b8bf2313c2fb40ab88fa11ec08480ab06f6189a144c9dd07210246048890284d7289c03b418d8baa17640c64091841622aa01cc039060e024401c83370d0e163413587e1037e1822135c33718a609ac150813684d70d6c0ee82530bf615bc2e2420d8a1617ea0e6c17900c6012c002408597de021209bc2530bed04ae2ff8900807300e413540cb81c20262021c08d008500e604880391352097c09b828911da267c1c3808f1096032c36786f3041214fc2e7812a826f12e46d5830113560c1449a88ed04260824232846715620d5409b41ad840e18d414d80a38dee199c0e6403984be00e425c8dab0c0628440d686f70d020c144808209159e0c044a340398512097c0488603142224044fb89b5014600e463b850710ae2fd454a80cb128e1e3c369403980722842051ca07108a082436786d30de61a041068acf01450a26182825e835b26d41068a12807300e44fb4013802606b207dc01301f5067e009819e8227004c08940238026008a0e8c01303a10216009808484c7004c3e9425380261faa128c0130585078e00981e28487004c77541bb80263a22099c0131cad0486009829e8067004c01940ef80263552051c9470bd6284a01cca1500722832048c091060e04ca048c26b0122094c0908253048604cc12d81bb01de094405140ef8b4e1a2c2c586870a1a0c041a580ef015e0a1c2b88e450b89094625d84470c06267c4d689ab046f15ec69540a38c06268a048c13301220c1c135409182660c1c09982530486096c0dd809108ae141c62586910bf21a2c11b8bab05de12da048c0a30c06267c4d189ad01221b3c379839d04160c1447641bb934e229450a89f7040e0a6c0dd839c826704cc13141218a0e1a2c090413384a604cc283814f8d221a2c41c84b7029e0f72099c25f0486131412882fd0512282c50f81331292111c29586d10556179c38a42898bfe26d45038a15128e30ec223852b05560cb2099c9fd1416024450b4121824204ca141cbaf0cad090e121830705050a160b1810c850725e4301898084fb17fc4a3427b942603944a342738bfe215a130c4a10ae1094e129830704c209ca13cc635040e0a6c0ddc1bb0ded09ce4cf860313ed0986130826a84e32ecc2b8426f89c22e443da426b9342180c500426184a6096c130816f82de2692130c039135a180c50a425b9352180c508425384a627f42ff89f684a7090c12f825104b6094c131868b09f611241358a1f07ce138436f870304c1096e12d825284db17fc506425b84a2098c224826b143e2874295825b04da16642a28637129222ac155877b0f6909b629583e70a6e164427d87010fce252415585e50db509ae2c2825b0bfe2852131ca050bfe2802130c7b51155097e12f89af0bfe269a12fc6030c02285a12ec0130c2900e61f383870892096c2ba85f10972) (ReplayFast.packedGroup 6 0x14407080af0696080c343858d1a1a073c3cf4015802a04b203ec30300f9014604b8f0300a102460748ce501a9014602881f880fb002c04e807d0d161a1c1a384fb19c60714048834b1b6a0a1c417809913be25fc4df89c9113e27cc22483e704dd02663fc8a9b180e180c1f3899711aa0a6c1e9407d813a01f441780ab13e2277c4bf8945137e272444f89f30a52026203ec00b013a36d405589f113be25fc4a289bf13da279c4f989d50a520f9c03e40ab8c0602ac4cb409988920f9c2f2827a802b065c11b400b802a0c0c00585070bf201a40de8eb08017026404e868b09f60054343800b064e1ffc1b4810d02ee2fa409d8c04821b25bc1958996813302740868363065a0d1c199836904ce0d943f4809906ce16642fb83270276301a04cc26709f601a40a080ad0132093c142808d0a3e2e821b4c09d153d0d9e1b287e9049e0a1460381630b290d964c289911912260a1b1c00b00290d5e2f282210af6205431a42cd867616c204dc0570f9a0b3200ac3030136005434586870b4e01cc3ff80ef0aea030e04e882f098a001c1c287f90b9614ac3d086ed0ba2111c344835712c6231438d89d481370c0c00a86870d1607141a580c30a26048c04d42379336263c4ce8999132e26344c28447097608da142c98510b628e44df828514550d862bd835086bf27fc528432d865a2722086c99713ce29b44338163021905de0bb897e86bb2064526435994ce2a0425d8a54825b27b409689c8866702744bb89f306be21b2196c35910b9099e1ae889e802b00540aa81530246099a189ca7b10d2072c4f64267800e06ec2c684c5071a0baa096c12d113d080e2908e9e825b25144f889d512fe0aac2f28529025a18d20cbc6030157065c46a401581560c0c04d809d09322a7c04e80150c06265c0cbc197150103b60768442802b272444f894513e227544bf89bf13ce27cc12782ab0bca088429684470976023413d85d3065a0f941f186750c261a4c1c4826904ce087416f831304060a7400a410d92de29fc086899681570c0c055419794fe09e453d40ab813a02ac1998603032d0d7e4ce8a75050a2a1a1aec88b11b2223c41f828511990d66523895914a60a144c6419791aa29844cb8a6d1502219c0cb8a3286af263c4d98932847b0cc411e428385062a1204dc45101363a7a149c5f5052617da199ca37133221a44b98a7b14de235c0468332830f116c6d04001830e2c8400043538a7e3b8c2948a868157227c42a8945137e27544bf89df015627ca1a8cbed13e10d1e31682170bed05ee0bd833f837a0d6211dc5f71cb217d2068c5e90bfe18043ff882f139a08ec06889e2867b17fc4be40f797aa03da031cbdb00c602fe05f82570f4504be6418c8b079a2b8a04dc09b025d0cbe19f833d065d0cfe6908b2b078a349219ec3d1076e2cb2141c999049e235a060c8230182348c1de8d2081830edc1e48d2681370fd41b580c1013507ce73581f31aa506ce52a82831319032606483cf067a34e41de8d30819306cc0648d37077e34ba19ec3c9076e3502199c1630c9d0cc61988a5107020e1451b433187060e14512432f96620eec694432b827629b218eca49070228b2178c383070a288216cc3bb1991089618e82f0828f1d442be876505b104965508233154500be017839280b30e340a38bc1024a089402c847c864b2c141db8b02863b0c7458483d119d90c761eb83c916050c6e6798cef076a33e2162c2c5129d0c667028b5506b507de0fb8b2715ea08e465b41f799ce07dc64c430d95ea33541e08cca85f72e9c11a82f7879a3312179c38d00210bc65858cef079a33e213bc27704fe2c72177c2ef16120ef458242ef878a0f5c67842e585ca2c2a176cb0b19e60f0467c42eb9a762d5c3a883cd168e352a172ccef077633ca171c075000d0b6e5788afb0b1e2ba2082caef15e60ed4576407580ea041216cc57d09290b4625c83d1078a39f411f8cbe85833afc77485f48507093c45e427d870a350c3d442458cc6092a11dc9b7070e2702062cc77018908c6700892e813b027413e421b82aa051422b8230813b02743ba4201870608ea04ec60104360274100800b0995086e2f4830884031804100809d0bc209042f485ff177a26dc10d82830ffd086e2f084d3089e048c23f837b17ae172a100c5ff0435027630082410bc2353c2f687230dde17a404e8bbd000e160c3ff409d848217846a785ed0e461bbc12281230bfe2ef404e85cb088a0dec240409d8a561784377809d17be25f4100825a848b09042f08d4f0bda1c8c2f482450bd21fcc12085e11a9e17b439186ef177a14ac2e5837b0581091616887f30bc20a9c12286ef0bd214ac2e5871708d21ffa168c6cb0f160b4447b42d786461e8c03142d191e23ad447941eb88a21cf40f5421b848223dc5ee89e080ab015410d42c984122b3a06ecdc1139e0372160c679054e0b02146c209040e21c20f6c5ff123d00e619f803883b70cdc14641bb83b607b20a6c14d0d6d05f60be8a8e80af015c1ca40c1818206ea162c385129505060a085f882db02b40b642c385561c8215ac2c3056a2552161c4c90986254a15cc5df0bc2257a0c8c5d918be064215bc5e10bba25c215ac4bf12b90756056833d03aa1e641ad81bf0b6a17ea062c0c50a0e01a20b8cac302e10a561a2851084e7177413941c1838a)))) (q (q (ReplayFast.packedGroup 6 0xfc0b682330096122c55e416d95de122c55d403f807e08fc11c87f082d706dc0dc85f8828305042458c2b03fe2afa039c5f700e617d20b3c2d102820edc58f41598b7609720aacac7152d0546005856e805f0064017414f815e02b41a58c36828f0ef45924141809632c2078c0f112a217da09ec869133229bc033828302c6318a09dc0010dc60ed409cc18118a206045cc8bea825b000406783b70dc504ae554854082531a242cc873f1c95048e1048bf68237180c47d41158412081c43c410d8b1e329a070c6030385035e3778d9a81ab32fc66183c10209026e0d3838701350276004809c81a301341c940098606083c00440bb8bd2001405d40c386f6018a05dc20f017600245de40bb818617a400280bb027a00242f480d505620d0406886010bfe2a542fb843100721fcc427868701ae144c412818702f21c3206bc45102ea141c1bc889902be0234049820b0e460b1c06b865109722f340c540d181aa02ec1a0813d001217a430085ff152a13ec34387ff0ff2034429c850713ad035630080bb027a00242f4833d0fe6082407f8086817702ec061c009019102ee30080bb0b0a030c10482c90cfa1bcc07f8540818700242f480050fe502ee0048c4681370e0c50140998a520d5a04bc57b01a9024629880c28047134c011406f8b56094200fc01f0669013e105812a806f17fc070400985fa090400480910b4e00dc04782410bd2001404c804e806f02441208009011e16b412c85ab0bd2001405d808f006e16ac12085e9000a05b412982510be60c9c0a7806e8123090400485e9000a023c2fb8327012e024404cc08f0412026c2ff86e102361ddc4b689950132021c25c837b1811026e10485ff0dc2046c60f87770cfa28c452686f30219025e1208009011e025c2fb82170bd2001408a812d0d16338c04d41158bd200141208009011e025c2fb821717de02ee1f9809b8bfe070c4678a2d14d229e40e387c0812f090400485f7064e023c01b85e9000a312c06c826300de025c10485ff0dc2046c3bb896d132a026404384b90176048a04bc08f0bd20014048c0db0bd2001404b85ff17c623a437681e1049e3c02037c08f057207b4037815f033a075c08481710136059c4c5404f8bd200141208c3f012e17fc474804f124101be2ff81c31bf6264a004c2fd022a002404882090bfe1b843bb82bf0cfa1a0437987290a7615042e385cd06f617b425c81290d1601bc2838ead06b901be34584fb0d0e0c9c535899512da01bc43240918bd2001408a8009012e081c2ff88e9120a210c04680db049e370a027c6350dda1a0c37c80908013002419b860902be1a1c08f8273041217fc08d80930e4617b4091804f02522f7c5ee86ed0ec625946d68d59129904a64b68b9714f9048e1ae8bdd0569046e4438bdd11a500262f4800501b618240af811f0012013c04b8be30dda17fc6d68905122604a448b4009812e2f8c37a85ff0da2241448980091219045617e81230bd200142ff88cf038628b44308115038e046a091c3370bd200143438609056e047c096804f024504b615b81ed0bfe29e44b48a7714d2296c08a82a70a5a05aa027c33718a605cc027835b02a20564752412382e217b439186790bfe045208fc33718a62fbc0428295024207741ad411b811a38e208ac1c3123e2b3c4b4410d8bfe0e1c0e1854082170d543df40ff8706001a07ec15309050386178831c81bb289c56340d7842617b2064c5ff1a39031601f804b15dd030e15980d6817f141c3f340b581fa0962055c2211759026e2e4846f0bd902662f0879d165d025e2ff887a80fb141c3f0406f82c604e2032ca6314de2a143a78a36800b0be40024059828e16dc008405185a61e1201ac00b0be900562d3868b00ee15ca005c0ad18990016005808f006a014410d800b055e00d402884570a0e00140fa868b00290146005805900a1018e2698e9c80b300d400589cf0716095c02c81fd0d16169c463857280b3002c01a838b1d22001412b8153028a0554018825b00b2231c00582af000e1634037814680b317d46f884b4806b0c0c01a404f824216d4106404b807e07a4582403580160abc01a8d0f00b2013c031800b006a0abc0fa809b0096364406e8b1700ca1a2c2d380ee80cb1a2c06c84eb000e13641d585bd00ca004202cc00b009e018c0fa82af013616340dd805880c700d403e804f806a002c1578b17000a047c08a80630d16169c0e880d90bb6013c19189cf0319018e00582af00c6273c05a4063813a002c002815102a6018c3c183610625018e005800504b605540a9806280fb0b2c1014067946e29bc1f38a84806b002c047803480c7163426287c280b3001c1d784d900b238f40644059800e131426c82ea80ab0a845ef4035806a002c157805905ae015400582af162e096c08a811f03a2176c6b8803100c5016601a800b000a1a1c6c78050806b002c157807d02120b5c09189cf00b2018c04e803102aa05440a9805700ce1e045ce85c10b7e144c1d980c9006a285a033c10b03ee1d0c1af83590aea1ffc0338a9a80fb002c0028059855e01446c881ef017e0732028c2af06461e8c0e6401583e239b2005c00b00fa0c0c06283030016014400a86870d16169c1a3807309b203bc04e85750186131402c823d0366342200ac09d0029014603e800b0236074c416845101fe) (q (ReplayFast.packedGroup 6 0x83c0168115013d00b634586870b1636ac14380df17660b9c25e849b005a08a206fcdab0b16169c34582610381027e01283070f2e05bc2c3813b013e05642df85f1047e04aa04fc025060e2e740b785870276027c14b818b058205341d68117006200740d780df0112244466382b1070a08c206fc5ef01be32640748af48277009414b816f0316246c2bc8eb70dee199c6a6830111bd027e01284b90b7e17c2012c30702de062c09d81730af2027c47a8879041e045401286f70536199c65c824b03be06260c48aaa813f05cc294830703160454180809f09aa1d3415389650c0624ea04fc301031604540b9816f0af2027c75b86f70d02083c09d830705822b5449d895b05360e7c658409f8602088c0c58115041e05cc294816f0af204ec078888501ae179404f82210df617bc2a883c51931088e0b781730af204ec183818b022a08f437b86810476225c59782228477062c08a816f02e615e409d823d0dee1a041078cb9057e0a9408b8ccd073e2c6414d88be822f045c16041738276062c0b9891a8277162c09d417384360c1c0b7818b13b62324105820f03a20a6c0368cb90bde077c0c481728437161c0b7413b8be204ec34586870b4e171444e800d094209c209dc03b02de161c0c58115060e04ec1a48345047a1bb437b86830d02086c46f891b11ea1f3c473413b82de161c0c58115041e0cfc0b580ad060e17dc28882c1048217bc2db81751be639c40a9813b032608ea120cc711972333465e834f13b60e7c4e5423f99ae056c1e08af8847b2f7c5388635119508ee42f86031099070634585a70b1603ba0a3cbef0316144414a8147038108de221856f1cc908d62f78cf6832f16040cb4223860224ea01dc03b0d1505be136822302dd08c645a8a4502ee261a111c307141d086e56782308293180c0a4409f8442160406b8209013d086606d82091509085e285850d0241084e2858242841b29dc1108968840f013c2ff8a5c840715ec54c41ff8c060152023c18b008d06e63018a2e8177002405d8601109e1edc3dc818b00aa023c4f281490a56011409440bb82fe02ea0a3c0b1075904160ba81b9046608d40fb81470189035606a8105079a0b620fece0102910136241804d053d042e0858ad483f3332c66283b519a907d62bd862483e3082410288ae83df0f441eb8cc283db0b9419283d1078a33aa0dec1bd1a8e34f41dd8b58837b06f469983c5167d06f61db83d1169504961118125047e08e45fe4117822e31ca097c1bd1ac604ba0f4c23315d90786432860310a5075e2dc85f7050e08ea07fc2c501fe0e044ab4087810e023c0a44087928e021c1bd8385182606720e9cb8f07e106a629482c9041215ec30c412b857a08241078ccc821f043c104812a830f08243f6404b8206012a064c0c915350616075856e81d3086417d40a38b6e05442fa4055923e061449280551242162c6d5887b040e2c6426b8901122606742c3827c80ab247c48280550292028c047884301b614b40c2892510f60bfc47b857b0085028e2a188e10146070c10780f10af608842d98c9c8147238443d85f7066e23dc14d80a280ab036c43d824f0a5a070c2bd863504f2015437688f70b321a0c37c80e90c6e2382051c87b0386028c31a40cd86822a542fb8039019906162f480090fe503361a082b1186239d46084045841614ac154824f1c021ecc16e867d0cee011433887030d121cd413285930b2e392c066818507fa0a0420b81a91bd504a61278e03030e04a433b41cd951633943c640e98a9e3394074402380461cb20a4c1cd0292265a0e6c993060207320e8c2090536024c12241cf8706161c10485a1059105260048148839b073c0e688e8839f073c2c38980839f24c45ee8994839b0274182899681af082406b4005800a0c220e5c87d1bf6223a0c7c9dd184504e621b84070f22063a067c52d0f5900060678139079200020e4c0bd0386072c03f419d916e29340e68a4f000a09044868205033a0aa43bb8a48833b07345278241149a07244e08989066e1a1c525852d033a0bf44aa419d949e07244e083370d0e292c2ee8005121a08145978773033a10fc08f867d147a1bf42478550839b072418389c083930d343ff8a490392161c50041c99492072437b8be31499072610381c912aa1a045678305121907261a681a386021ffa0c4c3d107ae32bc6b28cb48303279c54088d5132e06044924183834606da0b2c18302c9004e70e8012809f0d4451c81cf15062364027886b011a29fc0e681c90cfa19fc3388653156a14940c4815f150e1824127899a839b0af436681cd03a107260e488d883a32364027886b011a101c35c86f106a5073e0028928839b0e0c50e41c985fa2cbc4ba404f91b228e40028929150e023c4cd804f064e20cc0ea806f0bed013e17e8975054e093c187804f1505071e1798006838b0e14003403f807e07da0dec1bd038a2b841de8ae2838b0f041e28c8a837b321456f83d7190d06e617782ec836f06cc444820910f906ce44488d6833b0a9c11081c9165d065e110818d965e0a6c332418b860a00120c3c24f0f4a380a0c0c29b02ef08143fd40e181c201fa0bac30d17860f5c1de8aee82e72bac65883c5196d01fe14688f9040a226a039c07f00e505b613583aa828315ec2948550815f02bc056834a80970c5c15d403f8282) (ReplayFast.packedGroup 6 0x322400784371482033c03780250416333a032c055013a01941058404813f029c05b80a90d0e076c04f40a7816e00ac78883ab014e1ccc3e540a7816e02a4221802b1e220eac04081eb002e162c6b584d9038d027e01680508137011c02fc18b0fe6017c105813a80bf007c053838b03161fcc003809f0c06161c5ee877700be026a04fc18b014e0e2c3f980070b0e2f743bb809f00bf0a941a082f50d0e017c11540a7803e032c0c587f3000e14ac06d804f0d0e0c9c07f868d0cf61bc4053875f0a7e042406187fe81ff062c3f980cb05521e3409d40db83161fcc15480070af21dda065c149019502d61a0800480cb036c3a780b4808f011c03240e9808e04a2072c0470395037e0238180809f011c02740db808e2982067c0471229032e023897e817f011c45940bb808e242a05cc047137d02d60238a32815b011c47540ab808e239204fc0471289027602388d48137011c4b74087808e24ca037c047118901ae023887c803f011c0c5821900ca1e9c4f980db00de21b4035801f133a380433e86770de61a24101804f01ca1a2c3438977064e0c440af81630012114427b80dd0559007e02387a713e6062c06d806f066e1a1c02781a9003e25da037c7f9008e01bc52a88db011e26740c580db0e1219f43798065092e001a037c04711b628ec0c580db00ca082c037863712ee073c003406f808e023c4ce818b01b6380433e86f30cee20dc03281d500de169c19c804f06a625dc591837b088a2f6203bcdab0b16037c343868b0b4e0a441738bb30322126c03b8732808b062c25c83071b56011402a808714ee233c4f08197060225a2043c4b91b56011418084b90be215d40c58055033a0e140c38663013e083c04380f1048e0924648829700da0f140a680c4808b0c1c0224087833a08341c2810f10c6021c110810b015502660c58bef0602135458c8dab028e15d46b183ad022e00ac05882a5071602642ba8dab0316083c04d809d013e02b4022c4c7008902b602a86d50419027e0c581c3098e02b204ec0e9198a2ce41198b811a25026e07f8221034e026c1c0809c813336ac078818b041e02646778c99015a0e141c081e0813303c40c5820f013221bc07f8c908133062c04c809f0156063402a84c7121d02ae46884c711750266055809901ae2cbc45c84c7119d02660c58055036a131c04c809c815b062c091809c8157179433e86770dfa1a0c05c8552810b12141cf84c1058205ba03ec899165e24f2032c82f11ae062c4938a8500ca298c03e899905060aa408e8869183e021433b804f0d12071434340858bc614b449382a911ae209c0d98c1f02ee033c08a867d0cee0a6414e859b02c2058c33887030c1e04ac1348597089a1ac404683e880fb235c1a6818b066e0bf43438a37026e05c44b9804f1e4221a40658633011a06cc10780aa80cb0d3408f899902e221a403e800902c6021427d8064810b062c49382a90bea1a2c2cc804f0a5a2a7446b407d905602140568bef0316065422b850700fa02fc345813514ca03747794067866e0c82032ca7b09b620bc0c5892700ca0cdc343811f05fa019c0278a6312e607f4088406589b620bc032804f0d16338c05a813c80cb062c49389990552136c0fe80bb14c6019422585e31b4902ee0fe84db00ce062c4938999055220bc05d8a8517de0fcc0cc85990c6e25cc2f28e67088a07ec09ec11d02f604f20ccca370332058c4348195823a20ba0b8c9ed023b2a140478999036e05c40c5892711ae076408e819502be04520b8c08f050626640c58927150a235c0b883470366083c08a822d195106de04782831332062c493882b03aa2fbc042812118420c9c19c8e4b12e61a3433d81b7159d015e23b805683f32bb465f83c5198907c657783b715e907a60148dd302cd00760fc801d19860edc664401d877a0f2465f40118022001a00dc31b003633b41db8cf080370ef41e48cea8033006c00c801d02d305a415d837c82cf07b40fb80c502ce0b441db81e882d3006c00e8532804b2f2c7204009801205a401281f0801307c4004802513b107c600481f113ae17fc4ef41f18c061804536400985fa00240f8830712ce29bc53a821b17b907c60c583070012247201bc037066107860f8890680430084123417182e20d7a060c32f1ac203020e2c3270f1902760ce809d008905be11a8cf2813b011c1838a5080d702740b78307000e0e140c58047150221b43b580db043201aa0b7c09d008e0c1c52a409d835e1fe404e85750316036c2f884b9060207840b782a7038a097a04ec18b01b607840e2810e808f011c04e41fd8a5214b454241dd8b36200a09bc33717c2314c0ee813680eb17bc03a4173838605ca0efc18b01ba0fda0e0cacf1c0224b20d7c19d008b180c02241a385461e4c18b8f0c82e707f402a412984422392052c0a513a2180c52e40a5860e081a022c9c3031623c41048045138a15ec0d18939008a2714294853b03161bdc75488f0808b062c4788173008a011c4e440458d0e0d044bd89c30f5e02944e38527112601140944173938623c449c82a7138e26c4449820b04020b7206bc5290b02179406b86850df61c64672854e82df250c301896c82772e3424c40bb86760dfa023c6010bfe0bf44f080bb1131011602380448257011c3144115840a1df204fc9c5098e278a012c18b004a))) (q (q (ReplayFast.packedGroup 6 0x8e66a82f715e9008600180090b86188407580e3004200b40118c5918de30b40b28bb6805b018434b81ab15e22bb45468ab315f62bac20b8040804708e40c4402199222b9c1e88c98803b007c2fa8003000e062c1078009001a03c40008013068617bc00e80210037001c0ba801b02a6124c0054021801a0004009801f0316000c00480f1041e0d0c00385f5003a0e340508150803b17bc0108621003900862f781bd03f207c40f6854d07a2332a00fc00d0002004c00c80b4802717e4006800100260e2c083401b803a39c40ba4005803200340024013837e00240094019801a006c000400f8706023409c400d801204fc001c00d003e011c0c5800300020bf4065813b001e1fca006c00306020002001c009001a000c00d8005031617c400c80890041006e09b8534803312f41c6400d811e0332001c00900060034108834105622a5418f808f0072004c2758aa6801b000c004838b045d000e3c3838b001a000c0ac818b041e1d0a00ac2c1075a3aac1ba81a2802705e46ab81031b41003600180e704a6079a001c0810106019c00181e500a1000e041808100ce2b0400b8029031608543a14001805a0034011801300020a4c0c58009000600640a78007058235ac2db80150316006a016c00d0be2056c00685f10316002400080030046004c0a78007058200b411b8074805b27740178393071e05a2011c00d000e000c009800903162c6426a80f10046051c034802d006612cc0a5818b041e0092019c033001a062c00484d5028e001c0098069005a083c58c802317de000c0008459012a077c1a3803702ae37cc0c980d1025a02f400e80450b6e1aec3cd883c806f003400484d5000e062c1078b19004603c400180248067003400484d5028e004c0c58069005a2c6401180f117de000c0a98145044e12cc07c80070316083c01981191ca6129c0b34033841e001c09387bd075a059a001c00d0142000a016c0b10eb5000e009800100060a2c0b5828f00d1008e00981d68007003426b800d0002008c61b8725016617e400585f700120b0400985f100e616dc2dc802d000e062c73889dd13d6000c02b80fb0209008e006803b0be2004c0c580af0002008c22a8453190200b47388057000500b62f880090582028c07e8010804700ec23d800d0026062c01d85f1015e39c44f58c81031e000a00dc9dd0725004e183800c800300dc000833f0a1a13d2000c00d005a17c41838073001200dc34882c1068e00042fb85b7002600cc01181c704a616e400d40339b9203da00dc18b041e001c6f9807102960a24060801d003621bc03f82d5065201ec03c888c8027003401685f1000217dc2db818b041e0c1c0398009006e1a44160834708be11742288e1d0046071c019807104a50006006802d060e01a40c585f1041e01cc00480370d220b040038347078602bc11b804d08a20254009838d038e00746f980491bd2055c00080bc809b13dc09a817d038e37cc6b5804902ae066a01dc4d7001900b600684d7001203640c580f1041e00ec016815b01da1d0a01dc5ef001900de0c580dd03a500b600685f1071a002458c802185820082011c00d071a00240c58029002e009c0548f11057607cc11b80071ad6008a012c04503ed008e03a80108043056c171401580ea0162007c20b1c0219f433b87030d120aa40e6400d8316060c0238009009e003433e86f303763ada006c047003e0024027800d0af62f747008086801b00240278529031603a405580ad0af6179415581f50a7600846f780d30dda1a0c34486f900d6087416f809702820b0c24781dc80130034004857500ee062c2d38183008e1a1c0078337003e2f7c37b86810dea1af41a3820f000e0ce40b98015070610dc200810d19b100560e080ba801b16f4004c0770316169c0048183041e1a1c0078c41059a0ce419b868b0b8a064400f8347084618840aa82db001a03bc0b68733176500360068bcf0201003e00485a7001e00542e2858b00a1005600780b70152110a007c18b041e003c2c580050d0e0d0401683470122037c00f8183000e0b9c170801502b6054c02680c9035e0e3436e40158b4e00243438341068e162c003868b004a008c00a85d50a5e155c15680c501aa0b6c4f581e30782014c0d2813a805b062c007858b03061a1c00282e705d20b84108820f00121a2c2d385430ade061431080c700b600b45758c8f185632ec02e827f0342022c0aa8cb2805b00240c5820f001e162c0c18005059e1a1c17482e70d1606141088621004a15bc07180c708660b841a08007008e15d419385a70a8600b41bd89eb17820db42a0825502261bd40ae86af02aa12e4269847507be054427b84f102be05fc0728125053603cc03c402d800e15d40c5802d15da0e0c05d80bf03a202e2016c02d0472309a016c05d000e068411c8c9f192209d404583bb192a03140d88730804b001c1c68037195e324411c8aec801f1a1c34585a700ee011c00282e700be03ba004c687050e0a5c3458007013e0024109821700ee062c0238183003e03241c18ee30dee19d434087f302762c6c700821f0212032c7918aac8013027c01d868b001204842898077013500263458ce30b7e1a1c04f8133000e13ec2d3818b17de10b407787331b7600940168009003e003c06440258d0e0ce40cf8318801f011c1c183e700ca) (ReplayFast.packedGroup 4 0x3c0088209000615d4049829b0cc6091c00982210371004e301894c802323bc48488dd035a21d2007c007001a062c00c80030aea0024008805500262104438800f11f5004e003818b0012000c2ba800d003207fc008c3830412073c2a086f70d020afc2e780110c06221c02188488023250403e887f001e211a005c01f000617bc00b80190012002c0988a768017062c0048019002e002c08d8054801700240018575002e002c036801103a2180c46840118032003400480030aea005c4a08bdd13dd002e006818b002e001c107800901e20004009834500160b040528011007e059c4f581428023000c00980190b7200d4731400b8016028400f400b803e003400c818b0006001c107800901e200040098343008a00942e185b91b52398c5ce85f5025e002c008814d0392006a008c0030316083c0038009001a03c401285c3003203d404c8010802f005c2d98002802f007c003818b041e0024006800100260d1400c85f5003a00a400b8027005602a405b87971bee35ac28984d503d202841c9401d83160064070801f0bea001c0c5820f00120034078800100260d0c1a28019061600741cc814d1d560b04216875b007a3b047278117090a00c4063804b062a0084011815300c60262011c225004607bc5788acb157609dc57d84171005)) (q (ReplayFast.packedGroup 2 0x2eb2001c00f000e002c00680010006002407880d9002a004c12680170c0629da00bc5750442065c2f788cf07ba02144614013831607fa008c00f000e003400c8009031626e44838a35115e065c4a7400f800e003400c80090316003c0088017002626ec06b8936802f22c406b88828027062c004800d0032) (ReplayFast.packedGroup 1 0x68003011e0002001c0090316003400c8007001e004400280f10006083c4f4807f13c2214449f889b086e02341108c970872))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24888 : (runProg 6 (evenMask 217) (s24888,get4 s24888 0) p24888).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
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
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h64 h76 h84 h92 h100 h112 h118 h120 h123 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u28 := (R u92 Z1394 92)
  have u54 := (R u118 Z2772 118)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u63 := (R u127 Z3211 127)
  have u117 := (R u126 (R u120 (R u118 Z2800 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2809 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2812 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2813 118) 120) 126)
  have good : Claims4 f s24888 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4616,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,(R (R Z5665 u100 100) u112 112),Z864,Z864⟩,⟨(R (R Z1945 u46 46) u54 54),Z7095,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5210 u86 86) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5848 u112 112) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7463,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3570⟩,⟨⟨(R u65 Z428 65),(R (R Z5356 u100 100) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u92 (R u76 Z1430 76) 92),Z6809,(R u92 (R u76 Z1430 76) 92),(R u92 (R u76 Z1430 76) 92)⟩,⟨Z2423,Z7630,Z2423,Z2423⟩,Z3805⟩,⟨⟨Z653,(R (R Z5525 u100 100) u112 112),Z653,Z653⟩,⟨Z1723,Z6906,Z1723,Z1723⟩,(R u20 Z2676 20),Z4307⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4676 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z926 20),(R (R Z5710 u102 102) u112 112),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2010 71),Z7172,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3372⟩,⟨⟨(R u7 Z306 7),(R (R Z5248 u86 86) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u120 Z1228 120),Z6734,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2220,Z7501,Z2220,Z2220⟩,Z3620⟩,⟨⟨(R u76 Z481 76),(R Z5398 u112 112),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6832,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u64 Z2471 64),Z7769,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3858⟩,⟨⟨(R u7 Z710 7),(R Z5588 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1787,Z6934,Z1787,Z1787⟩,(R (R Z2849 u56 56) u63 63),Z4372⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4939,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z983 20),Z5759,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z2055 u56 56),Z7276,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3427⟩,⟨⟨(R u71 Z331 71),(R (R Z5278 u86 86) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6756,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2247,Z7540,Z2247,Z2247⟩,Z3689⟩,⟨⟨(R u76 Z529 76),Z5438,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u127 Z1592 127),Z6863,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7825,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z4072⟩,⟨⟨(R u71 Z748 71),(R Z5610 u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1825,Z6966,Z1825,Z1825⟩,(R u120 (R u118 Z2920 118) 120),Z4452⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5036 u112 112) u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R Z5800 u112 112),Z1082,Z1082⟩,⟨Z2131,Z7335,Z2131,Z2131⟩,Z3505⟩,⟨⟨(R u71 Z363 71),(R Z5320 u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u92 Z1368 92),Z6788,(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7581,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3739⟩,⟨⟨Z602,Z5476,Z602,Z602⟩,⟨(R u1 Z1666 1),Z6886,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2651,(R Z4246 u86 86)⟩,⟨⟨Z811,(R (R Z5632 u112 112) u114 114),Z811,Z811⟩,⟨Z1871,Z7055,Z1871,Z1871⟩,(R u57 Z3022 57),(R (R Z4531 u102 102) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4644,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z879 20),(R (R Z5674 u100 100) u114 114),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1977,Z7106,Z1977,Z1977⟩,Z3323⟩,⟨⟨Z263,(R (R Z5216 u86 86) u114 114),Z263,Z263⟩,⟨(R u71 Z1165 71),Z6713,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2196,Z7471,Z2196,Z2196⟩,Z3589⟩,⟨⟨Z440,(R Z5368 u102 102),Z440,Z440⟩,⟨(R u92 (R Z1442 u84 84) 92),Z6813,(R u92 (R Z1442 u84 84) 92),(R u92 (R Z1442 u84 84) 92)⟩,⟨Z2440,Z7663,Z2440,Z2440⟩,Z3818⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5544 u112 112),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1730,Z6917,Z1730,Z1730⟩,(R u20 Z2686 20),Z4320⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4686 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z964 u84 84),(R (R Z5725 u102 102) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2018 71),Z7203,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3384⟩,⟨⟨(R u71 Z318 71),(R (R Z5253 u86 86) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),Z6740,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2228,Z7508,Z2228,Z2228⟩,Z3647⟩,⟨⟨Z493,Z5410,Z493,Z493⟩,⟨Z1554,Z6837,Z1554,Z1554⟩,⟨(R u57 Z2509 57),Z7778,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3864⟩,⟨⟨(R u7 Z719 7),(R (R Z5592 u100 100) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1805,Z6941,Z1805,Z1805⟩,(R u120 Z2857 120),Z4404⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4959 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z5768 u112 112) u114 114),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u57 Z2089 57),Z7298,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3445⟩,⟨⟨(R u7 Z335 7),(R Z5287 u86 86),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u92 Z1316 92),Z6764,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2254,Z7547,Z2254,Z2254⟩,Z3707⟩,⟨⟨(R u76 Z579 76),(R Z5452 u100 100),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u127 Z1598 127),Z6867,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2620,Z7843,Z2620,Z2620⟩,(R Z4100 u114 114)⟩,⟨⟨Z773,Z5615,Z773,Z773⟩,⟨Z1829,Z6985,Z1829,Z1829⟩,(R u57 Z2940 57),(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5045 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5817 u112 112) u114 114),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2145,Z7399,Z2145,Z2145⟩,Z3519⟩,⟨⟨(R u71 Z368 71),(R Z5333 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u92 Z1373 92),Z6794,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2332,Z7586,Z2332,Z2332⟩,Z3757⟩,⟨⟨Z625,(R (R Z5488 u112 112) u114 114),Z625,Z625⟩,⟨(R u65 Z1689 65),Z6890,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2660 u123 123),Z4260⟩,⟨⟨(R u1 Z825 1),(R Z5638 u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1893,Z7061,Z1893,Z1893⟩,Z3071,Z4554⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4654 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z5687 u100 100) u112 112) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨(R u7 Z1987 7),Z7147,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3328⟩,⟨⟨Z269,(R (R Z5235 u86 86) u100 100),Z269,Z269⟩,⟨(R u71 Z1172 71),Z6719,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,Z7493,Z2207,Z2207⟩,Z3595⟩,⟨⟨(R Z461 u12 12),Z5380,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6817,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u127 Z2446 127),Z7705,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3825⟩,⟨⟨Z683,Z5564,Z683,Z683⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z6923,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,(R (R Z2740 u54 54) u61 61),Z4332⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4702,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z969,(R (R (R Z5734 u102 102) u112 112) u117 117),Z969,Z969⟩,⟨(R u71 Z2023 71),Z7220,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3390⟩,⟨⟨(R u71 Z322 71),(R (R Z5263 u86 86) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1274 121),Z6745,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2238 u123 123),Z7515,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3663⟩,⟨⟨(R Z514 u12 12),(R Z5424 u112 112),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1577 u63 63),Z6852,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2548 121),Z7801,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3881⟩,⟨⟨(R u7 Z725 7),(R Z5598 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1816 u100 100),Z6948,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u127 Z2869 127),Z4432⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4985 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1044,(R Z5777 u114 114),Z1044,Z1044⟩,⟨(R u121 Z2115 121),Z7302,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3454⟩,⟨⟨(R u7 Z339 7),(R (R Z5293 u86 86) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1352,Z6771,Z1352,Z1352⟩,⟨Z2271,Z7553,Z2271,Z2271⟩,Z3713⟩,⟨⟨(R u92 (R u76 Z584 76) 92),(R Z5462 u102 102),(R u92 (R u76 Z584 76) 92),(R u92 (R u76 Z584 76) 92)⟩,⟨(R u64 Z1616 64),Z6875,(R u64 Z1616 64),(R u64 Z1616 64)⟩,Z2637,(R Z4191 u86 86)⟩,⟨⟨(R Z783 u12 12),Z5620,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1833,Z6990,Z1833,Z1833⟩,(R u57 Z2947 57),(R (R Z4487 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z5195 u86 86),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u7 Z1135 7),(R Z5828 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7409,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3531⟩,⟨⟨Z387,Z5342,Z387,Z387⟩,⟨Z1381,Z6800,Z1381,Z1381⟩,⟨(R (R Z2342 u110 110) u125 125),Z7613,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3778⟩,⟨⟨Z635,(R Z5494 u114 114),Z635,Z635⟩,⟨(R u65 Z1698 65),Z6895,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2664 u123 123),(R Z4286 u112 112)⟩,⟨⟨(R u65 Z845 65),Z5645,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1920 u102 102) u117 117),Z7070,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,(R (R (R Z3118 u122 122) u123 123) u128 128),(R Z4566 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4666 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R (R Z5693 u100 100) u114 114),Z917,Z917⟩,⟨(R u7 Z1995 7),Z7156,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3352⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z5240 u86 86) u112 112),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u20 Z1183 20),Z6726,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2212,Z7497,Z2212,Z2212⟩,Z3609⟩,⟨⟨(R u76 Z477 76),(R Z5391 u114 114),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1487,Z6823,Z1487,Z1487⟩,⟨Z2461,Z7715,Z2461,Z2461⟩,Z3837⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5575 u114 114),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1765,Z6927,Z1765,Z1765⟩,Z2825,(R Z4344 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4921 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z976 20),(R Z5745 u102 102),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2048,Z7266,Z2048,Z2048⟩,Z3417⟩,⟨⟨(R u71 Z327 71),(R (R Z5271 u86 86) u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1280 121),Z6749,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,Z7520,Z2242,Z2242⟩,Z3674⟩,⟨⟨Z519,Z5433,Z519,Z519⟩,⟨(R u127 Z1586 127),Z6859,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7810,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,(R Z3947 u112 112)⟩,⟨⟨(R u71 Z740 71),(R (R Z5602 u102 102) u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1821,Z6957,Z1821,Z1821⟩,(R u120 Z2911 120),(R Z4443 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5000 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1073 u86 86) u117 117),Z5794,(R (R Z1073 u86 86) u117 117),(R (R Z1073 u86 86) u117 117)⟩,⟨(R u121 Z2123 121),Z7316,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3472⟩,⟨⟨(R u7 Z343 7),(R Z5305 u86 86),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1361,Z6780,Z1361,Z1361⟩,⟨(R (R Z2289 u100 100) u112 112),Z7560,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,Z3725⟩,⟨⟨(R u92 (R u76 Z591 76) 92),Z5471,(R u92 (R u76 Z591 76) 92),(R u92 (R u76 Z591 76) 92)⟩,⟨(R u92 Z1649 92),Z6880,(R u92 Z1649 92),(R u92 Z1649 92)⟩,Z2643,(R (R Z4227 u86 86) u112 112)⟩,⟨⟨(R u76 Z796 76),(R Z5626 u114 114),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1837,Z7025,Z1837,Z1837⟩,(R u121 Z2963 121),(R Z4496 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5200 u86 86),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5839 u112 112) u114 114) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2177,Z7421,Z2177,Z2177⟩,Z3564⟩,⟨⟨(R u65 Z421 65),(R Z5346 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u92 (R u76 Z1423 76) 92),Z6804,(R u92 (R u76 Z1423 76) 92),(R u92 (R u76 Z1423 76) 92)⟩,⟨(R Z2347 u125 125),Z7623,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3784⟩,⟨⟨Z647,(R Z5509 u100 100),Z647,Z647⟩,⟨(R u65 Z1704 65),Z6899,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2669,Z4294⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5657 u100 100) u102 102) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1925,Z7077,Z1925,Z1925⟩,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R Z4594 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4622 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z865 20),(R Z5667 u100 100),(R u20 Z865 20),(R u20 Z865 20)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7096,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5211 u86 86) u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5855 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7464,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3572⟩,⟨⟨(R u65 Z430 65),(R Z5361 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u92 (R u76 Z1432 76) 92),Z6810,(R u92 (R u76 Z1432 76) 92),(R u92 (R u76 Z1432 76) 92)⟩,⟨(R Z2425 u63 63),Z7637,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3806⟩,⟨⟨Z654,(R Z5530 u100 100),Z654,Z654⟩,⟨Z1724,Z6909,Z1724,Z1724⟩,Z2680,Z4308⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4679 u114 114) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,(R Z5712 u102 102),Z943,Z943⟩,⟨(R u71 Z2012 71),Z7174,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3373⟩,⟨⟨(R u7 Z309 7),(R (R Z5249 u86 86) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1229 u84 84) u86 86),Z6735,(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z2222,Z7503,Z2222,Z2222⟩,Z3642⟩,⟨⟨(R u76 Z482 76),(R (R Z5399 u112 112) u117 117),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6833,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2472,Z7771,Z2472,Z2472⟩,Z3859⟩,⟨⟨(R u7 Z713 7),(R Z5589 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1788,Z6937,Z1788,Z1788⟩,(R (R Z2850 u56 56) u63 63),Z4384⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4945 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z986 20),(R Z5761 u112 112),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z7278,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,Z3428⟩,⟨⟨(R u71 Z332 71),(R (R Z5279 u86 86) u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6757,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2248,Z7541,Z2248,Z2248⟩,Z3690⟩,⟨⟨Z545,(R Z5439 u117 117),Z545,Z545⟩,⟨(R u127 Z1594 127),Z6864,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2613,Z7827,Z2613,Z2613⟩,(R Z4076 u100 100)⟩,⟨⟨(R u71 Z749 71),(R Z5611 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1826,Z6976,Z1826,Z1826⟩,(R u120 Z2923 120),Z4462⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5037 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R Z5805 u114 114),Z1088,Z1088⟩,⟨Z2136,Z7337,Z2136,Z2136⟩,Z3509⟩,⟨⟨(R u71 Z364 71),(R Z5321 u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u92 Z1369 92),Z6789,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7582,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3753⟩,⟨⟨Z609,Z5479,Z609,Z609⟩,⟨(R u1 Z1672 1),Z6887,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2652,(R Z4248 u86 86)⟩,⟨⟨(R u1 Z814 1),(R Z5633 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1874,Z7056,Z1874,Z1874⟩,(R u57 Z3032 57),(R Z4535 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4650 u112 112) u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z882,(R Z5678 u100 100),Z882,Z882⟩,⟨(R u7 Z1981 7),Z7121,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3324⟩,⟨⟨Z266,(R Z5220 u86 86),Z266,Z266⟩,⟨(R u71 Z1167 71),Z6715,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2198,Z7479,Z2198,Z2198⟩,Z3591⟩,⟨⟨Z446,(R Z5371 u102 102),Z446,Z446⟩,⟨Z1447,Z6814,Z1447,Z1447⟩,⟨(R u127 Z2441 127),Z7673,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3821⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5545 u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1732,Z6918,Z1732,Z1732⟩,(R u120 Z2697 120),(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4688 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z966 u84 84),(R Z5730 u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2019 71),Z7204,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3385⟩,⟨⟨(R u71 Z319 71),(R (R Z5256 u86 86) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),Z6741,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2230,Z7509,Z2230,Z2230⟩,Z3649⟩,⟨⟨Z506,(R Z5413 u117 117),Z506,Z506⟩,⟨Z1564,Z6848,Z1564,Z1564⟩,⟨(R u57 Z2512 57),Z7787,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3866⟩,⟨⟨(R u7 Z720 7),(R Z5593 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1813 u100 100),Z6942,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u127 (R u120 Z2859 120) 127),Z4416⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4979 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5769 u112 112),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u57 Z2095 57),Z7299,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3446⟩,⟨⟨(R u7 Z336 7),(R (R Z5288 u86 86) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u92 Z1328 92),Z6765,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2256,Z7548,Z2256,Z2256⟩,Z3708⟩,⟨⟨(R u92 (R u76 Z580 76) 92),(R Z5454 u102 102),(R u92 (R u76 Z580 76) 92),(R u92 (R u76 Z580 76) 92)⟩,⟨Z1600,Z6868,Z1600,Z1600⟩,⟨Z2623,Z7844,Z2623,Z2623⟩,Z4104⟩,⟨⟨Z774,Z5617,Z774,Z774⟩,⟨Z1830,Z6986,Z1830,Z1830⟩,(R u57 Z2941 57),(R Z4478 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5049,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5819 u112 112) u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2151,Z7400,Z2151,Z2151⟩,Z3522⟩,⟨⟨(R u71 Z369 71),Z5338,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u92 Z1375 92),Z6795,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2334,Z7605,Z2334,Z2334⟩,Z3763⟩,⟨⟨Z628,(R Z5489 u112 112),Z628,Z628⟩,⟨(R u65 Z1692 65),Z6892,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2661 u123 123),(R Z4266 u100 100)⟩,⟨⟨(R u1 Z827 1),(R (R Z5639 u114 114) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1894,Z7063,Z1894,Z1894⟩,(R u64 Z3088 64),(R Z4562 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4655 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z914 u84 84) u114 114),(R (R Z5688 u100 100) u112 112),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨(R u7 Z1990 7),Z7148,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3339⟩,⟨⟨Z270,(R Z5237 u86 86),Z270,Z270⟩,⟨(R u71 Z1174 71),Z6720,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2208,Z7494,Z2208,Z2208⟩,Z3596⟩,⟨⟨(R Z462 u12 12),(R Z5383 u112 112),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6818,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2449 u112 112),Z7708,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3830⟩,⟨⟨(R Z700 u110 110),(R (R Z5566 u112 112) u114 114),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6924,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R (R Z2741 u54 54) u61 61),Z4334⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4704,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z971 20),(R (R Z5736 u102 102) u112 112),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2030,Z7222,Z2030,Z2030⟩,Z3412⟩,⟨⟨(R u71 Z324 71),(R (R Z5266 u86 86) u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),Z6746,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2239 u123 123),Z7516,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3666⟩,⟨⟨(R Z515 u12 12),Z5429,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1579 u63 63),Z6856,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2556 u114 114) u117 117),Z7802,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,Z3898⟩,⟨⟨(R u71 Z733 71),(R Z5599 u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1817,Z6953,Z1817,Z1817⟩,(R u120 (R u118 Z2905 118) 120),Z4434⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4987 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1049,Z5781,Z1049,Z1049⟩,⟨(R u121 Z2117 121),Z7303,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3456⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5294 u86 86) u112 112) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1355,Z6772,Z1355,Z1355⟩,⟨(R u76 Z2272 76),Z7555,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3715⟩,⟨⟨(R u92 (R u76 Z586 76) 92),Z5464,(R u92 (R u76 Z586 76) 92),(R u92 (R u76 Z586 76) 92)⟩,⟨(R u92 Z1637 92),Z6876,(R u92 Z1637 92),(R u92 Z1637 92)⟩,Z2638,(R Z4199 u86 86)⟩,⟨⟨(R u76 Z785 76),(R Z5621 u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1834,Z7017,Z1834,Z1834⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4490 u100 100) u114 114)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5196 u86 86) u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1137 7),Z5830,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7411,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3533⟩,⟨⟨(R u1 Z389 1),Z5343,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1384,Z6801,Z1384,Z1384⟩,⟨(R (R Z2344 u110 110) u125 125),Z7614,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3780⟩,⟨⟨Z641,(R Z5497 u114 114),Z641,Z641⟩,⟨(R u65 Z1700 65),Z6896,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2665 u123 123),(R Z4288 u112 112)⟩,⟨⟨(R u65 Z847 65),(R Z5648 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1921 u102 102) u117 117),Z7073,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,(R u127 Z3257 127),Z4570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4668 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z919 20),(R (R Z5696 u100 100) u114 114),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u7 Z1996 7),Z7158,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3353⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z5241 u86 86) u114 114),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u20 Z1193 20),Z6731,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2216,Z7498,Z2216,Z2216⟩,Z3610⟩,⟨⟨(R u76 Z478 76),Z5392,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1490,Z6824,Z1490,Z1490⟩,⟨(R u64 Z2462 64),Z7716,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3840⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5579,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1767,Z6928,Z1767,Z1767⟩,Z2837,(R Z4346 u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4931 u86 86) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z977 20),(R (R Z5748 u102 102) u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2052,Z7267,Z2052,Z2052⟩,Z3422⟩,⟨⟨(R u71 Z328 71),(R Z5272 u86 86),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1282,Z6750,Z1282,Z1282⟩,⟨Z2243,Z7521,Z2243,Z2243⟩,Z3675⟩,⟨⟨(R u76 Z522 76),Z5435,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u127 Z1588 127),Z6860,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7813,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z4060⟩,⟨⟨(R u71 Z742 71),(R Z5603 u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1822,Z6959,Z1822,Z1822⟩,(R u120 Z2914 120),(R Z4444 u112 112)⟩⟩,⟨⟨⟨Z88,(R Z5010 u102 102),Z88,Z88⟩,⟨(R (R Z1074 u86 86) u117 117),(R (R Z5796 u112 112) u114 114),(R (R Z1074 u86 86) u117 117),(R (R Z1074 u86 86) u117 117)⟩,⟨(R u121 Z2125 121),Z7320,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3500⟩,⟨⟨(R u7 Z344 7),(R (R Z5308 u86 86) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1363 u28 28),Z6782,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,Z7562,Z2295,Z2295⟩,Z3733⟩,⟨⟨(R u92 (R u76 Z592 76) 92),Z5473,(R u92 (R u76 Z592 76) 92),(R u92 (R u76 Z592 76) 92)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6881,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2645,(R (R Z4228 u86 86) u112 112)⟩,⟨⟨Z798,Z5627,Z798,Z798⟩,⟨Z1838,Z7026,Z1838,Z1838⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R Z4499 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5201 u86 86) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5841 u112 112) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7428,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3566⟩,⟨⟨(R u65 Z422 65),Z5347,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u92 Z1424 92),Z6805,(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2401,Z7624,Z2401,Z2401⟩,Z3786⟩,⟨⟨Z649,Z5511,Z649,Z649⟩,⟨Z1712,Z6900,Z1712,Z1712⟩,(R u20 Z2670 20),(R Z4299 u117 117)⟩,⟨⟨(R u65 Z854 65),(R (R Z5658 u100 100) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1928,Z7078,Z1928,Z1928⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z4600 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4624 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z875 20),(R Z5670 u100 100),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7100,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3318⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5214 u86 86),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5858 u114 114) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2189,Z7469,Z2189,Z2189⟩,Z3574⟩,⟨⟨(R u65 Z431 65),(R (R Z5366 u102 102) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u92 (R u76 Z1436 76) 92),Z6811,(R u92 (R u76 Z1436 76) 92),(R u92 (R u76 Z1436 76) 92)⟩,⟨(R Z2427 u63 63),Z7639,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3808⟩,⟨⟨Z657,(R Z5540 u102 102),Z657,Z657⟩,⟨Z1726,Z6911,Z1726,Z1726⟩,(R u20 Z2681 20),Z4316⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4680 u114 114) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z956,(R Z5715 u102 102),Z956,Z956⟩,⟨(R u71 Z2013 71),Z7176,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3375⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5251 u86 86) u100 100) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1235,Z6737,Z1235,Z1235⟩,⟨Z2224,Z7506,Z2224,Z2224⟩,Z3644⟩,⟨⟨Z485,(R Z5401 u112 112),Z485,Z485⟩,⟨(R Z1499 u125 125),Z6834,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u64 Z2474 64),Z7772,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3861⟩,⟨⟨(R u7 Z714 7),(R Z5590 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1790,Z6938,Z1790,Z1790⟩,(R Z2851 u63 63),(R Z4396 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4946 u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z989 20),(R Z5764 u117 117),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2083,Z7294,Z2083,Z2083⟩,Z3430⟩,⟨⟨(R u71 Z333 71),(R Z5283 u86 86),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6759,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2250,Z7542,Z2250,Z2250⟩,Z3691⟩,⟨⟨(R u92 (R u76 Z575 76) 92),Z5441,(R u92 (R u76 Z575 76) 92),(R u92 (R u76 Z575 76) 92)⟩,⟨(R u127 Z1595 127),Z6865,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2618,Z7828,Z2618,Z2618⟩,(R Z4080 u102 102)⟩,⟨⟨(R u71 Z751 71),Z5612,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1827,Z6978,Z1827,Z1827⟩,(R (R u120 Z2929 120) u128 128),Z4464⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5038 u112 112) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5809,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2138,Z7338,Z2138,Z2138⟩,Z3512⟩,⟨⟨(R u71 Z366 71),Z5325,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u92 Z1370 92),Z6791,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7583,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3754⟩,⟨⟨Z620,(R Z5481 u112 112),Z620,Z620⟩,⟨(R u1 Z1674 1),Z6888,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2655,Z4254⟩,⟨⟨(R u1 Z817 1),(R (R Z5634 u112 112) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1877,Z7059,Z1877,Z1877⟩,(R u57 Z3033 57),(R (R Z4539 u102 102) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4651 u112 112) u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z911 u84 84) u86 86),(R (R Z5680 u100 100) u112 112),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u7 Z1984 7),Z7126,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3326⟩,⟨⟨Z267,(R (R Z5224 u86 86) u102 102),Z267,Z267⟩,⟨(R u71 Z1169 71),Z6717,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2202,Z7489,Z2202,Z2202⟩,Z3593⟩,⟨⟨Z457,(R Z5375 u112 112),Z457,Z457⟩,⟨Z1461,Z6815,Z1461,Z1461⟩,⟨(R u127 Z2443 127),Z7675,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3823⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5549,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),Z6919,(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,(R (R (R Z2716 u84 84) u100 100) u114 114),(R Z4328 u102 102)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4695 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5732 u102 102) u112 112) u114 114),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2021 71),Z7211,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3386⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5261 u86 86) u102 102) u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1250 57),Z6743,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2233,Z7510,Z2233,Z2233⟩,Z3651⟩,⟨⟨Z509,(R Z5420 u102 102),Z509,Z509⟩,⟨Z1565,Z6849,Z1565,Z1565⟩,⟨(R u57 Z2518 57),Z7798,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3868⟩,⟨⟨(R u7 Z722 7),(R (R Z5594 u100 100) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1814 u100 100),Z6946,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u127 (R u120 Z2860 120) 127),(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4983,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R (R Z5770 u112 112) u117 117),Z1023,Z1023⟩,⟨(R u57 Z2097 57),Z7300,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3447⟩,⟨⟨(R u7 Z337 7),(R Z5290 u86 86),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6766,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2259,Z7550,Z2259,Z2259⟩,Z3710⟩,⟨⟨(R u76 Z581 76),(R (R Z5457 u102 102) u112 112),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1606,Z6869,Z1606,Z1606⟩,Z2632,(R Z4108 u117 117)⟩,⟨⟨(R Z779 u12 12),(R Z5618 u112 112),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1831,Z6987,Z1831,Z1831⟩,(R u57 Z2945 57),(R Z4480 u100 100)⟩⟩,⟨⟨⟨Z141,(R Z5052 u117 117),Z141,Z141⟩,⟨Z1129,(R Z5821 u112 112),Z1129,Z1129⟩,⟨(R (R Z2157 u46 46) u58 58),Z7404,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3524⟩,⟨⟨(R u71 Z370 71),(R Z5340 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1378,Z6798,Z1378,Z1378⟩,⟨Z2336,Z7607,Z2336,Z2336⟩,Z3775⟩,⟨⟨Z629,(R (R Z5490 u112 112) u117 117),Z629,Z629⟩,⟨(R u65 Z1694 65),Z6893,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2662,(R Z4271 u102 102)⟩,⟨⟨(R u65 Z840 65),(R Z5641 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1897,Z7064,Z1897,Z1897⟩,(R (R Z3095 u28 28) u58 58),(R Z4563 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4658 u112 112) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z915 u86 86) u114 114),(R (R (R Z5689 u100 100) u112 112) u117 117),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨(R u7 Z1992 7),Z7153,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3341⟩,⟨⟨(R Z294 u86 86),(R Z5238 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u71 Z1175 71),Z6723,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2209,Z7495,Z2209,Z2209⟩,Z3606⟩,⟨⟨(R u76 Z469 76),Z5388,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1484,Z6821,Z1484,Z1484⟩,⟨Z2459,Z7713,Z2459,Z2459⟩,Z3833⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5568 u112 112) u117 117),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1763 u102 102) u114 114),Z6925,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,(R (R Z2743 u54 54) u61 61),Z4340⟩⟩,⟨⟨⟨Z35,(R Z4714 u117 117),Z35,Z35⟩,⟨(R u20 Z973 20),(R (R Z5738 u102 102) u114 114),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2035,Z7227,Z2035,Z2035⟩,Z3413⟩,⟨⟨(R u71 Z325 71),(R Z5269 u86 86),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),Z6747,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2240 u123 123),Z7517,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3670⟩,⟨⟨(R Z517 u12 12),(R Z5431 u100 100),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1580,Z6857,Z1580,Z1580⟩,⟨Z2563,Z7804,Z2563,Z2563⟩,Z3915⟩,⟨⟨(R u71 Z736 71),(R Z5600 u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1819,Z6954,Z1819,Z1819⟩,(R u120 (R u118 Z2908 118) 120),Z4440⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4989,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1070 u86 86),(R Z5784 u117 117),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u121 Z2119 121),Z7307,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3469⟩,⟨⟨(R u7 Z341 7),(R (R Z5296 u86 86) u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,Z6774,Z1358,Z1358⟩,⟨(R u76 Z2278 76),Z7557,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3719⟩,⟨⟨(R u92 (R u76 Z588 76) 92),(R Z5466 u112 112),(R u92 (R u76 Z588 76) 92),(R u92 (R u76 Z588 76) 92)⟩,⟨(R u92 Z1638 92),Z6878,(R u92 Z1638 92),(R u92 Z1638 92)⟩,Z2640,(R (R Z4208 u86 86) u100 100)⟩,⟨⟨Z787,Z5623,Z787,Z787⟩,⟨Z1835,Z7019,Z1835,Z1835⟩,(R u121 Z2961 121),(R Z4494 u100 100)⟩⟩,⟨⟨⟨Z194,(R (R Z5197 u86 86) u102 102),Z194,Z194⟩,⟨(R u7 Z1139 7),(R Z5833 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2164,Z7412,Z2164,Z2164⟩,Z3534⟩,⟨⟨(R u1 Z398 1),Z5344,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1393 u123 123),Z6802,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7615,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3782⟩,⟨⟨Z644,Z5501,Z644,Z644⟩,⟨(R u65 Z1701 65),Z6897,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2666,(R Z4291 u114 114)⟩,⟨⟨(R u65 Z849 65),(R (R Z5655 u100 100) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1922 u102 102) u117 117),Z7074,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z4582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4674 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z922 20),(R Z5700 u100 100),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u7 Z1997 7),Z7163,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3355⟩,⟨⟨(R u7 Z302 7),(R (R Z5243 u86 86) u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u20 Z1194 20),Z6732,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2217,Z7499,Z2217,Z2217⟩,Z3611⟩,⟨⟨(R u76 Z479 76),Z5395,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6828,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2463,Z7723,Z2463,Z2463⟩,Z3841⟩,⟨⟨Z705,(R Z5582 u117 117),Z705,Z705⟩,⟨Z1770,Z6931,Z1770,Z1770⟩,Z2838,Z4362⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4933 u86 86) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z980 20),(R Z5754 u112 112),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z2053 u56 56),Z7273,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3424⟩,⟨⟨(R u71 Z329 71),(R Z5275 u86 86),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1288,Z6751,Z1288,Z1288⟩,⟨Z2244,Z7537,Z2244,Z2244⟩,Z3677⟩,⟨⟨(R u76 Z525 76),(R Z5436 u112 112),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u127 Z1589 127),Z6861,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2584 u58 58),Z7814,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z4064⟩,⟨⟨(R u71 Z745 71),(R (R Z5604 u102 102) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1823,Z6964,Z1823,Z1823⟩,(R u120 (R u118 Z2916 118) 120),(R Z4448 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5019,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,(R Z5797 u112 112),Z1077,Z1077⟩,⟨(R u121 Z2126 121),Z7332,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3501⟩,⟨⟨(R u71 Z361 71),(R Z5316 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1364 u28 28),Z6785,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2310,Z7563,Z2310,Z2310⟩,Z3737⟩,⟨⟨(R u76 Z594 76),(R Z5474 u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1659,Z6884,Z1659,Z1659⟩,Z2646,(R (R Z4231 u86 86) u114 114)⟩,⟨⟨(R u76 Z801 76),(R Z5628 u117 117),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1842,Z7029,Z1842,Z1842⟩,(R u57 Z3020 57),(R Z4506 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5206 u86 86),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5843 u112 112) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7437,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3568⟩,⟨⟨(R u65 Z424 65),(R Z5348 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u92 (R u76 Z1426 76) 92),Z6806,(R u92 (R u76 Z1426 76) 92),(R u92 (R u76 Z1426 76) 92)⟩,⟨Z2402,Z7625,Z2402,Z2402⟩,Z3789⟩,⟨⟨Z651,(R Z5514 u112 112),Z651,Z651⟩,⟨Z1715,Z6903,Z1715,Z1715⟩,Z2674,Z4305⟩,⟨⟨(R u65 Z856 65),(R (R Z5661 u100 100) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1931,Z7082,Z1931,Z1931⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127),Z4602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4642,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z877 20),(R (R Z5673 u100 100) u112 112),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7105,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3319⟩,⟨⟨Z247,(R (R Z5215 u86 86) u112 112),Z247,Z247⟩,⟨(R u71 Z1163 71),(R Z5864 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2194,Z7470,Z2194,Z2194⟩,Z3579⟩,⟨⟨Z436,(R (R Z5367 u102 102) u114 114),Z436,Z436⟩,⟨(R u92 (R u76 Z1439 76) 92),Z6812,(R u92 (R u76 Z1439 76) 92),(R u92 (R u76 Z1439 76) 92)⟩,⟨(R u127 Z2439 127),Z7641,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3809⟩,⟨⟨Z663,Z5543,Z663,Z663⟩,⟨Z1729,Z6912,Z1729,Z1729⟩,(R u20 Z2682 20),Z4318⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4685 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z958,(R (R Z5718 u102 102) u112 112),Z958,Z958⟩,⟨(R u71 Z2016 71),Z7202,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3382⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5252 u86 86) u100 100) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1239 57),Z6739,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2226,Z7507,Z2226,Z2226⟩,Z3645⟩,⟨⟨Z491,(R Z5406 u114 114),Z491,Z491⟩,⟨Z1553,Z6835,Z1553,Z1553⟩,⟨Z2507,Z7777,Z2507,Z2507⟩,Z3863⟩,⟨⟨(R u7 Z716 7),(R (R Z5591 u100 100) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1791,Z6939,Z1791,Z1791⟩,(R u127 (R u120 Z2856 120) 127),(R Z4399 u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4953,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u20 Z992 20) u28 28),Z5766,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u57 Z2086 57),Z7295,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3443⟩,⟨⟨Z334,(R (R Z5285 u86 86) u112 112),Z334,Z334⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6760,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2253,Z7544,Z2253,Z2253⟩,Z3696⟩,⟨⟨(R u92 (R u76 Z578 76) 92),(R (R Z5447 u100 100) u112 112),(R u92 (R u76 Z578 76) 92),(R u92 (R u76 Z578 76) 92)⟩,⟨(R u127 Z1597 127),Z6866,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2619,Z7829,Z2619,Z2619⟩,(R Z4096 u112 112)⟩,⟨⟨Z758,(R Z5613 u117 117),Z758,Z758⟩,⟨Z1828,Z6980,Z1828,Z1828⟩,(R u57 Z2939 57),(R (R Z4469 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5040 u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5812 u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2140,Z7398,Z2140,Z2140⟩,Z3515⟩,⟨⟨(R u71 Z367 71),Z5332,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u92 Z1372 92),Z6793,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7584,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3756⟩,⟨⟨Z621,Z5486,Z621,Z621⟩,⟨(R u1 Z1675 1),Z6889,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2658,Z4256⟩,⟨⟨(R u1 Z823 1),(R Z5636 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1879,Z7060,Z1879,Z1879⟩,(R u57 Z3034 57),(R (R Z4540 u102 102) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4652 u112 112) u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z912 u84 84) u86 86) u114 114),(R Z5685 u100 100),(R (R (R Z912 u84 84) u86 86) u114 114),(R (R (R Z912 u84 84) u86 86) u114 114)⟩,⟨(R u7 Z1986 7),Z7145,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3327⟩,⟨⟨Z268,(R Z5233 u86 86),Z268,Z268⟩,⟨(R u71 Z1171 71),Z6718,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2204,Z7490,Z2204,Z2204⟩,Z3594⟩,⟨⟨Z459,Z5377,Z459,Z459⟩,⟨(R (R Z1469 u30 30) u61 61),Z6816,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u127 Z2444 127),Z7676,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3824⟩,⟨⟨Z680,Z5557,Z680,Z680⟩,⟨(R (R Z1760 u100 100) u102 102),Z6920,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,Z2735,Z4330⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4696 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z968 u84 84),(R (R Z5733 u102 102) u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2022 71),Z7216,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3388⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5262 u86 86) u102 102) u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1268 121),Z6744,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2236 u123 123),Z7514,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3658⟩,⟨⟨Z512,Z5423,Z512,Z512⟩,⟨Z1574,Z6851,Z1574,Z1574⟩,⟨(R u121 Z2547 121),Z7799,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3875⟩,⟨⟨(R u7 Z723 7),(R Z5596 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1815 u100 100),Z6947,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u127 Z2868 127),Z4429⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4984 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,(R Z5772 u112 112),Z1032,Z1032⟩,⟨(R u121 Z2112 121),Z7301,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3451⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5292 u86 86) u112 112) u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1341,Z6767,Z1341,Z1341⟩,⟨(R Z2264 u12 12),Z7552,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3712⟩,⟨⟨(R u92 (R u76 Z582 76) 92),(R (R Z5458 u102 102) u114 114),(R u92 (R u76 Z582 76) 92),(R u92 (R u76 Z582 76) 92)⟩,⟨Z1614,Z6874,Z1614,Z1614⟩,Z2635,Z4116⟩,⟨⟨(R Z780 u12 12),(R Z5619 u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1832,Z6988,Z1832,Z1832⟩,(R u57 Z2946 57),(R (R Z4486 u100 100) u112 112)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5193 u86 86),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1132 7),(R Z5826 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7407,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3527⟩,⟨⟨Z386,(R Z5341 u102 102),Z386,Z386⟩,⟨Z1379,Z6799,Z1379,Z1379⟩,⟨Z2339,Z7608,Z2339,Z2339⟩,Z3776⟩,⟨⟨Z632,(R Z5492 u112 112),Z632,Z632⟩,⟨(R u65 Z1695 65),Z6894,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2663 u123 123),Z4274⟩,⟨⟨(R u65 Z843 65),(R Z5643 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1919 u102 102),Z7069,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u92 Z3117 92),(R Z4564 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4660 u112 112) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z916 u84 84) u86 86) u114 114),(R (R Z5691 u100 100) u112 112),(R (R (R Z916 u84 84) u86 86) u114 114),(R (R (R Z916 u84 84) u86 86) u114 114)⟩,⟨(R u7 Z1993 7),Z7154,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3351⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z5239 u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1182,Z6724,Z1182,Z1182⟩,⟨Z2210,Z7496,Z2210,Z2210⟩,Z3608⟩,⟨⟨(R u76 Z470 76),(R Z5390 u112 112),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1485,Z6822,Z1485,Z1485⟩,⟨(R u64 Z2460 64),Z7714,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3835⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5570 u112 112),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),Z6926,(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,(R (R Z2744 u54 54) u61 61),(R Z4342 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4716 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z974 20),(R (R Z5741 u102 102) u114 114),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2041,Z7241,Z2041,Z2041⟩,Z3415⟩,⟨⟨(R u71 Z326 71),(R (R Z5270 u86 86) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1279 121),Z6748,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2241 u123 123),Z7518,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3671⟩,⟨⟨(R Z518 u12 12),(R Z5432 u102 102),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u127 Z1583 127),Z6858,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2576,Z7808,Z2576,Z2576⟩,(R Z3931 u102 102)⟩,⟨⟨(R u71 Z739 71),(R (R Z5601 u102 102) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1820,Z6955,Z1820,Z1820⟩,(R u120 Z2910 120),(R Z4441 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4995 u100 100) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1072 u86 86) u117 117),(R Z5789 u112 112),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨(R u121 Z2121 121),Z7308,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3471⟩,⟨⟨(R u7 Z342 7),(R (R Z5301 u86 86) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1359,Z6779,Z1359,Z1359⟩,⟨(R u76 Z2284 76),Z7559,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3722⟩,⟨⟨(R u92 (R u76 Z589 76) 92),(R Z5467 u114 114),(R u92 (R u76 Z589 76) 92),(R u92 (R u76 Z589 76) 92)⟩,⟨Z1640,Z6879,Z1640,Z1640⟩,Z2642,(R (R Z4211 u86 86) u102 102)⟩,⟨⟨(R u76 Z795 76),(R Z5625 u112 112),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1836,Z7020,Z1836,Z1836⟩,(R u121 Z2962 121),(R Z4495 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5198 u86 86),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5838 u112 112) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2171,Z7416,Z2171,Z2171⟩,Z3563⟩,⟨⟨(R u65 Z418 65),(R Z5345 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u92 Z1421 92),Z6803,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7616,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3783⟩,⟨⟨Z646,(R Z5504 u117 117),Z646,Z646⟩,⟨(R u65 Z1703 65),Z6898,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2668,(R Z4292 u114 114)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5656 u100 100) u102 102) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1923 u117 117),Z7075,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z4584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4675 u114 114),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z924 20),(R (R Z5703 u100 100) u117 117),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u71 Z2007 71),Z7165,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3359⟩,⟨⟨(R u7 Z304 7),(R Z5245 u86 86),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u120 Z1217 120),Z6733,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2219,Z7500,Z2219,Z2219⟩,Z3613⟩,⟨⟨(R u76 Z480 76),(R (R Z5397 u112 112) u114 114),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6831,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u64 Z2464 64),Z7724,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3854⟩,⟨⟨(R u7 Z707 7),(R (R Z5587 u100 100) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1773,Z6933,Z1773,Z1773⟩,(R Z2848 u56 56),Z4364⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4935 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z982 20),(R Z5755 u114 114),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z2054 u56 56),Z7275,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3425⟩,⟨⟨(R u71 Z330 71),(R Z5277 u86 86),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6753,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2245,Z7539,Z2245,Z2245⟩,Z3679⟩,⟨⟨(R u76 Z526 76),(R Z5437 u114 114),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1591,Z6862,Z1591,Z1591⟩,⟨(R (R Z2585 u54 54) u58 58),Z7823,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z4068⟩,⟨⟨(R u71 Z746 71),(R Z5606 u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1824,Z6965,Z1824,Z1824⟩,(R u120 (R u118 Z2917 118) 120),Z4450⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5029 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R (R Z5798 u112 112) u117 117),Z1079,Z1079⟩,⟨(R u121 Z2128 121),Z7334,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3503⟩,⟨⟨(R u71 Z362 71),Z5319,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1365 u28 28),Z6786,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2313,Z7564,Z2313,Z2313⟩,Z3738⟩,⟨⟨Z599,(R Z5475 u114 114),Z599,Z599⟩,⟨(R u1 Z1663 1),Z6885,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2649,(R (R Z4239 u86 86) u117 117)⟩,⟨⟨(R Z808 u112 112),Z5630,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1844,Z7053,Z1844,Z1844⟩,(R u57 Z3021 57),(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5209 u86 86),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5845 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2186 u122 122),Z7461,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3569⟩,⟨⟨(R u65 Z427 65),Z5350,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u92 Z1427 92),Z6807,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2408,Z7628,Z2408,Z2408⟩,Z3801⟩,⟨⟨Z652,Z5519,Z652,Z652⟩,⟨Z1720,Z6905,Z1720,Z1720⟩,(R u20 Z2675 20),Z4306⟩,⟨⟨Z859,(R Z5663 u100 100),Z859,Z859⟩,⟨Z1937,Z7084,Z1937,Z1937⟩,(R u64 (R u62 Z3276 62) 64),Z4614⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24888 ok24888)
