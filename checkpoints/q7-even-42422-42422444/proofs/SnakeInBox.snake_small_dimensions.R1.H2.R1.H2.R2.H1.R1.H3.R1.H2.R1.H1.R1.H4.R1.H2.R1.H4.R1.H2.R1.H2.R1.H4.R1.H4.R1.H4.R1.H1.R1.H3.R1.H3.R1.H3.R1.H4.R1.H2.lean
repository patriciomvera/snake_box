import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s34833 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424627) (lf 7305766414088694906892) (lf 155653)) (node (lf 8633913991695816810634) (lf 8456503324) (lf 8781650087062056714310) (lf 8633913991695816810634)) (node (lf 121509793800333) (lf 8855473085556978401338) (lf 121509793800333) (lf 121509793800333)) (node (lf 110621361578709332299202606) (lf 1103473179177041956) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1269899) (lf 1053941275965161483) (lf 8191120063133374562326) (lf 1269899)) (node (lf 3959873587) (lf 8486484153190006341676) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 112158642536524) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130791) (lf 138002265882680) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546408279781031942) (lf 963886877550231636) (lf 909817289648832548) (lf 84023517546408279781031942)) (node (lf 9224227823600260169882) (lf 8634040095779488186420) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 105785658223678075989245982) (lf 1026940570264436826) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178773) (lf 7453160220494521352200) (lf 3178773) (lf 3178773))) (node (node (lf 125905692565667) (lf 1080992560946429963) (lf 882798990016839722) (lf 125905692565667)) (node (lf 98531217821735768159698950) (lf 8855401025763917086774) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076843046387410583718) (lf 1130514566271811592) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227975) (lf 7969885227341442498568) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597575) (lf 102263641554972) (lf 7453160227091591118868) (lf 1597575)) (node (lf 103915728511141) (lf 7896017206044386557996) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972615) (lf 1035944469373550664) (lf 14966972615) (lf 14966972615)) (node (lf 16175194349) (lf 1130496976098770982) (lf 16175194349) (lf 16175194349))) (node (node (lf 253969) (lf 100062001020939) (lf 8191093043734633545754) (lf 253969)) (node (lf 11363446580124630417428) (lf 1053936879261270060) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 9076798002144061472918) (lf 963886876946251860) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905574121688) (lf 1103490773510832196) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 118757323341960) (lf 117657073090646) (lf 8781695104366632828964) (lf 118757323341960)) (node (lf 105015844192430) (lf 98964503003188) (lf 105015844192430) (lf 105015844192430)) (node (lf 15369789635) (lf 1080990361923141728) (lf 15369789635) (lf 15369789635)) (node (lf 3440925) (lf 7969732104954111623176) (lf 3440925) (lf 3440925))) (node (node (lf 88859811120685952352403462) (lf 1026915279751708700) (lf 1044931877552980016) (lf 88859811120685952352403462)) (node (lf 48933166948361) (lf 8486529194683838267446) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121032805) (lf 1103486371706159116) (lf 8121032805) (lf 8121032805)) (node (lf 3490125) (lf 7010429357724455305228) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483200005) (lf 8455946251) (lf 855765297222058004) (lf 2483200005)) (node (lf 7449485359) (lf 8855256905078282829868) (lf 7449485359) (lf 7449485359)) (node (lf 14698602707) (lf 128649974775880) (lf 14698602707) (lf 14698602707)) (node (lf 1666396739890462770) (lf 1130500274902138922) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1812111379) (lf 1026922978950807610) (lf 972862187813404698) (lf 1812111379)) (node (lf 105015642841239) (lf 837768493180338228) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564384981) (lf 1053958869493825620) (lf 14564384981) (lf 14564384981)) (node (lf 8523604031) (lf 1130525565817438282) (lf 8523604031) (lf 8523604031))) (node (node (lf 981886983751221386) (lf 119856096591962) (lf 855775192826708006) (lf 981886983751221386)) (node (lf 15235342531) (lf 837769592691966006) (lf 15235342531) (lf 15235342531)) (node (lf 128108474425509) (lf 1117018060370149476) (lf 128108474425509) (lf 128108474425509)) (node (lf 3375405) (lf 7010528434717234380808) (lf 3375405) (lf 3375405))) (node (node (lf 7046897703) (lf 1053942375476805660) (lf 972885277557686328) (lf 7046897703)) (node (lf 99740291233317385788735498) (lf 102263037689914) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630363545429098570) (lf 1103489670777962516) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3359067) (lf 693631312187310092) (lf 3359067) (lf 3359067)))) (node (node (node (lf 319495) (lf 1116987274916986924) (lf 693636809745448982) (lf 319495)) (node (lf 16040583343) (lf 8412634126500250615852) (lf 16040583343) (lf 16040583343)) (node (lf 121510330785941) (lf 1117024657037197384) (lf 121510330785941) (lf 121510330785941)) (node (lf 9224480056518695862450) (lf 1130507971886301232) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10182836931262867980292) (lf 128649974579211) (lf 8191102056431446442020) (lf 10182836931262867980292)) (node (lf 34638576050203) (lf 8412634130898297126964) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410684874907) (lf 117656200675414) (lf 120410684874907) (lf 120410684874907)) (node (lf 3449251) (lf 630578718380752904) (lf 3449251) (lf 3449251))) (node (node (lf 11476967587) (lf 9060728928) (lf 8191237165519779430438) (lf 11476967587)) (node (lf 125908377247941) (lf 9150503894947532996662) (lf 125908377247941) (lf 125908377247941)) (node (lf 108203214782563847118798886) (lf 1103472077786349576) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359035) (lf 909801896486043656) (lf 3359035) (lf 3359035))) (node (node (lf 58827831877675) (lf 112158642372636) (lf 1071978764487606328) (lf 58827831877675)) (node (lf 42336231399437) (lf 981886979791339578) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177957) (lf 1103503964563554326) (lf 16175177957) (lf 16175177957)) (node (lf 3359079) (lf 7969759128750899150860) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 286739) (lf 3408249) (lf 8191237151226128269324) (lf 286739)) (node (lf 26941055131685) (lf 1080990361923141660) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 1053944575842664506) (lf 6375989323) (lf 6375989323)) (node (lf 132507192058063) (lf 1130500274499485732) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 24740152582149) (lf 1116991672695062580) (lf 8781442895090918227990) (lf 24740152582149)) (node (lf 12148170899) (lf 1026915279752134700) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 1026932873683042380) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781943) (lf 134705744511032) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782145171) (lf 116557293027412) (lf 1071946878650089508) (lf 118209782145171)) (node (lf 1548469) (lf 981883681256456244) (lf 1548469) (lf 1548469)) (node (lf 14967029966) (lf 8855491117547673960538) (lf 14967029966) (lf 14967029966)) (node (lf 3162391) (lf 693629113164054536) (lf 3162391) (lf 3162391))) (node (node (lf 125905692565637) (lf 128651317035019) (lf 999892582073303082) (lf 125905692565637)) (node (lf 963883583311200390) (lf 8412697182392592056374) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129454243941) (lf 1130531058946473992) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408201) (lf 8560199052099731406856) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1335443) (lf 117656804573212) (lf 738671706507608084) (lf 1335443)) (node (lf 103915460010125) (lf 8486313016404165951532) (lf 103915460010125) (lf 103915460010125)) (node (lf 1687756) (lf 116556688949320) (lf 1687756) (lf 1687756)) (node (lf 16175194289) (lf 137999849816102) (lf 16175194289) (lf 16175194289))) (node (node (lf 81605370723245044590002182) (lf 1053942377423388726) (lf 7305658335394219212826) (lf 81605370723245044590002182)) (node (lf 1098981675319574692) (lf 6863008549512073887796) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 48934106603593) (lf 1035944469373648980) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056429) (lf 1130525565414785092) (lf 2056429) (lf 2056429))) (node (node (lf 50029725442067) (lf 1117010364392734806) (lf 7453250308979743342630) (lf 50029725442067)) (node (lf 1548465) (lf 8855473082258443518004) (lf 1548465) (lf 1548465)) (node (lf 15504007331) (lf 1117021358502264928) (lf 15504007331) (lf 15504007331)) (node (lf 3227943) (lf 6494001586253917896712) (lf 3227943) (lf 3227943))) (node (node (lf 1035923583015338118) (lf 98960878764060) (lf 7969885249331675054128) (lf 1035923583015338118)) (node (lf 12101532526851584983048) (lf 1035927978309894198) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 8121032777) (lf 1130525561656688652) (lf 8121032777) (lf 8121032777)) (node (lf 3424597) (lf 7969660049559096819724) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074084997) (lf 94567328710700) (lf 972858889278521364) (lf 11074084997)) (node (lf 4228243495) (lf 837764095133827116) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 1035953265466703944) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 1130511270018580522) (lf 2007251) (lf 2007251))) (node (node (lf 12013707411) (lf 1080966174479351866) (lf 7453340374375221149722) (lf 12013707411)) (node (lf 855784546461073558) (lf 837768495193604148) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1794139) (lf 981902372954128470) (lf 1794139) (lf 1794139)) (node (lf 1040481) (lf 1130525566756962392) (lf 1040481) (lf 1040481))) (node (node (lf 1279038238836817932) (lf 126452897726560) (lf 972868784883171366) (lf 1279038238836817932)) (node (lf 1613893) (lf 9150422830154240180278) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 1080990362862747750) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522861) (lf 8560054936911655288840) (lf 3522861) (lf 3522861))) (node (node (lf 7046832165) (lf 102259413696540) (lf 909835981346619448) (lf 7046832165)) (node (lf 120410282221763) (lf 918836587021303866) (lf 120410282221763) (lf 120410282221763)) (node (lf 13355938164155175485482) (lf 1130531059751780372) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3490139) (lf 6272631652368769122316) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1368199) (lf 837768496066019380) (lf 738672806019235862) (lf 1368199)) (node (lf 7583703085) (lf 954857685445673004) (lf 7583703085) (lf 7583703085)) (node (lf 119311307415701) (lf 8486457149184428113996) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007221) (lf 1130512369932877872) (lf 2007221) (lf 2007221))) (node (node (lf 14295408787) (lf 136348770959432) (lf 7969759141945038684196) (lf 14295408787)) (node (lf 105016045559963) (lf 7896161325630509187124) (lf 105016045559963) (lf 105016045559963)) (node (lf 9224362949183415074970) (lf 8855473100950141190230) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260681) (lf 6051198663690790535176) (lf 3260681) (lf 3260681))) (node (node (lf 12013854883) (lf 1035953267949748324) (lf 8191246172719034187814) (lf 12013854883)) (node (lf 1026937276964839618) (lf 954863183003811894) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 128108608643239) (lf 1103475376321282056) (lf 128108608643239) (lf 128108608643239)) (node (lf 3522875) (lf 1071931485487300616) (lf 3522875) (lf 3522875))) (node (node (lf 90068884478223274941366282) (lf 117654187327516) (lf 8191264200311683235902) (lf 90068884478223274941366282)) (node (lf 182524098150412) (lf 981886981804605498) (lf 182524098150412) (lf 182524098150412)) (node (lf 15906676909) (lf 1130493676758532122) (lf 15906676909) (lf 15906676909)) (node (lf 3359083) (lf 7453277316283856453644) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 8560199054298754662412) (lf 1106053)) (node (lf 1351106279510458404) (lf 1117024657037197340) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449862223) (lf 1035940071326974024) (lf 7449862223) (lf 7449862223)) (node (lf 1080995317913796814) (lf 1103489671851704356) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 81000833945388945089052676) (lf 98965375664180) (lf 1071939182068695062) (lf 81000833945388945089052676)) (node (lf 12550824099) (lf 1116987273641721900) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 1080976069211586636) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121032793) (lf 1130511271360757822) (lf 8121032793) (lf 8121032793))) (node (node (lf 14563860629) (lf 1117009264881107028) (lf 7305793448880598712356) (lf 14563860629)) (node (lf 69823216705591) (lf 8855419039062914973748) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859683) (lf 1080983765792981082) (lf 1859683) (lf 1859683)) (node (lf 3293463) (lf 8559982879317617229832) (lf 3293463) (lf 3293463))) (node (node (lf 1026915284114751620) (lf 131949851967499) (lf 8191327239711350259754) (lf 1026915284114751620)) (node (lf 8486466157489704943750) (lf 9150566945342316298294) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243913) (lf 1103464381473275916) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162443) (lf 8781695088973470040072) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1089541) (lf 6442680331) (lf 7453232284685629177876) (lf 1089541)) (node (lf 8707655931444491223180) (lf 810742499382820908) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 1117010363385823304) (lf 1728595) (lf 1728595)) (node (lf 16175145137) (lf 1103490771497566246) (lf 16175145137) (lf 16175145137))) (node (node (lf 1695879) (lf 100064618856502) (lf 8560036932408750424090) (lf 1695879)) (node (lf 1499191) (lf 8043600170231632674868) (lf 1499191) (lf 1499191)) (node (lf 66526426882121) (lf 116556689047636) (lf 66526426882121) (lf 66526426882121)) (node (lf 2007261) (lf 1130514570432561222) (lf 2007261) (lf 2007261))) (node (node (lf 85232590831888008332066826) (lf 119853210615819) (lf 792724797640802342) (lf 85232590831888008332066826)) (node (lf 5033730115) (lf 1053941277307781172) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 136347898544224) (lf 1876069) (lf 1876069)) (node (lf 3457321) (lf 7305658325498614562824) (lf 3457321) (lf 3457321))) (node (node (lf 3288653861) (lf 1035926877187244060) (lf 891817184522125368) (lf 3288653861)) (node (lf 1663051) (lf 1080963974583681078) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 1103472078591655956) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359063) (lf 6124994649384040972300) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221601413) (lf 981879286095626284) (lf 7231979442191768993812) (lf 13221601413)) (node (lf 11879702695) (lf 918828887084433452) (lf 11879702695) (lf 11879702695)) (node (lf 1531272257522516036) (lf 125352782102600) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023635) (lf 1103500667370799146) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 102263037575179) (lf 8560262112390119358490) (lf 14161207443)) (node (lf 1107989974220062870) (lf 98962489540660) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1558297154224275482) (lf 8855419057754612645974) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162371) (lf 1103509466953613406) (lf 3162371) (lf 3162371))) (node (node (lf 4228112407) (lf 128652189450336) (lf 7305766428382346068006) (lf 4228112407)) (node (lf 55531042086981) (lf 981884780365283382) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074083391570215076) (lf 1117021358905032810) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424565) (lf 7453277314084833198088) (lf 3424565) (lf 3424565))) (node (node (lf 3825606665) (lf 1080966172666970140) (lf 1071965570347876408) (lf 3825606665)) (node (lf 129207314800843) (lf 8634031091878768312378) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224444023324234498218) (lf 1130500273559961622) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3408225) (lf 7969732107153134878732) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9740205138888510980100) (lf 963869285364187188) (lf 747680005273993238) (lf 9740205138888510980100)) (node (lf 132503030849709) (lf 954857687458938924) (lf 132503030849709) (lf 132503030849709)) (node (lf 9002984002601856041108) (lf 954875279644983372) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147479) (lf 1130525564072607792) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295670933) (lf 112156629106699) (lf 7305703376888051138596) (lf 14295670933)) (node (lf 105015911276715) (lf 8486457135990288580660) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832804045) (lf 1080981566769725526) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 666607515399782408) (lf 3244301) (lf 3244301))) (node (node (lf 1351717) (lf 1117018061242564708) (lf 8781559997477323096102) (lf 1351717)) (node (lf 8412670172895966150788) (lf 8855392018564662329398) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805324288167) (lf 134699301666824) (lf 135805324288167) (lf 135805324288167)) (node (lf 3309887) (lf 8560145008904202862600) (lf 3309887) (lf 3309887))) (node (node (lf 129204361732267) (lf 117656200593436) (lf 8560199085085080240196) (lf 129204361732267)) (node (lf 13758980237) (lf 1080966172667281466) (lf 13758980237) (lf 13758980237)) (node (lf 62129856929895) (lf 137999044509722) (lf 62129856929895) (lf 62129856929895)) (node (lf 3506539) (lf 882782497342423052) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 6272568606372032331796) (lf 1597573)) (node (lf 97318390292621) (lf 6862999537914772619308) (lf 97318390292621) (lf 97318390292621)) (node (lf 1958095) (lf 112158642372680) (lf 1958095) (lf 1958095)) (node (lf 1080995317645164718) (lf 1103500666968145956) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 94567463469188) (lf 954863185889493046) (lf 8191237156723686408214) (lf 94567463469188)) (node (lf 31339638579221) (lf 9150611975841031946284) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061571270) (lf 8412679184486756958292) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1121531563521933528) (lf 1130522266477199422) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1220745) (lf 116557561708628) (lf 8560181053094384680996) (lf 1220745)) (node (lf 96114251522628260181950494) (lf 1035926877187604532) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6913024067) (lf 1080989262411497568) (lf 6913024067) (lf 6913024067)) (node (lf 3244315) (lf 738665109437841416) (lf 3244315) (lf 3244315))) (node (node (lf 1368103) (lf 136348771008632) (lf 891809487940681776) (lf 1368103)) (node (lf 57730333745223) (lf 1053942375477149750) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274569) (lf 1130494775330652172) (lf 7047274569) (lf 7047274569)) (node (lf 3375437) (lf 6124985642184786214924) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630585349) (lf 131948911755275) (lf 7969759133148945661972) (lf 4630585349)) (node (lf 1433647) (lf 819749696624312364) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 1053962166686400584) (lf 14430150867) (lf 14430150867)) (node (lf 974899) (lf 1130525563401519142) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 954865384912748602) (lf 855768595756941338) (lf 3288473613)) (node (lf 34638307680279) (lf 8855256909476329340980) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526963769417) (lf 8634112170965712289876) (lf 66526963769417) (lf 66526963769417)) (node (lf 1810621) (lf 1103509465343000646) (lf 1810621) (lf 1810621))) (node (node (lf 102264984453258) (lf 1053962168901124186) (lf 7969786164642314584102) (lf 102264984453258)) (node (lf 14161584323) (lf 837769591081353270) (lf 14161584323) (lf 14161584323)) (node (lf 13134550210374361710628) (lf 1035953267077333092) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3244331) (lf 8560036922513145774088) (lf 3244331) (lf 3244331))) (node (node (lf 3825606695) (lf 963870381587218460) (lf 1044939574134423608) (lf 3825606695)) (node (lf 58829979607107) (lf 981886979388538938) (lf 58829979607107) (lf 58829979607107)) (node (lf 136355549880550) (lf 1130500273425743892) (lf 136355549880550) (lf 136355549880550)) (node (lf 3490135) (lf 8191029985643268849676) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7231862348606289805445) (lf 1035922481624170540) (lf 8191210134026410508308) (lf 7231862348606289805445)) (node (lf 12819226795) (lf 1035922479140896812) (lf 12819226795) (lf 12819226795)) (node (lf 121510599237843) (lf 126452293746760) (lf 121510599237843) (lf 121510599237843)) (node (lf 2056371) (lf 1130531061228175402) (lf 2056371) (lf 2056371))) (node (node (lf 1220629) (lf 6443040779) (lf 7231871364596804927524) (lf 1220629)) (node (lf 8120639543) (lf 98964502806580) (lf 8120639543) (lf 8120639543)) (node (lf 122610379350171) (lf 1035945568885276758) (lf 122610379350171) (lf 122610379350171)) (node (lf 3252619) (lf 1130534363923857512) (lf 3252619) (lf 3252619))) (node (node (lf 2617548835) (lf 136347495694343) (lf 8560145025396877279270) (lf 2617548835)) (node (lf 97926681115943859833552900) (lf 1116992771199664182) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 61029942616103) (lf 1130484879457419272) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359031) (lf 8781442887394336833544) (lf 3359031) (lf 3359031))) (node (node (lf 10920940896786848202788) (lf 131948912115740) (lf 999917870841004088) (lf 10920940896786848202788)) (node (lf 8634058124478226456714) (lf 963872581281824826) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16175177963) (lf 1103489670912180246) (lf 16175177963) (lf 16175177963)) (node (lf 3424613) (lf 7453232280287582666764) (lf 3424613) (lf 3424613)))) (node (node (node (lf 221195) (lf 1026919677798285323) (lf 8191102048734865047574) (lf 221195)) (node (lf 1466419) (lf 8634040091381441675308) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 1035940071327137868) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800631) (lf 138001460478008) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256632915856606773254) (lf 1080976068271767563) (lf 8560081973902582349860) (lf 10256632915856606773254)) (node (lf 9224227824150620029098) (lf 8043744285419708792884) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825498701915) (lf 1053962166686449754) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244303) (lf 6124994647185017716744) (lf 3244303) (lf 3244303))) (node (node (lf 6778363941) (lf 1117019160754192486) (lf 792726996664057898) (lf 6778363941)) (node (lf 56630151012419) (lf 963870382258569270) (lf 56630151012419) (lf 56630151012419)) (node (lf 135805189808295) (lf 1103489669972656136) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195205) (lf 7969876220142187741192) (lf 3195205) (lf 3195205))) (node (node (lf 129205167055019) (lf 126450683084828) (lf 8560199086184591867974) (lf 129205167055019)) (node (lf 14832738501) (lf 8855464078357723643962) (lf 14832738501) (lf 14832738501)) (node (lf 61030076833839) (lf 1130514567479771162) (lf 61030076833839) (lf 61030076833839)) (node (lf 3342703) (lf 999876089398886412) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 548869) (lf 3506547) (lf 7453340366678639755276) (lf 548869)) (node (lf 8633913990596238000266) (lf 1035953265466703900) (lf 8560262138778398425162) (lf 8633913990596238000266)) (node (lf 8707854107422429315212) (lf 9150620990736868098106) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192090855) (lf 1130494776941264932) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1400971) (lf 1053941278180196404) (lf 792716001547780118) (lf 1400971)) (node (lf 12282405043) (lf 8634058105779951190060) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151174) (lf 8486529206778466173004) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130775) (lf 134704670638136) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159251) (lf 963886874261880843) (lf 972867685371543588) (lf 12282159251)) (node (lf 1548475) (lf 8855401024664405458996) (lf 1548475) (lf 1548475)) (node (lf 122610177982670) (lf 8634112174264247173210) (lf 122610177982670) (lf 122610177982670)) (node (lf 3195157) (lf 8191029983444245594120) (lf 3195157) (lf 3195157))) (node (node (lf 125906229436579) (lf 1080992562758418538) (lf 891806189405798442) (lf 125906229436579)) (node (lf 127007486173379) (lf 9150548930943806783542) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076870068535266164902) (lf 1130522262853320712) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260743) (lf 8191246156226359771144) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1204363) (lf 102263909990428) (lf 7453178241490100633620) (lf 1204363)) (node (lf 97318390243469) (lf 8043591158634331406380) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 1053958868151468104) (lf 16040714439) (lf 16040714439)) (node (lf 132507192107185) (lf 1103478676869480486) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 385041) (lf 100064887046198) (lf 747682204297248794) (lf 385041)) (node (lf 1387137825643986964) (lf 9150666019036560490540) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798001593970114710) (lf 981901273442500692) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056427) (lf 1130512371275055172) (lf 2056427) (lf 2056427))) (node (node (lf 1269787) (lf 1035945571099918422) (lf 6494019617145101828134) (lf 1269787)) (node (lf 12819341489) (lf 8486529193584326639668) (lf 12819341489) (lf 12819341489)) (node (lf 15369789603) (lf 1117019159478976608) (lf 15369789603) (lf 15369789603)) (node (lf 3473693) (lf 8191093033839028895752) (lf 3473693) (lf 3473693))) (node (node (lf 127005875298467) (lf 1053936877918584860) (lf 1071953475719856176) (lf 127005875298467)) (node (lf 57729259970569) (lf 8855464076158700388406) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258185) (lf 1130507969470382092) (lf 7047258185) (lf 7047258185)) (node (lf 3539277) (lf 7231790286609372577804) (lf 3539277) (lf 3539277)))) (node (node (node (lf 4630683653) (lf 9329164316) (lf 882786895388934164) (lf 4630683653)) (node (lf 3154468903) (lf 9150404810258172526636) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 131948912312392) (lf 14430134467) (lf 14430134467)) (node (lf 2023669) (lf 138000118251562) (lf 2023669) (lf 2023669))) (node (node (lf 1812127763) (lf 1035930178205564986) (lf 999883785980280858) (lf 1812127763)) (node (lf 100617327796375) (lf 8633913994989921583156) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885015) (lf 9150666041026793046100) (lf 16711885015) (lf 16711885015)) (node (lf 69826438225983) (lf 1130531063375659082) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 15944730714125) (lf 125353386082400) (lf 882796790993584166) (lf 15944730714125)) (node (lf 14161633475) (lf 8486340043499488362550) (lf 14161633475) (lf 14161633475)) (node (lf 125909316706469) (lf 9150639029324633423974) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440941) (lf 7231889363602151653384) (lf 3440941) (lf 3440941))) (node (node (lf 7046750217) (lf 1080963973643681820) (lf 999906875724562488) (lf 7046750217)) (node (lf 113813212455107) (lf 7822338323837052616762) (lf 113813212455107) (lf 113813212455107)) (node (lf 1630363545429098538) (lf 1103490770289606676) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3391835) (lf 7305604284502109274124) (lf 3391835) (lf 3391835)))) (node (node (node (lf 581639) (lf 94566456066059) (lf 7010456384819777716246) (lf 581639)) (node (lf 8781505959783715651750) (lf 8486421102795223040044) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 117112149942421) (lf 131949851967560) (lf 117112149942421) (lf 117112149942421)) (node (lf 2040053) (lf 1103489672657010736) (lf 2040053) (lf 2040053))) (node (node (lf 10182981046450943836164) (lf 128652189450312) (lf 8560036937906308562980) (lf 10182981046450943836164)) (node (lf 1414164371814629418) (lf 8486421107193269551156) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9224371956933029675210) (lf 8486529212276024311894) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178761) (lf 7453115184498247565320) (lf 3178761) (lf 3178761))) (node (node (lf 12013838499) (lf 8456503307) (lf 8560172046994641551398) (lf 12013838499)) (node (lf 117111747289221) (lf 918834387998048310) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214755541699262988326) (lf 1130493675550572552) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3440955) (lf 972852292208754696) (lf 3440955) (lf 3440955))) (node (node (lf 58827831894059) (lf 116554675683356) (lf 1071984262045827128) (lf 58827831894059)) (node (lf 182524098199620) (lf 8486484160886587736122) (lf 182524098199620) (lf 182524098199620)) (node (lf 16175177933) (lf 1130525562327777302) (lf 16175177933) (lf 16175177933)) (node (lf 3408231) (lf 8191120057635816423436) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548883) (lf 3424633) (lf 7453376395475658784780) (lf 548883)) (node (lf 26941055131661) (lf 126452293746716) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 9150666026733141884986) (lf 7449731147) (lf 7449731147)) (node (lf 132507192058031) (lf 134701180715044) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 42334217707533) (lf 1116991672963498036) (lf 909809593067438102) (lf 42334217707533)) (node (lf 12550856883) (lf 1035922479141093420) (lf 12550856883) (lf 12550856883)) (node (lf 122610110881991) (lf 9150639015030982262860) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577650871) (lf 138004279394360) (lf 16577650871) (lf 16577650871))) (node (node (lf 963870385950048390) (lf 116557561462868) (lf 7231979450987862016036) (lf 963870385950048390)) (node (lf 1548461) (lf 8412697181293080428596) (lf 1548461) (lf 1548461)) (node (lf 122610177982670) (lf 9150639022727563657306) (lf 122610177982670) (lf 122610177982670)) (node (lf 3211543) (lf 7305604282303086018568) (lf 3211543) (lf 3211543))) (node (node (lf 125906229436549) (lf 128652189614186) (lf 1044928579018096682) (lf 125906229436549)) (node (lf 1035941177349128326) (lf 8486484158687564480566) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500755045) (lf 1130534357481406472) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424585) (lf 8191327221019652587528) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1597587) (lf 117653515763723) (lf 8191093040436098662420) (lf 1597587)) (node (lf 130303739076749) (lf 8633886968994110799916) (lf 130303739076749) (lf 130303739076749)) (node (lf 16107815116) (lf 981902372551442504) (lf 16107815116) (lf 16107815116)) (node (lf 16175177961) (lf 1130507971215212582) (lf 16175177961) (lf 16175177961))) (node (node (lf 1433739) (lf 1053942377691824182) (lf 7453232287984164061210) (lf 1433739)) (node (lf 1098981675319574676) (lf 819754093060210740) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 66526426882133) (lf 1053958868151566420) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056413) (lf 1103509465208782916) (lf 2056413) (lf 2056413))) (node (node (lf 50031738724379) (lf 1117010364661170262) (lf 8191120071929467584550) (lf 50031738724379)) (node (lf 12752224432) (lf 9150620987438333214772) (lf 12752224432) (lf 12752224432)) (node (lf 15772442819) (lf 128651317035104) (lf 15772442819) (lf 15772442819)) (node (lf 3260711) (lf 747672308692598792) (lf 3260711) (lf 3260711))) (node (node (lf 1035927981061849222) (lf 918833285130780700) (lf 8191327243009885143088) (lf 1035927981061849222)) (node (lf 99135754527523827993837576) (lf 9150639002936354357302) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 132506789404901) (lf 1103509461450686476) (lf 132506789404901) (lf 132506789404901)) (node (lf 3473749) (lf 8191020978444014092300) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221568645) (lf 918828887084204043) (lf 999880487445397524) (lf 13221568645)) (node (lf 7449468967) (lf 8412553061706957799468) (lf 7449468967) (lf 7449468967)) (node (lf 8043744303020015894674) (lf 1053967664244621384) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007219) (lf 1103490771766001706) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 1116994971229945914) (lf 7969849208440028119066) (lf 14161191059)) (node (lf 1107989974220161190) (lf 918833285130944564) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 52232909840411) (lf 8412697199984778100822) (lf 52232909840411) (lf 52232909840411)) (node (lf 991345) (lf 1103509466550960216) (lf 991345) (lf 991345))) (node (node (lf 2080595991) (lf 126450683084811) (lf 999890383050047526) (lf 2080595991)) (node (lf 46734412161093) (lf 837769594705231926) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074085041039229124) (lf 1117019159881777254) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309873) (lf 792708304966385672) (lf 3309873) (lf 3309873))) (node (node (lf 3825508361) (lf 918836583665713180) (lf 972886377069330488) (lf 3825508361)) (node (lf 129206375243971) (lf 7896161328929044070458) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411765419) (lf 1130488178931875862) (lf 131407411765419) (lf 131407411765419)) (node (lf 3539291) (lf 738667308461096972) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1630343) (lf 98960878764043) (lf 7231862349700968775702) (lf 1630343)) (node (lf 7583703057) (lf 8412670155297269645356) (lf 7583703057) (lf 7583703057)) (node (lf 121510330671253) (lf 8634031101774372962380) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 1130514568956166192) (lf 2023543) (lf 2023543))) (node (node (lf 117110136283283) (lf 9060728904) (lf 8560054952304818077732) (lf 117110136283283)) (node (lf 103916399648939) (lf 8043735278220454035508) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956382669815962) (lf 1035945570495938646) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326217) (lf 6124985639985762959368) (lf 3326217) (lf 3326217))) (node (node (lf 15235080355) (lf 1053967664244621323) (lf 8560181054193896308774) (lf 15235080355)) (node (lf 954875284410613892) (lf 8412670160794827784246) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805726957799) (lf 1130496974085505032) (lf 135805726957799) (lf 135805726957799)) (node (lf 3162431) (lf 7231979435594699227144) (lf 3162431) (lf 3162431))) (node (node (lf 90068884532267570048622602) (lf 1026938369496236060) (lf 8781650082664010203198) (lf 90068884532267570048622602)) (node (lf 13758980293) (lf 1026922976333529146) (lf 13758980293) (lf 13758980293)) (node (lf 15906480301) (lf 1130494776270176282) (lf 15906480301) (lf 15906480301)) (node (lf 3391851) (lf 7969786150348663422988) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 8781559983183671934988) (lf 1138821)) (node (lf 1351106279510458380) (lf 131949851967516) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1695947) (lf 1053954470104891464) (lf 1695947) (lf 1695947)) (node (lf 1080995317913796782) (lf 1103490771363348516) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 81000834017446539126980612) (lf 837769590141796359) (lf 7453340372176197894166) (lf 81000834017446539126980612)) (node (lf 12550824083) (lf 94566456492076) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631447) (lf 1117004866230616140) (lf 122609976631447) (lf 122609976631447)) (node (lf 8120901689) (lf 1130512370872401982) (lf 8120901689) (lf 8120901689))) (node (node (lf 1237129) (lf 1117009265149542484) (lf 8191237164420267802660) (lf 1237129)) (node (lf 11732412989545260630046) (lf 9150566944242804670516) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6913040483) (lf 1117012562812010586) (lf 6913040483) (lf 6913040483)) (node (lf 3326231) (lf 6125057697579801018376) (lf 3326231) (lf 3326231))) (node (node (lf 1026919682161262724) (lf 131950724497520) (lf 8560289142783976652842) (lf 1026919682161262724)) (node (lf 48933166964805) (lf 981884782781349942) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584161895) (lf 1130488178260787212) (lf 7584161895) (lf 7584161895)) (node (lf 3195211) (lf 5534689831825006821388) (lf 3195211) (lf 3195211)))) (node (node (node (lf 872488965) (lf 9328918556) (lf 8191102047635353419796) (lf 872488965)) (node (lf 8707709976289488486540) (lf 819749695013699628) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839167571) (lf 117656200593480) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919587504) (lf 1130512369261789222) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1695919) (lf 100064887291958) (lf 765696602806763546) (lf 1695919)) (node (lf 34638441930791) (lf 819754094670823476) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287332425) (lf 8486529211176512684116) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007229) (lf 1103500669249847366) (lf 2007229) (lf 2007229))) (node (node (lf 85232590957989897477251082) (lf 119856096346202) (lf 7231916401692590342182) (lf 85232590957989897477251082)) (node (lf 5033746499) (lf 9150666023434607001652) (lf 5033746499) (lf 5033746499)) (node (lf 57731139018789) (lf 8634112179761805312100) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522857) (lf 7453232278088559411208) (lf 3522857) (lf 3522857))) (node (node (lf 3825524773) (lf 1116991671687872540) (lf 909831583300042808) (lf 3825524773)) (node (lf 50032947060803) (lf 1116992771602710582) (lf 50032947060803) (lf 50032947060803)) (node (lf 1117024664621465828) (lf 1103473178103300116) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408215) (lf 6272568601973985820684) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11074183301) (lf 94567328907308) (lf 7305766418486741418004) (lf 11074183301)) (node (lf 12819243183) (lf 954857684640268332) (lf 12819243183) (lf 12819243183)) (node (lf 1531272257522515988) (lf 1053968763756265544) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023603) (lf 1130522265135022122) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 102263910547514) (lf 6494001601647080685604) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 1026919677798449204) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558295504352788506) (lf 9150566962934502342742) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195139) (lf 1130531064717836382) (lf 3195139) (lf 3195139))) (node (node (lf 6375596055) (lf 131950455947360) (lf 7453340380972290916390) (lf 6375596055)) (node (lf 97926090784102505085681668) (lf 100062001168438) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074085041038983332) (lf 1117024657439916144) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473717) (lf 7969786148149640167432) (lf 3473717) (lf 3473717))) (node (node (lf 7046897713) (lf 1116994970222805020) (lf 972888576092618808) (lf 7046897713)) (node (lf 129207314768067) (lf 8855392020763685584954) (lf 129207314768067) (lf 129207314768067)) (node (lf 9224444023324234301610) (lf 134700241190934) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3514795) (lf 8560027917512914272268) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9195012228) (lf 963869282075574283) (lf 7010510428015306260502) (lf 9195012228)) (node (lf 16174686383) (lf 963864884700430380) (lf 16174686383) (lf 16174686383)) (node (lf 9003002017000365523092) (lf 9150548943038434689100) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147447) (lf 1103509463866605616) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136283269) (lf 1026932871938015243) (lf 7453277329477995986980) (lf 117110136283269)) (node (lf 105015911276699) (lf 8634031088580233429044) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510666338508) (lf 1117010363788755030) (lf 121510666338508) (lf 121510666338508)) (node (lf 3293453) (lf 7305577260705321746440) (lf 3293453) (lf 3293453))) (node (node (lf 3557072931) (lf 125352782102539) (lf 8191327237512327004198) (lf 3557072931)) (node (lf 1026937276964839556) (lf 9150539923744552026166) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 128108608413863) (lf 137997836550152) (lf 128108608413863) (lf 128108608413863)) (node (lf 3350935) (lf 8781505937789120135176) (lf 3350935) (lf 3350935))) (node (node (lf 102815948431523) (lf 119853210615836) (lf 8560262135479863541828) (lf 102815948431523)) (node (lf 121509793849541) (lf 1116994970223116346) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826572574827) (lf 1130507970409906202) (lf 69826572574827) (lf 69826572574827)) (node (lf 3539307) (lf 891789696731381772) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1138823) (lf 94567328481308) (lf 6493929535256949604372) (lf 1138823)) (node (lf 103915460059301) (lf 810742495758942252) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893198023) (lf 963886874261880904) (lf 13893198023) (lf 13893198023)) (node (lf 1076488969238724782) (lf 1130525563267301412) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 112159649513604) (lf 963870384875814966) (lf 8191246163922941165590) (lf 112159649513604)) (node (lf 31339638464533) (lf 1026915281496997932) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191327264458147414166) (lf 8486466160781729382484) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905708437736) (lf 1130525565012131902) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1777813) (lf 981902375571374166) (lf 8191327236412815376420) (lf 1777813)) (node (lf 12819325111) (lf 1053941275965521972) (lf 12819325111) (lf 12819325111)) (node (lf 6913024035) (lf 1117018059967332448) (lf 6913024035) (lf 6913024035)) (node (lf 3277083) (lf 7231862342004387381256) (lf 3277083) (lf 3277083))) (node (node (lf 3154436131) (lf 810742494416699420) (lf 909823886718599216) (lf 3154436131)) (node (lf 48933166964745) (lf 1080963973644025910) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129454227529) (lf 1130496974353940492) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391821) (lf 6272559594774731063308) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1409392645) (lf 136348502523932) (lf 792714902036152340) (lf 1409392645)) (node (lf 3288719403) (lf 8412535047308448284716) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 119855223881800) (lf 14698586323) (lf 14698586323)) (node (lf 811091) (lf 1103509463195516966) (lf 811091) (lf 811091))) (node (node (lf 3288473609) (lf 963872584167505978) (lf 882790193923817498) (lf 3288473609)) (node (lf 34638307581975) (lf 9150404814656219037748) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691792317210438565960) (lf 8855473099850629562452) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1126034063100707004) (lf 1130531063107223622) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 119857170497674) (lf 1117012563684425818) (lf 8191147093527231856678) (lf 119857170497674)) (node (lf 15235326147) (lf 7822257256844736544822) (lf 15235326147) (lf 15235326147)) (node (lf 1603336999258325028) (lf 1053967665586847844) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260715) (lf 8781397851398063046664) (lf 3260715) (lf 3260715))) (node (node (lf 3288653833) (lf 100062001020956) (lf 1071961172301299768) (lf 3288653833)) (node (lf 99739700883462732043010058) (lf 102261024423994) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355549880548) (lf 134700106973204) (lf 136355549880548) (lf 136355549880548)) (node (lf 3178841) (lf 6051225687487578062860) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1105927) (lf 1053936877918584843) (lf 8191327227616722354196) (lf 1105927)) (node (lf 16040452267) (lf 1116987273641525292) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530437) (lf 1080992560946430024) (lf 119311307530437) (lf 119311307530437)) (node (lf 1859795) (lf 1130534359763107882) (lf 1859795) (lf 1859795))) (node (node (lf 29139004465171) (lf 9328918600) (lf 7305658340891777351716) (lf 29139004465171)) (node (lf 8120639541) (lf 7822338320538517733428) (lf 8120639541) (lf 8120639541)) (node (lf 121510733373595) (lf 1053959967663194198) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260675) (lf 5460866824533992112136) (lf 3260675) (lf 3260675))) (node (node (lf 2885984291) (lf 136348502524000) (lf 8781505954281794551846) (lf 2885984291)) (node (lf 117111747289283) (lf 100064014434358) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273252903) (lf 1103464381204840456) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408183) (lf 855758700152291336) (lf 3408183) (lf 3408183))) (node (node (lf 10920940896786177097736) (lf 136347495497756) (lf 1044953867785797688) (lf 10920940896786177097736)) (node (lf 8634058123378647646346) (lf 8412679170193105797178) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906726117) (lf 1103490770423824406) (lf 15906726117) (lf 15906726117)) (node (lf 3457381) (lf 8191102043237306908684) (lf 3457381) (lf 3457381)))) (node (node (node (lf 352267) (lf 1026919680415924276) (lf 8781397859094644441110) (lf 352267)) (node (lf 3691421747) (lf 9150548925446248644652) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 1053954470105055308) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798679) (lf 134703328297016) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777031044682629126) (lf 1080976070084001868) (lf 855774093315080228) (lf 10256777031044682629126)) (node (lf 9224227824150620029082) (lf 963869282746941492) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701911) (lf 1080983764853325914) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260687) (lf 6493929528659879837704) (lf 3260687) (lf 3260687))) (node (node (lf 6778429477) (lf 126452897923174) (lf 7969786166841337839658) (lf 6778429477)) (node (lf 98530627489893313900199942) (lf 8412679167994082541622) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 1130511267736879112) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260741) (lf 8560172030501967134728) (lf 3260741) (lf 3260741))) (node (node (lf 129205167022243) (lf 128649974775836) (lf 8781560015069509140550) (lf 129205167022243)) (node (lf 15906480325) (lf 9150611983537613340730) (lf 15906480325) (lf 15906480325)) (node (lf 69826438324303) (lf 1130525562596212762) (lf 69826438324303) (lf 69826438324303)) (node (lf 3482023) (lf 1044912086343680012) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155659) (lf 3252619) (lf 7969849200743446724620) (lf 155659)) (node (lf 8633913991695749628042) (lf 125352782102556) (lf 8560289160376162697290) (lf 8633913991695749628042)) (node (lf 1695823) (lf 1035930177333149754) (lf 1695823) (lf 1695823)) (node (lf 132507192090831) (lf 1130496975964553252) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1663115) (lf 1080962874132037643) (lf 7453277321781414592534) (lf 1663115)) (node (lf 12550840499) (lf 9150566939844758159404) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151126) (lf 8634103159368411021388) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130743) (lf 134705073340472) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642899) (lf 963886877818667092) (lf 999889283538419748) (lf 14429642899)) (node (lf 12685107381) (lf 9150548929844295155764) (lf 12685107381) (lf 12685107381)) (node (lf 14967062742) (lf 8855473103149164445786) (lf 14967062742) (lf 14967062742)) (node (lf 3227925) (lf 6125012661583527231496) (lf 3227925) (lf 3227925))) (node (node (lf 99517413499013) (lf 1117021359777448042) (lf 909820588183715882) (lf 99517413499013)) (node (lf 127008023044291) (lf 963870384271835190) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870067985174806694) (lf 1130525561388253192) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293511) (lf 8560181037701221892104) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335435) (lf 4832067595) (lf 6272631656766815633428) (lf 1335435)) (node (lf 130304007577765) (lf 810742497369554988) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845519) (lf 1080980466318344264) (lf 16040845519) (lf 16040845519)) (node (lf 16175194345) (lf 1130500274633703462) (lf 16175194345) (lf 16175194345))) (node (node (lf 647185) (lf 1035927978913873974) (lf 7010510430214329516058) (lf 647185)) (node (lf 1387139475112755220) (lf 1080958477025542188) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1777753) (lf 981901275455766612) (lf 1777753) (lf 1777753)) (node (lf 2056411) (lf 1103500669115629636) (lf 2056411) (lf 2056411))) (node (node (lf 32437673631771) (lf 1053959969877868630) (lf 765703199876530214) (lf 32437673631771)) (node (lf 1564861) (lf 9150611980239078457396) (lf 1564861) (lf 1564861)) (node (lf 15772475619) (lf 126452293746784) (lf 15772475619) (lf 15772475619)) (node (lf 3490077) (lf 8560027915313891016712) (lf 3490077) (lf 3490077))) (node (node (lf 127005875364007) (lf 1116987273641295900) (lf 7305793455477668479024) (lf 127005875364007)) (node (lf 57730333745161) (lf 1026920779055136822) (lf 57730333745161) (lf 57730333745161)) (node (lf 8121098345) (lf 1130512367516958732) (lf 8121098345) (lf 8121098345)) (node (lf 3375445) (lf 7305577262904345001996) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9463472261) (lf 810742494416699403) (lf 891794094777892884) (lf 9463472261)) (node (lf 4228243499) (lf 819749698637578284) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 136347495694408) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 1130507971483648042) (lf 2056437) (lf 2056437))) (node (node (lf 10134659219) (lf 1053944576715079738) (lf 7231979445490303877146) (lf 10134659219)) (node (lf 105015642742935) (lf 8855274923874838855732) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885013) (lf 1080980467258097748) (lf 16711885013) (lf 16711885013)) (node (lf 1040505) (lf 1130534361910591562) (lf 1040505) (lf 1040505))) (node (node (lf 156132597514260) (lf 125351037239307) (lf 891803990382542886) (lf 156132597514260)) (node (lf 15235375299) (lf 8633913996089433210934) (lf 15235375299) (lf 15235375299)) (node (lf 130307766132901) (lf 1053968765098475622) (lf 130307766132901) (lf 130307766132901)) (node (lf 3457325) (lf 7305676339897124077576) (lf 3457325) (lf 3457325))) (node (node (lf 3825606693) (lf 1116992771199516700) (lf 1044942872669356088) (lf 3825606693)) (node (lf 120410416455883) (lf 918836585008037946) (lf 120410416455883) (lf 120410416455883)) (node (lf 1630363545428901930) (lf 1103503964429336596) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3440987) (lf 7453178237092054122508) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1122439) (lf 94567329153068) (lf 7453178242589612261398) (lf 1122439)) (node (lf 1450033) (lf 9150503889449974857772) (lf 1450033) (lf 1450033)) (node (lf 121510599237829) (lf 136347898544200) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007269) (lf 1130511270421233712) (lf 2007269) (lf 2007269))) (node (node (lf 10182981059645083369476) (lf 131948912115723) (lf 765702100364902436) (lf 10182981059645083369476)) (node (lf 1414164371814629402) (lf 9150503893848021368884) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9224371956933029675162) (lf 8855464093750886432854) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211529) (lf 8559919828922833928200) (lf 3211529) (lf 3211529))) (node (node (lf 15235063971) (lf 9329164384) (lf 7453376409769309945894) (lf 15235063971)) (node (lf 125907840311429) (lf 7896161326730020814902) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214782563847118569510) (lf 1103473177297993736) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3473723) (lf 999873890375630856) (lf 3473723) (lf 3473723))) (node (node (lf 58827831861283) (lf 116556688949276) (lf 8191246185913173721150) (lf 58827831861283)) (node (lf 182524098199564) (lf 8634058113476532584506) (lf 182524098199564) (lf 182524098199564)) (node (lf 16175177901) (lf 1103509462121775126) (lf 16175177901) (lf 16175177901)) (node (lf 3424615) (lf 8560054939110678544396) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548899) (lf 3449251) (lf 8560181039900245147660) (lf 548899)) (node (lf 24741897609229) (lf 1117021358502264860) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 1080966173606936634) (lf 6375989319) (lf 6375989319)) (node (lf 131407411994831) (lf 137999715598372) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 42334217805837) (lf 98965107228724) (lf 999881586957025302) (lf 42334217805837)) (node (lf 12282388643) (lf 1053936877919010860) (lf 12282388643) (lf 12282388643)) (node (lf 122610110881943) (lf 1053954471447314508) (lf 122610110881943) (lf 122610110881943)) (node (lf 1117028512710705334) (lf 134706147213368) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1237141) (lf 1035944471588290644) (lf 7305766427282834440228) (lf 1237141)) (node (lf 12685058221) (lf 8486484157588052852788) (lf 12685058221) (lf 12685058221)) (node (lf 6510338137) (lf 1053962168028708954) (lf 6510338137) (lf 6510338137)) (node (lf 3227927) (lf 7453178234893030866952) (lf 3227927) (lf 3227927))) (node (node (lf 810742502000967812) (lf 1117024657037197323) (lf 7969849217236121141290) (lf 810742502000967812)) (node (lf 1035945575395639430) (lf 8634058111277509328950) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 57731273498697) (lf 1103463281961631756) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457353) (lf 8560262102494514708488) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597603) (lf 117657073008668) (lf 747678905762365460) (lf 1597603)) (node (lf 6936768500368374268044) (lf 8855247897879028072492) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1966286) (lf 117654187327560) (lf 1966286) (lf 1966286)) (node (lf 132507057856689) (lf 1103489671985922086) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1695883) (lf 1080963975456096310) (lf 7969741122048971030554) (lf 1695883)) (node (lf 9002857884217955877012) (lf 7822239241346715402292) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348809) (lf 1080980466318442580) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056381) (lf 1130531062973005892) (lf 2056381) (lf 2056381))) (node (node (lf 50031738740763) (lf 117656804900950) (lf 8560054953404329705510) (lf 50031738740763)) (node (lf 1597507) (lf 1035926878798266420) (lf 1597507) (lf 1597507)) (node (lf 15772442787) (lf 1117024657037197408) (lf 15772442787) (lf 15772442787)) (node (lf 3309863) (lf 7010510420318724866056) (lf 3309863) (lf 3309863))) (node (node (lf 1035927981531652230) (lf 954862082686615580) (lf 8560262124484747264048) (lf 1035927981531652230)) (node (lf 12101532535098123534344) (lf 1053942376819408950) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 136904835916005) (lf 1130534357749841932) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490133) (lf 8559955859918876213260) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10000375941) (lf 954857688331354156) (lf 1044916484390191124) (lf 10000375941)) (node (lf 7449600047) (lf 9150422824656682041388) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 1080989262411497544) (lf 1744981) (lf 1744981)) (node (lf 2056439) (lf 1130512369530224682) (lf 2056439) (lf 2056439))) (node (node (lf 10403111059) (lf 1116994971498381370) (lf 8191210137324945391642) (lf 10403111059)) (node (lf 1107989974220161174) (lf 954862082686779444) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 50033349713947) (lf 8486484176279750525014) (lf 50033349713947) (lf 50033349713947)) (node (lf 991329) (lf 1130531064315183192) (lf 991329) (lf 991329))) (node (node (lf 4228112411) (lf 126453166162016) (lf 1044926379994841126) (lf 4228112411)) (node (lf 55530505183301) (lf 918834384642572342) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074085041039229092) (lf 9150666053121420951658) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375413) (lf 7231916385199915925512) (lf 3375413) (lf 3375413))) (node (node (lf 7046897701) (lf 102261024309276) (lf 999907975236206648) (lf 7046897701)) (node (lf 129207314784459) (lf 8043735281518988918842) (lf 129207314784459) (lf 129207314784459)) (node (lf 129207851638955) (lf 1130493676490096662) (lf 129207851638955) (lf 129207851638955)) (node (lf 3277151) (lf 7305649320498383061004) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1122313) (lf 918833285130780683) (lf 7453223278585886048278) (lf 1122313)) (node (lf 11216124826914795126800) (lf 8634031084182186917932) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9003002018649834406084) (lf 8855392030659290234956) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523817079) (lf 1103500667773452336) (lf 8523817079) (lf 8523817079))) (node (node (lf 12147925125) (lf 8456306699) (lf 792723698129174564) (lf 12147925125)) (node (lf 103916399648923) (lf 954862083492184116) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832853205) (lf 9150639020528540401750) (lf 14832853205) (lf 14832853205)) (node (lf 3178765) (lf 6272559592575707807752) (lf 3178765) (lf 3178765))) (node (node (lf 12013887651) (lf 1080989262411497483) (lf 8191264187117543702566) (lf 12013887651)) (node (lf 1026932878448541828) (lf 8486457137089800208438) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407277777095) (lf 1103478674856214536) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211583) (lf 7305766411889671651336) (lf 3211583) (lf 3211583))) (node (node (lf 90068884532267569981440010) (lf 1080981565829988380) (lf 7969885260326791331908) (lf 90068884532267569981440010)) (node (lf 14832738507) (lf 1035930175722487866) (lf 14832738507) (lf 14832738507)) (node (lf 8855504637150434525356) (lf 1130496975293464602) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3441003) (lf 8560081960708442816524) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 8560262104693537964044) (lf 1204357)) (node (lf 1351104630041640972) (lf 136347898544156) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1695943) (lf 1080976068271767624) (lf 1695943) (lf 1695943)) (node (lf 8855513644349823500462) (lf 1130512369127571492) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 81000834017453136398098442) (lf 837769595309211702) (lf 8191210135125922136086) (lf 81000834017453136398098442)) (node (lf 6863008549520194945170) (lf 8486529189186280128556) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122609976533143) (lf 8043744303011894837332) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872496543862660726840) (lf 1130514569895690302) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1777815) (lf 116557293273172) (lf 8560172045895129923620) (lf 1777815)) (node (lf 11732696719070832476190) (lf 981883683269722164) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 7181475939) (lf 1035953265466703968) (lf 7181475939) (lf 7181475939)) (node (lf 3162395) (lf 6272631650169745866760) (lf 3162395) (lf 3162395))) (node (node (lf 8412526040113556504708) (lf 136348502573176) (lf 855780690384846896) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 1026920777310273590) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500755017) (lf 1130493675819008012) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244363) (lf 5682263784414951669772) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409359877) (lf 125351036682251) (lf 6494019607249497178132) (lf 1409359877)) (node (lf 8707709974640019669132) (lf 7822239236948668891180) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107603027) (lf 119853210615880) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 1130514568285077542) (lf 974947) (lf 974947))) (node (node (lf 113261375733894) (lf 102263641669690) (lf 7305703371390492999706) (lf 113261375733894)) (node (lf 34638441930775) (lf 8412535051706494795828) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526963769429) (lf 9150611997831264501844) (lf 66526963769429) (lf 66526963769429)) (node (lf 1941725) (lf 1103503967784779846) (lf 1941725) (lf 1941725))) (node (node (lf 85232590957989897410068490) (lf 1035947770123173978) (lf 7305703377987562766374) (lf 85232590957989897410068490)) (node (lf 13356277955) (lf 1080962875072053300) (lf 13356277955) (lf 13356277955)) (node (lf 1603338648727339076) (lf 8855473108646722584676) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3162411) (lf 7969741112153366380552) (lf 3162411) (lf 3162411))) (node (node (lf 2617548809) (lf 98964502642716) (lf 972881979022753848) (lf 2617548809)) (node (lf 58829979623499) (lf 954865381221662778) (lf 58829979623499) (lf 58829979623499)) (node (lf 131957033582820) (lf 1130496974890811412) (lf 131957033582820) (lf 131957033582820)) (node (lf 3424599) (lf 675616913677795340) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221666949) (lf 1026915279751708683) (lf 7453340371076686266388) (lf 13221666949)) (node (lf 16040468655) (lf 94564443029548) (lf 16040468655) (lf 16040468655)) (node (lf 1531270608053633044) (lf 1080990361923141704) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056419) (lf 1130525563669954602) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 117656804573256) (lf 747687701855387684) (lf 14161240211)) (node (lf 3825655861) (lf 1035926877187407924) (lf 3825655861) (lf 3825655861)) (node (lf 12765570287405265141786) (lf 981902374967394390) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3219847) (lf 1130534363252768862) (lf 3219847) (lf 3219847))) (node (node (lf 6375858207) (lf 131948912312331) (lf 7969849215037097885734) (lf 6375858207)) (node (lf 97926681079912863791333380) (lf 1026920777310076982) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 1130480481410842632) (lf 1892455) (lf 1892455)) (node (lf 3506485) (lf 8191147077034557440008) (lf 3506485) (lf 3506485))) (node (node (lf 7046832137) (lf 102263037575196) (lf 999910174259494968) (lf 7046832137)) (node (lf 8043708269824413548682) (lf 9150539925943575281722) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9224435015574619766954) (lf 137998776074262) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3375461) (lf 6272640659568023879692) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1138699) (lf 963869285632622644) (lf 7453232285785140805654) (lf 1138699)) (node (lf 16174686381) (lf 8412679162496524402732) (lf 16174686381) (lf 16174686381)) (node (lf 9003002018649834291348) (lf 981896877409255500) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523800679) (lf 1130531061630828592) (lf 8523800679) (lf 8523800679))) (node (node (lf 954862087049461892) (lf 1035940073810214988) (lf 7969786163542802956324) (lf 954862087049461892)) (node (lf 105015911211163) (lf 9150539922645040398388) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 1026940568519573594) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 7453151213295266594824) (lf 3162383) (lf 3162383))) (node (node (lf 6778298403) (lf 1053968765970890854) (lf 8560262118987189125158) (lf 6778298403)) (node (lf 1630279) (lf 954863185017077814) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 1103486371437723656) (lf 127008828350631) (lf 127008828350631)) (node (lf 3547567) (lf 7305793433487435923464) (lf 3547567) (lf 3547567))) (node (node (lf 129205167038635) (lf 119855223881756) (lf 8560289157077627813956) (lf 129205167038635)) (node (lf 112713566560397) (lf 102263037886522) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574823) (lf 1130511268944838682) (lf 69826572574823) (lf 69826572574823)) (node (lf 3285391) (lf 909804095509299212) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 100064618266652) (lf 675621311724306452) (lf 1204359)) (node (lf 95119232770189) (lf 7527082324569524437036) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 116554675683400) (lf 14966972619) (lf 14966972619)) (node (lf 1974385) (lf 1103509463061299236) (lf 1974385) (lf 1974385))) (node (node (lf 918828891447050372) (lf 981884783653765174) (lf 738675005042491418) (lf 918828891447050372)) (node (lf 1387139475112869924) (lf 8855473077860397006892) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 9076798002144061571222) (lf 8634040113371674230868) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905708437720) (lf 1130531062570352702) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14563844233) (lf 117656804655190) (lf 8560262117887677497380) (lf 14563844233)) (node (lf 12819325103) (lf 1080962874132398132) (lf 12819325103) (lf 12819325103)) (node (lf 15504023779) (lf 125352782102624) (lf 15504023779) (lf 15504023779)) (node (lf 3293467) (lf 7305649318299359805448) (lf 3293467) (lf 3293467))) (node (node (lf 3691307043) (lf 94562832187420) (lf 972874282441310256) (lf 3691307043)) (node (lf 57729259986953) (lf 1116992771199860790) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161893) (lf 1130500272888872972) (lf 7584161893) (lf 7584161893)) (node (lf 3440973) (lf 6493920523659648335884) (lf 3440973) (lf 3440973)))) (node (node (node (lf 2483134469) (lf 136348770959388) (lf 7453277320681902964756) (lf 2483134469)) (node (lf 3288719399) (lf 8486322023603420708908) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 125351037239368) (lf 14295916739) (lf 14295916739)) (node (lf 811059) (lf 1130531060959739942) (lf 811059) (lf 811059))) (node (node (lf 1204243) (lf 981886982677020730) (lf 891797393312776218) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 819754096684089396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691900403601495457864) (lf 1035944470984310868) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 8523735135) (lf 1130534361642156102) (lf 8523735135) (lf 8523735135))) (node (node (lf 119859250946186) (lf 119855828156506) (lf 8560081975002093977638) (lf 119859250946186)) (node (lf 13624729795) (lf 7896044233139708969014) (lf 13624729795) (lf 13624729795)) (node (lf 1603338648727093284) (lf 9150666049822886068324) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3309867) (lf 6494019600652427411464) (lf 3309867) (lf 3309867))) (node (node (lf 7046832167) (lf 1026920777309929500) (lf 891820483057057848) (lf 7046832167)) (node (lf 99740291179273090748661770) (lf 1053944574500208698) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 137998641856532) (lf 1925227) (lf 1925227)) (node (lf 3277145) (lf 6125012663782550487052) (lf 3277145) (lf 3277145)))) (node (node (node (lf 73735) (lf 1053936880133685292) (lf 6125012669280108625942) (lf 73735)) (node (lf 12819226791) (lf 94566456295468) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530389) (lf 1117021358502264904) (lf 119311307530389) (lf 119311307530389)) (node (lf 1859763) (lf 134701986021424) (lf 1859763) (lf 1859763))) (node (node (lf 29139004465157) (lf 126452897726536) (lf 7453232293481722200100) (lf 29139004465157)) (node (lf 1405189058262908980) (lf 7896125296833490157620) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 122610245066907) (lf 1080981565830070358) (lf 122610245066907) (lf 122610245066907)) (node (lf 3285391) (lf 5534653800828964536328) (lf 3285391) (lf 3285391))) (node (node (lf 2886000675) (lf 136347495694347) (lf 7305793449980110340134) (lf 2886000675)) (node (lf 125907840311491) (lf 918834385984782390) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808136231) (lf 1130485978969063432) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424567) (lf 882780298319167496) (lf 3424567) (lf 3424567))) (node (node (lf 10920940896786848186376) (lf 8456306716) (lf 1071975465952673848) (lf 10920940896786848186376)) (node (lf 8634058124478159274122) (lf 9150548933142830039098) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726093) (lf 1130514567211335702) (lf 15906726093) (lf 15906726093)) (node (lf 3506533) (lf 765688906225369100) (lf 3506533) (lf 3506533)))) (node (node (node (lf 614411) (lf 1035926879402246196) (lf 6494019608349008805910) (lf 614411)) (node (lf 3959857203) (lf 963864886713696300) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 1080976068271931468) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 134703462531128) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256777044238822162438) (lf 1117004867103031372) (lf 882795691481956388) (lf 10256777044238822162438)) (node (lf 9224227824150619963546) (lf 8412679166894570913844) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364451415) (lf 1117012562409160794) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293455) (lf 675614714654539784) (lf 3293455) (lf 3293455))) (node (node (lf 55528894341157) (lf 126452293746699) (lf 8560081977201117233194) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 8486466144289054965814) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 1103490769484300296) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162439) (lf 8781532959386884407304) (lf 3162439) (lf 3162439))) (node (node (lf 6862972516324592599178) (lf 131948912312348) (lf 8560262136579375169606) (lf 6862972516324592599178)) (node (lf 13758931085) (lf 1026922978078392378) (lf 13758931085) (lf 13758931085)) (node (lf 69826438324271) (lf 1130531060154433562) (lf 69826438324271) (lf 69826438324271)) (node (lf 3359091) (lf 1071933684510556172) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 286731) (lf 3375481) (lf 8191210129628363997196) (lf 286731)) (node (lf 1417261) (lf 1053968763756265500) (lf 8560289168072744091736) (lf 1417261)) (node (lf 5302214727) (lf 9150639005135377612858) (lf 5302214727) (lf 5302214727)) (node (lf 132507192090799) (lf 1103478676735262756) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1155085) (lf 1080962875944468532) (lf 8191147084731138834454) (lf 1155085)) (node (lf 12148170915) (lf 981879285223211052) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038389123694614) (lf 9150611993433217990732) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781975) (lf 138003608223800) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429905047) (lf 981901276328181844) (lf 1044925280483213348) (lf 14429905047)) (node (lf 12685107373) (lf 963869284760207412) (lf 12685107373) (lf 12685107373)) (node (lf 14967062734) (lf 1035947769519194202) (lf 14967062734) (lf 14967062734)) (node (lf 3277077) (lf 6493947543058389352456) (lf 3277077) (lf 3277077))) (node (node (lf 125906229502117) (lf 128651921178730) (lf 972870983906426922) (lf 125906229502117)) (node (lf 127008023109831) (lf 981884780768084022) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 1103509461182251016) (lf 1908841) (lf 1908841)) (node (lf 3342663) (lf 8781541966586139164680) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597579) (lf 116557561364508) (lf 6493992585651732906004) (lf 1597579)) (node (lf 103915728511117) (lf 8412526040109193527340) (lf 103915728511117) (lf 103915728511117)) (node (lf 16174932173) (lf 1117009263874179144) (lf 16174932173) (lf 16174932173)) (node (lf 132507192074417) (lf 134701314932774) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 647199) (lf 1035927979182309430) (lf 7231871359099246788634) (lf 647199)) (node (lf 99517816152213) (lf 1116987274044571692) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348821) (lf 1026937269984690260) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056379) (lf 1103503967650562116) (lf 2056379) (lf 2056379))) (node (node (lf 32437539397651) (lf 1080981567373705302) (lf 7010528451209908797478) (lf 32437539397651)) (node (lf 1564849) (lf 1026919679543509044) (lf 1564849) (lf 1564849)) (node (lf 15504007363) (lf 1080992560946430048) (lf 15504007363) (lf 15504007363)) (node (lf 3522845) (lf 6272640657369000624136) (lf 3522845) (lf 3522845))) (node (node (lf 819750800901554310) (lf 94566456066076) (lf 7969876242132420296752) (lf 819750800901554310)) (node (lf 12101532535098123534404) (lf 8855473083357955145782) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7584161865) (lf 1130514566540247052) (lf 7584161865) (lf 7584161865)) (node (lf 3391829) (lf 7453151215494289850380) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000343173) (lf 837764098019508268) (lf 909808493555810324) (lf 10000343173)) (node (lf 7449468971) (lf 7822257251347178405932) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 8456503368) (lf 14698569923) (lf 14698569923)) (node (lf 2007267) (lf 1103489672254357546) (lf 2007267) (lf 2007267))) (node (node (lf 10403094675) (lf 1080966172666970123) (lf 7305766421785276301338) (lf 10403094675)) (node (lf 135802505322647) (lf 9150422829054728552500) (lf 135802505322647) (lf 135802505322647)) (node (lf 136354006221012) (lf 1117009264277127252) (lf 136354006221012) (lf 136354006221012)) (node (lf 1040497) (lf 1103503968992739416) (lf 1040497) (lf 1040497))) (node (node (lf 156132597514252) (lf 125353654517856) (lf 909818389160460326) (lf 156132597514252)) (node (lf 8338874188302428700867) (lf 8855274924974350483510) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474179749) (lf 9150666050922397696102) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506477) (lf 7453250292487068925960) (lf 3506477) (lf 3506477))) (node (node (lf 3288637449) (lf 100064014286876) (lf 1071964470836232248) (lf 3288637449)) (node (lf 129206509478091) (lf 9150503897146556252218) (lf 129206509478091) (lf 129206509478091)) (node (lf 1630361895557480490) (lf 1103509461987557396) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3473755) (lf 8781343810401557757964) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1237127) (lf 819754097556504628) (lf 8191048005539336503318) (lf 1237127)) (node (lf 3288702993) (lf 918828890439909420) (lf 3288702993) (lf 3288702993)) (node (lf 121510599237781) (lf 954875277631717452) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007253) (lf 1103490772168654896) (lf 2007253) (lf 2007253))) (node (node (lf 12147925139) (lf 131950724382792) (lf 7453250307880231714852) (lf 12147925139)) (node (lf 1414162721943142426) (lf 918833288486420532) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9224371956933029609626) (lf 1026938371241181270) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227913) (lf 5534689829625983565832) (lf 3227913) (lf 3227913))) (node (node (lf 11476983971) (lf 1035953267681312868) (lf 7969885243834116915238) (lf 11476983971)) (node (lf 125908377182341) (lf 8043735279319965663286) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407277777123) (lf 1130494775062216712) (lf 131407277777123) (lf 131407277777123)) (node (lf 3506491) (lf 1044909887320424456) (lf 3506491) (lf 3506491))) (node (node (lf 90067113590792198824411146) (lf 981902372551442460) (lf 8560181067388035842110) (lf 90067113590792198824411146)) (node (lf 1495237412451287052) (lf 9150566947541339553850) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906676941) (lf 1130534358420930582) (lf 15906676941) (lf 15906676941)) (node (lf 3457383) (lf 792710503989641228) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 8191264172823892541452) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 128651317035036) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 1116994970625966138) (lf 7449731143) (lf 7449731143)) (node (lf 131407411994799) (lf 1130507971080994852) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 80999653353768227677749252) (lf 98964502642699) (lf 1044917583901818902) (lf 80999653353768227677749252)) (node (lf 12282388627) (lf 1080958476085887020) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415303) (lf 9150666036628746534988) (lf 135804250415303) (lf 135804250415303)) (node (lf 2039929) (lf 138004682096696) (lf 2039929) (lf 2039929))) (node (node (lf 10134659209) (lf 1080980466318344203) (lf 7453340379872779288612) (lf 10134659209)) (node (lf 1564735) (lf 8634058110177997701172) (lf 1564735) (lf 1564735)) (node (lf 193520556818520) (lf 9150666044325327929434) (lf 193520556818520) (lf 193520556818520)) (node (lf 3277079) (lf 7969687068957837836296) (lf 3277079) (lf 3277079))) (node (node (lf 1026919682631049378) (lf 1117024658312331376) (lf 8560172049193664806954) (lf 1026919682631049378)) (node (lf 1035945575865442438) (lf 8855419040162426601526) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7047274597) (lf 1130484879725854732) (lf 7047274597) (lf 7047274597)) (node (lf 3490121) (lf 8560289124092278980616) (lf 3490121) (lf 3490121)))) (node (node (node (lf 7158066364012550996100) (lf 119856096296988) (lf 7305658332095684329492) (lf 7158066364012550996100)) (node (lf 8707709976289488486564) (lf 9150395803058917769260) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1966284) (lf 1053959967663112264) (lf 1966284) (lf 1966284)) (node (lf 16175177905) (lf 1130511269750145062) (lf 16175177905) (lf 16175177905))) (node (node (lf 1433735) (lf 1116992772475125814) (lf 8191102050933888303130) (lf 1433735)) (node (lf 1098981675319459988) (lf 7896026217641687826484) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 66526963769431) (lf 1117009263874277460) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007277) (lf 1130534361507938372) (lf 2007277) (lf 2007277))) (node (node (lf 85231410240267290920763402) (lf 117657073336406) (lf 8781415882289246978086) (lf 85231410240267290920763402)) (node (lf 4765294659) (lf 9150639001836842729524) (lf 4765294659) (lf 4765294659)) (node (lf 8634112179769926238370) (lf 131949851967584) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3408169) (lf 7231871349203642138632) (lf 3408169) (lf 3408169))) (node (node (lf 8486322024707295297670) (lf 1026919677798285340) (lf 882809985133166648) (lf 8486322024707295297670)) (node (lf 12101532535098123517960) (lf 9150666024534118629430) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 136905372803303) (lf 1130488178797658132) (lf 136905372803303) (lf 136905372803303)) (node (lf 3539285) (lf 8781316788803793485836) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074117765) (lf 981879282806915079) (lf 1071938082557067284) (lf 11074117765)) (node (lf 11879702699) (lf 837764097147093036) (lf 11879702699) (lf 11879702699)) (node (lf 48933972254741) (lf 1117018059967332424) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023651) (lf 1130514568553513002) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 102263642112058) (lf 7453376403172240179226) (lf 12013723795)) (node (lf 1107986125593821334) (lf 963869282075738164) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1558297154224275530) (lf 8634058128869695373398) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 925793) (lf 1103512765085892696) (lf 925793) (lf 925793))) (node (node (lf 6375596059) (lf 128649974775819) (lf 1071947978161717286) (lf 6375596059)) (node (lf 55531042054213) (lf 954863182198407222) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003056068993060733092) (lf 1080992561886003306) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3391797) (lf 7305703361494888349704) (lf 3391797) (lf 3391797))) (node (node (lf 7046733833) (lf 1053944574500093980) (lf 1044943972181000248) (lf 7046733833)) (node (lf 129206509461699) (lf 954865382027067450) (lf 129206509461699) (lf 129206509461699)) (node (lf 9224444023324234498250) (lf 1130496975025029142) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3318163) (lf 7453223273088327909388) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4899086345) (lf 954862082686615563) (lf 8191093041535610290198) (lf 4899086345)) (node (lf 11879702701) (lf 9150539918246993887276) (lf 11879702701) (lf 11879702701)) (node (lf 9003002018649834406036) (lf 9150539935839179931724) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147495) (lf 1130522265537675312) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295408773) (lf 963882476215304203) (lf 7231916400593078714404) (lf 14295408773)) (node (lf 103916399583387) (lf 8412670159695316156468) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853197) (lf 1053959969005453398) (lf 14832853197) (lf 14832853197)) (node (lf 3195149) (lf 6493920521460625080328) (lf 3195149) (lf 3195149))) (node (node (lf 15235113123) (lf 1080989264223535204) (lf 8560199068592405823526) (lf 15235113123)) (node (lf 1026937276495052932) (lf 8634031089679745056822) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407277777063) (lf 1130500272620437512) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277119) (lf 7453340364479616499720) (lf 3277119) (lf 3277119))) (node (node (lf 102816082665643) (lf 1117010363385823260) (lf 8560181070686570725444) (lf 102816082665643)) (node (lf 15906480331) (lf 1053944574500405306) (lf 15906480331) (lf 15906480331)) (node (lf 1957999) (lf 1130500273828397082) (lf 1957999) (lf 1957999)) (node (lf 3457387) (lf 855760899175546892) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 6124994653782087483412) (lf 1335429)) (node (lf 97318390292645) (lf 6715425585324827770924) (lf 97318390292645) (lf 97318390292645)) (node (lf 1827023) (lf 1117004865827602504) (lf 1827023) (lf 1827023)) (node (lf 1080995317913600174) (lf 1130514568150859812) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 112711552835717) (lf 837769595577647158) (lf 8781505945485701529622) (lf 112711552835717)) (node (lf 1482805) (lf 8855464070661142249516) (lf 1482805) (lf 1482805)) (node (lf 135804653068439) (lf 963886874932985940) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905775456473) (lf 1103500668712976446) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14563860617) (lf 116556688949259) (lf 7969885242734605287460) (lf 14563860617)) (node (lf 11732696719070564040734) (lf 1026919677798645812) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 7181492323) (lf 1053967664244621408) (lf 7181492323) (lf 7181492323)) (node (lf 3195163) (lf 6493992579054663139336) (lf 3195163) (lf 3195163))) (node (node (lf 1026919682631049348) (lf 136347898544139) (lf 882802288551723056) (lf 1026919682631049348)) (node (lf 40136939708425) (lf 1035927976699232310) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121032807) (lf 1103473177566429196) (lf 8121032807) (lf 8121032807)) (node (lf 3293515) (lf 6051198665889813790732) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483101701) (lf 128652189450268) (lf 765693304271880212) (lf 2483101701)) (node (lf 8707709976289488437388) (lf 7896026213243641315372) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107619411) (lf 1035947767908483144) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 1103500667102363686) (lf 974931) (lf 974931))) (node (node (lf 1140957193) (lf 918836587893719098) (lf 8191147086930162090010) (lf 1140957193)) (node (lf 31339772698647) (lf 8486322028001467220020) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426865737) (lf 1026937271729553492) (lf 66526426865737) (lf 66526426865737)) (node (lf 1941693) (lf 1130525565549002822) (lf 1941693) (lf 1941693))) (node (node (lf 120409073868947) (lf 1035947770391609434) (lf 7453277330577507614758) (lf 120409073868947)) (node (lf 13624713411) (lf 1116991672091082804) (lf 13624713411) (lf 13624713411)) (node (lf 1603338648727339044) (lf 9150621013826612281444) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3195179) (lf 8191102041038283653128) (lf 3195179) (lf 3195179))) (node (node (lf 7046750245) (lf 100060390408220) (lf 999903577189630008) (lf 7046750245)) (node (lf 58829979639883) (lf 963872580610621498) (lf 58829979639883) (lf 58829979639883)) (node (lf 136355080093924) (lf 1103478675661520916) (lf 136355080093924) (lf 136355080093924)) (node (lf 3473751) (lf 7453160222693544607756) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13221798021) (lf 1026915282369413164) (lf 7969849205141493235732) (lf 13221798021)) (node (lf 11745452199) (lf 1026915279751938092) (lf 11745452199) (lf 11745452199)) (node (lf 1531272257522401300) (lf 1117019159478976584) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056403) (lf 1103509463463952426) (lf 2056403) (lf 2056403))) (node (node (lf 7748434236364146507923) (lf 9060483144) (lf 7010510435711887654948) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 1116991671688036404) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610379350219) (lf 1026938369496318038) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227907) (lf 1103512766159634536) (lf 3227907) (lf 3227907))) (node (node (lf 1335331) (lf 131950724382816) (lf 8191210143922015158310) (lf 1335331)) (node (lf 97926681115941660810297348) (lf 1035927976699035702) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029942616135) (lf 1103463281693196296) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522869) (lf 8560081958509419560968) (lf 3522869) (lf 3522869))) (node (node (lf 7046897673) (lf 6443040796) (lf 1044946171204288568) (lf 7046897673)) (node (lf 8634004080183119200394) (lf 954865384040333370) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224444022773874507946) (lf 1130507970141470742) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3391845) (lf 747674507715854348) (lf 3391845) (lf 3391845)))) (node (node (node (lf 106507) (lf 98965106982964) (lf 7969741119849947774998) (lf 106507)) (node (lf 131953275027628) (lf 8486466138791496826924) (lf 131953275027628) (lf 131953275027628)) (node (lf 1761367) (lf 1026932871938179148) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 1130534360165761072) (lf 8523800663) (lf 8523800663))) (node (node (lf 1237015) (lf 1053954470104891403) (lf 8191147092427720228900) (lf 1237015)) (node (lf 102816351084699) (lf 954862085505450036) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690034775) (lf 1035947767908532314) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211535) (lf 8191020976244990836744) (lf 3211535) (lf 3211535))) (node (node (lf 3557138469) (lf 1080990363735162982) (lf 8560289140584953397286) (lf 3557138469)) (node (lf 56630687899719) (lf 8043744286519220420662) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 1130507969201946632) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178821) (lf 7453367386077380771848) (lf 3178821) (lf 3178821))) (node (node (lf 102816082649251) (lf 125351037239324) (lf 8781695121958818873412) (lf 102816082649251)) (node (lf 121509793849485) (lf 8486529196882861523002) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826438324327) (lf 1130512368456482842) (lf 69826438324327) (lf 69826438324327)) (node (lf 3309935) (lf 972854491232010252) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1335431) (lf 100064886702108) (lf 7010438369321756573716) (lf 1335431)) (node (lf 103915460059277) (lf 7822230229749414133804) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040714443) (lf 1026937269984591944) (lf 16040714443) (lf 16040714443)) (node (lf 7584210993) (lf 1130534359360454692) (lf 7584210993) (lf 7584210993))) (node (node (lf 112161729912970) (lf 100064618610742) (lf 7453223280784909303834) (lf 112161729912970)) (node (lf 1387139475112869908) (lf 1035922480751755308) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 9076770979996205891734) (lf 9150548947436481200212) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1121531563521933528) (lf 1130534361105285182) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1777801) (lf 117654187327499) (lf 8560289139485441769508) (lf 1777801)) (node (lf 12819292335) (lf 1116991671688233012) (lf 12819292335) (lf 12819292335)) (node (lf 15772459235) (lf 1053968763756265568) (lf 15772459235) (lf 15772459235)) (node (lf 3375389) (lf 7453223270889304653832) (lf 3375389) (lf 3375389))) (node (node (lf 6912663591) (lf 94564442800156) (lf 999895880608186416) (lf 6912663591)) (node (lf 57730333745221) (lf 100064014630966) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500738633) (lf 137998104985612) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457357) (lf 666609714423037964) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630618117) (lf 9060728860) (lf 8781442893991406600212) (lf 4630618117)) (node (lf 4228259887) (lf 8633895976193365557292) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 126450683084872) (lf 14295916691) (lf 14295916691)) (node (lf 679987) (lf 1130534359494672422) (lf 679987) (lf 679987))) (node (node (lf 1543675923) (lf 102263910301754) (lf 909811792090693658) (lf 1543675923)) (node (lf 105015642841255) (lf 7896044232040197341236) (lf 105015642841255) (lf 105015642841255)) (node (lf 136903762043093) (lf 9150639019429028773972) (lf 136903762043093) (lf 136903762043093)) (node (lf 8523735103) (lf 1103500669518282826) (lf 8523735103) (lf 8523735103))) (node (node (lf 981886983751221386) (lf 119855223881739) (lf 8781442903887011250214) (lf 981886983751221386)) (node (lf 14161600707) (lf 8043618185729653817398) (lf 14161600707) (lf 14161600707)) (node (lf 128108474425541) (lf 1080989263351119972) (lf 128108474425541) (lf 128108474425541)) (node (lf 3326251) (lf 765686707202113544) (lf 3326251) (lf 3326251))) (node (node (lf 3825524745) (lf 1035927976698888220) (lf 909834881834975288) (lf 3825524745)) (node (lf 99740291233317385855918090) (lf 1116994970222919738) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076604459) (lf 1103486372243030036) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342681) (lf 6272586616372495335436) (lf 3342681) (lf 3342681)))) (node (node (node (lf 188423) (lf 1080958476085461003) (lf 6493947550754970746902) (lf 188423)) (node (lf 16040452263) (lf 918828888426643500) (lf 16040452263) (lf 16040452263)) (node (lf 121510330785989) (lf 128651317035080) (lf 121510330785989) (lf 121510330785989)) (node (lf 1728691) (lf 138000520904752) (lf 1728691) (lf 1728691))) (node (node (lf 46732801187861) (lf 126453166161992) (lf 7969741127546529169444) (lf 46732801187861)) (node (lf 1531963) (lf 918833286473154612) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 1117010363385905238) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 6124949611188743929864) (lf 3318163) (lf 3318163))) (node (node (lf 11208532131) (lf 136348770959456) (lf 7453367402570055188518) (lf 11208532131)) (node (lf 125908377182403) (lf 8633995060882726027318) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118798918) (lf 1130488177992351752) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178809) (lf 891787497708126216) (lf 3178809) (lf 3178809))) (node (node (lf 1400875) (lf 112156629106716) (lf 1044957166320730168) (lf 1400875)) (node (lf 1679437) (lf 963872583295090746) (lf 1679437) (lf 1679437)) (node (lf 15906726061) (lf 1103500666028621846) (lf 15906726061) (lf 15906726061)) (node (lf 3539301) (lf 7453250294686092181516) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1155211) (lf 1035926879670681652) (lf 7010528442413815775254) (lf 1155211)) (node (lf 3557187619) (lf 981879283209945132) (lf 3557187619) (lf 3557187619)) (node (lf 47834326425623) (lf 1117004865827766348) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 138001997414456) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256777044239291965446) (lf 112158642372619) (lf 891802890870915108) (lf 10256777044239291965446)) (node (lf 9224218816401005428890) (lf 8486466143189543338036) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 105785658228184424664121374) (lf 119855223930970) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326223) (lf 7010438362724686807048) (lf 3326223) (lf 3326223))) (node (node (lf 99517413499043) (lf 126453166358630) (lf 855777391849963562) (lf 99517413499043)) (node (lf 98531217821732469624815622) (lf 8634040096878999814198) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8781695141208057757862) (lf 1130512367248523272) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211591) (lf 7453376393276635529224) (lf 3211591) (lf 3211591))) (node (node (lf 8633859947400709554314) (lf 136347495694364) (lf 8560289158177139441734) (lf 8633859947400709554314)) (node (lf 14832738445) (lf 8634112156672061128762) (lf 14832738445) (lf 14832738445)) (node (lf 110620845065368920025317422) (lf 1130534358689366042) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3391859) (lf 7231979437793722482700) (lf 3391859) (lf 3391859)))))))
set_option maxRecDepth 524288 in
private def p34833 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30142f98bfea583104c960530b8816103c75846d98db24c2637c80a8a60f20143c0530580c2018c719530382ae0812960c07f0d4a1a8c96052eb866612041c0524d8d4a4932974c02904094af635286a30816103c6cfce6b24a639a236ec08125791b5636e92d52586097408786a70daa39046cd824100ee02e419082b1058a373c6cf92e926024b24975530180be1d2a974c6a50822487472a4d9f817a030c94e8dec8dab1b5408786dd25aa0974353832105620b149748d9f03a235540e28d9525eb012490f426d84da02a2974d2e91b9b375403492f5038a373497cc04900e54ba603492e90172082c123807b0d4e1a9497c80b510a2211c095881aa5f3030c0a5805f080a1d2a974d2e9259237c2974c069259207449748d5f1bd2012497c46d5821e1b7412e80690d4e367419082b1058a1b5497fc6a524394bf6061874a8dab3744123807b1ce2104436a92c91bdd1b560a9805f01864bf438686d50db2050c37c8db9015202dc08c8d6ea5fb054c97dc05f01f11b5638586d50e2e04c42658e6b25db0214971c41301691d2e3a580a8a5b7201438652d980d201ca918c70d100a1be23a5d2e30df51b7e3a58d7303a6362236ec25d25b6057c027807f25b201a408786a7064202d415882c5080a4b2497881a90aaa4bb497c86df1c82374472f824700be030c918857300e639a46b780f90e1a1c3c36c86dd0df21e0c054806f06fa104c1998e6aa46339d40eb80731add1b7e32a864d0dbe3a2e20a857a8e9707440ea8e8a8dbf090420280690ae601cc97a805f01861b7c05d81d1015239fc37c86d90e1a040424084171d0d1b7e35286a30cae19346bf8d6b0826105c9188d81094636142df8481199d09b637e826d0dbe1d2a97ccdf11bde07440398d5ea5db4bb403992f502964bde6f881d11abd4bd66ea81d11ab94bce9798dfb02a6372a979c14b029e378a978c07900f637b2977c5f714514bb66f7814b1ba14bae6f6814b1b9d4aee03f92baa5cf204c38452dba5b6011497352e99be207146f752e7a5ce382470681d11ac54b9e9738d6f0396397a973c1c7038a35ca96dc6ad0d52097403f92d9045e026296cc6a70d464ba2087c6ad0d521a9c351810f25b201fc96d92e704ba0c9c11792e982ce0812973d2db1c3e4b6471f81b51b164b96022921ea5c71b7438780f8a5c3101405a52df829603e296ec25d059d4b6e96c810f044639dc96d8d8b03a23a3a96dd2d9009e487a96cc10f064e4b5296bc8150e2d4b5635686a90d4e1a8c11982370106096496852d3846e4b460b08204821f4b0c72d83271cee043c1058dad00fe082470f92cf809e02623bec8130ef94b3638b92cb902a1bda964c6a70d4a4b16040813ca56b1964326806700d20b3c95a472b8e1e1fd439552af902a1c0a087d2af1d1e043c0c78e1f039a071476c8e77258a4b1e3188276821f3a3c95786ad0d4e1964326864505520aac029819102be4b1471f8321059e06fc0878d8aa58b09741298e3f1cee06e474747fd90321ff2961c6a70d46065e0418196a5830fc41ec523b810a48ea95fc6df0e591fae40b87eaa57b1a9c35292bc832f0964100418f831e005c0cb52bd819a050295dc04d01314ae635286a3081a102495bcebd24a63b1295ac6a7015e0c82959c06904ba4ac60af81a6a55f4abc6c5806525494abe955864d0c8a1a6c95585ad1d1e06fc0e58e3f1c3e4ab6034825d02be06a2955d2a9253d4a969528072a5531b14953c6cd15254a9635486550c8a01240258550a5470064016818ca543012c90f529f954e1b245484aa3954e1b1c551529d8d4e1a9494dc08102814a0e9418760a533199c25f869ca52f05a40b58660a52b041c167529382560512948c8090e9f205c3a7528d8cd24a32947c67b06ee120a946c28305554a2e34292898cc61a72943d23f005d1d6640c8758a50b198c14282aaa50720643a652818cce0a1407882aaa4ff10d4229527d89de1aea400c8010c811f0639087a9901a1ea238fc7c110321c7a93dcf5b1e7e0b847845279882e02d293bc2e524eb1f243e98766a4e71e94938c8190f811a6633185af0d311b8624183b50f6a133c37087c4a4df120c936c7a50f6320643d8452f8a5e1982935c7210ea320343a852698d8a2a6a933c273016914be014802b0a5d49960b7825b03fd498e12c81fca4c3095c0ff525f895249762198450a4b70054015836aa4b3058c0b09250a4af020c0b0825903fd49560b0821b03f9128619e84a0a4a7021420d833d07b90bfe353830705fd494635382fea49f1084926c4950a051dae409876aa4970c2c35d524980d60e2c3438388a48f1e0c922c7f50e1d490e18282850551490605680b1005d48fe0b181650cc148f6035841b071148ee20e83dca4731a0c2825237884a02d291ac64f0cb61272919c4170a0548c6264921d244d1a8633186a0a45f105c216522d8d461a9c604522b8b7616d4340869ca453039c0bf802e8943021420d83d489371284328849aa44f36042658d84a433021419b9218a44b1054911c06b066a0e2a910c4150859487e0328072a43b105c283521b80ca10541c5521987d6104c1ea5217882a0e2290ac18b030600ba909c16703f91f5e40b87d6a423035409d51eb887a10fc01751e5a3d647942ae9156a41f059c12b81aea41b13dc905c437099d48262568377074d) (ReplayFast.packedGroup 6 0x195c326837509461a943518e9b1bae3a7c6d1848125824e8466753ad8cae19341ba84a30d4a39146e78e551cb612043618cd4a7234b046d4537b9d36368c26593909b3739546cd84cb26f530e60378c38a7574c5c74a4003800601c29d4c00b07814dd636193748dff1bfc054537785c21a8c3539376a74f378c2658ddca74b4e9412282471d26003474f53a5a69e3914726800d26e14e7e9b8939ea56f1a9435192b6a7471a943518e931d36494c2658e94a6674ccc2658e54a74316fc74a539f9c8a091c74f539d87be0f629cdc13d1bda37fa1e0c5bf07814dc61229370a6d71be44028781065a00b402e839726d60df29cccdf500720e5c0385397818603ea9cac3dd1c9d4dde2df86bf18110036351937680170914170800b001a04d41dc81eca727494c760530ba6163af42038ec4a7234b0474a538fa6f208fc722538d8d4a1a8c204840d1d2a4e2e9298e92a7134e24125824d1c554e2671f82491d3d4e1e9608daca70b0e3c21686310af94db62ae936ca7071b0c1708314a70316fc5f253178b7e4c5a9bfc5bf1c891ffe40b87ff0c814df672d934d1c3d4dee9608e4ea6f3091411d8e60a6ef15dc30d53758b7e3b029b9c05d00720e8c0385371849a396a9b7ce45056a390a9b6c39706f94dae2aa81a8a573104495c53698c623b4a18bc6c3062d4d9e3fa876ea6cb398415d8dd0a6c7030c0a5807b05c20aec09780f926c34b6c38c52cb801e02a496586d28e7b1f3c39e4e098d461a9c7048e4125a3020c968534d82c24d329afc16104654d761278e208f0f1dcc3c3535b80fe1a8c353821904014d66948933aa6234c440545357809e08749aac16103194d4e37b80a8a59b0b8405492cd025d4d4672082e11cc14d3e0418ac2a69b1a8c3538083042e080a9a5c6c51a7d4d26029815f03194d1e02e80b7011e01c4373c6e70de103e606180f8a5ef1b3462352cf886e13dc26852b189ee3472745c0690f8536be03d81e6961f182432a864d1d1504f6964813c95871a8c3538ac28d3b1fd439d413d827a37bc34e8daf02324bda023c065008e01ca09ec327027a196432682cd0d3a04346d746f38e7a1f3c3794b018ae60e3a34ec13d1be22c0416d8b0f0d392cbe03f8223259d2c3e6f886590c9a047c08a8d5f059a07441938dee8d3b036435586450c9a1a8c32b846f0d3a32fc06f8a0c9603036432c86ad0c8a0aac3518b01165e1b145984b018d4a1a8c5878b310c8a193434e84c31602141427e8dfa9587059c12b8204915309440d3475d83b21cc63a9813f8ff61cc209ec8a90d462b0c3ae831113161a94353813d15861d74188813f2561380e7018d50a5631ab432286590d460aac6f882d51661489e3268657130f128c08a849891531a9435186a7175a2e34455813d173213e490e8dfa827f1a9435388a90102031c09f48a98eba0c3c356832b0eba04646af8ac3115237c40df81cb244d22a63518987062222a2913cde90f8637aa561d2272562372c0868ac2a5631a8c35388c50d4a04f2916c6290c2d2b0e35386a30d5a191432c922d05562b0a916d2270d461a9c5a282d51ba9489e35186a7168a23143ae82b50d4a1a9c09e8df08f870944958475d8d461a9c3ae922d0f862d123aec75d0d462eb43648b988ebb1d743e1c6ad0c8a1a9432c86a7244e37cc73c80810f86050406382aaa44f1a9c193832104ba4b249138deea66b4b246f947c38d460b543b1c6c916351d8640b87c28ebb0a0432286550d521a8c9a38d510ce60b6499a8b3105ca1d843b18819101a1d343ae829d057a05c40bd819f1a7635142a686cb0b56353a99ac6ad0c8a196499a53478d46262c3528d0d05021ab432286590c9a1a9c9a382d50d3a2cc426182ab19de141469580e709ee04fc6fd53359be24cd415553478d461ab432286590d4e0b943b088190e9a39e46f8933506420aac12e8253166238a472f81b105394d1696d8738901720344055343821a0b329a0c6fd015137566ea86dd1be11e9e40b87a6a67f09f414f533d84fa0b9299dc27d05394ce674a840b1d3d380e3668d2a9bf31a8c13084190c4a185a381c703102a1b926f6cded0b7e37e2542c265150a1b5499c81b9038a074470192f51acd4ce61328a850daa38a40d881bb1c1a4bd46b94a858cb21934353826106422a1416793391c5206ec0898d72a67306e40e881131acd489e6f581b91be139fe9138d5e9b9b3a1c0dc8e38950b1a9c13083210d460b1454284190c352a1632686570aee15bc97f84a31b9a4ce45428a7d09023aec0e98e7e950b4bfc99c86570c9a128c322869b0d4a1b1454284fd14f54ce674381d31da54cde20c80b4a66b031c94e532d88260f72992c27d26491cd640987349b2b4cb46ca8d9aa6671a943518e4f24a63932998c6a50d460f646d283df00660242997c8050e514cb6107820b1c091b9e40286e6a6571a943518d8124a635fa994c6a50d46102c2078e3524a638ca993c05f015248c40805325853a4a0c172532390321d82990c0bb01724b046aa4da58d4a1a8c042925307b20fc46d24d958412365298fc6a70cb219341678320a63b38d42ae8eb08ddf2054377531ba582366298cc6a50d4637ac6fc855d24a637da3fec6410ffa1f5298bc6bd1a194c560898d6aa627205439b524d88424932988c6f510261bb2987c07f008a0262986c6a70d46)) (q (ReplayFast.packedGroup 6 0x1a9c01c8e9b0632395412386d91c72097419082b1058a4bcc97e93a68db300dc1d9c32702510c6635186a701062b0c12c8e39040a05840da8e1a80733a8c01b8ed500724d3c9bb8e5480733a8c01b8ed5081601e40a6805d049a02a437b88150e6e38e401c8e550b7e0b840ae81ec807300dc71c8ea31daa102c03c814d00ba09340548039025306ec738403981061bdc40a86d30dea204c376803700f2017435186a7049e4d6c10082051b52081c0ab80331c9e023c1d98129001d00de75188cf006e00e436c8319016e4dec5efc25d06a90c6601b8ea3119e00e436c8095048e021495c814f00f2017435286a301521bd440986ed17be1b54730831926f5098e105826297bf233c01c876f84a20d5236cc14f00f20b841aa825117be0d5412882452572017405486d90df61b0c9c146d9a572091402e80a90dea204c3768e77010a1a9435193870633082c2098263a73a393a01cc037119e3a8c6ca803904c602dc9bd825317bd098e75188cf006e365401c8095010a1a9435180b307ba0cdc196823924a64ae40a7807900ba02a437c88050f02098c1298e2f0db2157471281d11c51098e751809500ba4e8c715936d1d2100e604286a50d4602cc1ee8337065a08e432692530caa16140ef92b9029e01e402e86a7061e0b841318039015202dc6d293870d8630142ae931a807308e432686550b0a053c35186a70df61fd43b780390d860c646028c090be230340cf8e330aae18c471e40398df61fd43b786f9100a1e0432686550b0a4ae402e8e3f1d7a3abc01c839709fa0dea6cac8cf06ab1a8c352808508264ef201cc6a7180a067c18c40379d4600dc01c934f1c8a0c9c36a4039806e00e41aa8259049e38ac0dd8e6086ab00e446780850d4a1a8c3538e80812b043c74f40399c4206fc7214037919e021475192b9029e01e402e86ad0d4a1aa43518037016608e41ec83dd07be00b400c832d066e02549a78251266639247208039072e02ec6cd80a9010e1bd411988130dda1ddc04983551b2a14c40c84095919e021435286a3006e02cc1ee802d04721a9c70f824f040602545efd2c11cc902561038ea30c9a1a8c35288cf24a64ae40a786a70cae3ab436192c1012a2fd427b898717bd025603c805d01521bd440986ed0d46021435283d907be04ac04a93311b3236742ae8da69d5b38fc0dd8e769c3f3a8c72d8e1f016e366a01bc8cf010a3a8c95c814f00f2017435286a31d5a00dc034934f26664dc40549219082639249b583dc9d5b021435186a7016e366c102801f25c500de751830f27121a8c35288cf010a4ae40a7807900ba1a9c05486f510261bb401b8e1f1d030814016932c9c9f00cc0494e1f8d863a8c95c8079029e0c3c9c4805d01521bd440986ed0c9a1a8c35288cf24a619542c280850d4e4ccc710855d180a04ac6cd841300664e740484037810a01e435286a30d4e396c1008205040e00b40b083db1c3e0f7c1f88037012636b2467c4cb119e393c74a825d04a64f1a727c4cb1d5a393c46782391d463b1495c814f00f2017417086c31d02094473580bb01521bec9c1c7f50ede0c52740cea309963b143618ead1c9e0b8471a938305663a029c1c30f0cb2193435382cb16953ab646784cb049e39ac0558ac32789369e05486fd0f9e1fdc30f8600919f3a8c2658ec52572053c03c805d0d4e4e3472782471b4e233c74a83210562385c05486f9100a1c347564e1781764f02467ce4f0d4e0b8436188d3119e02d26d3cea309963b149c68e4f048e4ae40a7807900ba4e0c05480bb016e39ac6d383271d2a0b8436193bb1d0209dc11181cb1c2d4eee20a8eb10d4e18c45878ec30aae30129c1cea309964e34727814f00ba1a9c37c88050e1a4e0c9dd8e94a7071bec3fa876f27063b129c6c4cb27194e0e123814f27054e3635186a701064e329ddc32105623ab69dd8ead1c694eee0df8e80a71b2b0c1028e3502c206d470b4ebb810a107c35286a327793a8e7518ebb04aa097c73881bb1c713aee20c8ea30d46185c31486251ce207547694ead858a03e49d34ea3a776097c12a8239016602ac265814f271a01e435286a32792494c1ec92c107d60f741968e65279618949e18ead1d460e8c75d4ead873a0e5c75653cb8d4618442aa86d91c5f38cc0dd8e688db3017420686d91c5d399605d80b71b3938be02e878106fa0e5c71781bb1cc94f2612f8255278f39ac9e2c1bb1c694f0e3538bc109f22eea9e0c3271cd54ee635186a70106081400f9395810602d2000c00100e14e369c69395015e09849dc8e9aa72b4e5474d83271ce2074474353958d461a9c17093b91caa007c00d8204a71b04ac096807900ba4e549dd823904aa098412d937b1c8a4e3473080b70066082c988808ea777106435286a327764efe04293bd87ba008405a53bb88321a8c30b86250c52132c73581d51d854ec61048a84a72b132c35286a30d4e0b849d8801f0036008405780b1040a4e529dcc2e11caa4ede041825b266d4ece13080b4a763132c17093b12666020c12d93b31d624ed620a80b4a7671a9c04186a304b6081401686a5083e0f729d8c2e1099604ac096807900ba1a943518375081a10649d78e4f1b3602141ec80b7006602d41ef809104724c429d7c4190caa193435180831586096c30b861b0c4a1602006c6a30c2e00343148e68a743) (ReplayFast.packedGroup 6 0x1064730814d006e01e402e86a50d4e08fc71280a90dee1be440a88050e2e1c341318e69076636549a88eaf1ce1098e0058e61029a00dc03c8375275e39049a88001026a0e6c06080c304c536e617082bb167d367e35286a31b3d36a60e881bb1c513656352850b092a11dc6ca4da78ffe1f8a684c3750c9a19542c286a51cc2389473b8e711a0b1b0c2ae8d06800301e402e800b26f202a437b88150e2e1bd440986e303be00dc9a88000999f1a943518d111a1217dc68245fb9cc22b0c73b42639ba239bc0888db8801700dc35286a304ca002c034934f04a2098c2028ccf001a369c04a80b5128217ec49c4da7a57200dc6d48e9c999f1014128837506aa04a4985426384c60c9c3b7d2ff0265098e1938263001609449a7806904ca00dc03c805d09fe00349d280a90df2201438689370ede333c2fe4937812a0d5449b80b4999f1a943538da68bfb1a9472d8e450d86250405a44ff882e106427f85fd177a2b0c74e4bbd882a3a4a561c6a50d4e0b843618be88bfb106420a8ebc89ff10547264263801609449a780370d4e13fc19082b1058a2ef4094810f158617f46cd8262977b13fc00582510d4e0c8416282b1269e00dc20c810f158617f420b82628bfb0dd4326865709ea128c2fe4ac389fe002c12886a706420b149a7803700f201746e78355048e377405483c11d5a1bda2fec0790d4a1a8c0618481199e33542fe932689ff002c128934f006e01e402e8ac302524e7c05486f7102a1e4c5de8e3900f20174005934f04a22b0c094939f015201a401b86a50d4e13fc6d3c2e1117a02d2561c00b269e01e402e8ac308324e7c0548da7082e3a6a6d3c6f7102a1e4c20c800b269e105c0014ac3801609449a7803700f2017420c939f01521bdc40a879315862ef6722809506aa0f0474a4ac380f2017405480370d4a1a9c91684ff8df61fd43e680370c8a1a943268ac30d8613fc36786cd1a22344c318869a926f24dc74a476f84a24d3c03480370d4a1a8c3538e9d0a16369c3b78eb705c22f9445e85bf177a3ac275bc47700ba393424a93971b9d3a7635286a30d4e3adc72a8ed524a60b849c08ec09c731bdc40a879300164d3c97f8003806e01e476a8e5500063b041e0c3330781098e1318e548e53343467c84fb199d04ce0a6814f1d35002e19380370d4a1a8c0058133080a04a499c8729271504ce00581331c2b4bfc74d4133801600dc35286a3029e04cc09480950e523a4c03592531d2a24dc05a824f1c2924de35286a301064dfc49c4729812a38ac35286550c9a1a8c35383750aba161449a89371a062f8c68380b50be6093c6828e4504e207845404133801638ac01b807900ba1a9432a864d0d46104c20a84191d2a3a4c2c29389012a0ccc2ae80a91a06341c37c85f3100a34143c0863106fa0e7474e400b806e1a9400584050a0e101435286a302664ae476a840f08164e4c7544133880a04a2005d2ff006e1a9435387290252002c71c8e3f0d862fa449e8941016a0b849ae400b829a01e402e872902524e2405486fb0fea1f3401b86a50d461a9c918837524a6002c09982e117ca4dd45f4413380d64ad4035814d025200dc32a864d0a0211dc9c2400b829a01e402e80a90dee20543c987370e2e00dc35286a715864adc170815d00160eec45e813303ce0f7c0468207013e36b2918c0370d4a195432686a70b0a3aa4918855d126a2f8c68382e125e71b0c95ace331ca91ca620c93890e5210546cc4729829a01e402e80a90df61fd43e680370d4a195432683750b0a1ca471c8e3f0d861404683837718751ca60a6807900ba02a437c88050e5202cc05680370d4a1a8c35392310aba2f8c68382e106221b0c72a9303034148c601b86a50d4e3b54561922d85c23abe3608be89d5b20543c943d9810a0f62000c00102693aa635286a71d6e3af43618be9127a0b847268e33849e4e5270ad3171c89140636185009b3300dc35286a71d6e38cc75e86c317d20b84726934d036a385218cce2106323662751cda30632391274fc0a9246203ea748c2c506413a0635286a31c9302141ee4e3da56a02d2600c6a7261a3002717c06904a202d270fce5b063236b26cec6550c9a1a8c6ce4e1b84be3aea6e6c41d0a0d36a635284050a0d369e3528da50a1611dc02e93971d7a49346f34039829a01e401c4da58842109475e4d9d84aa185c30d86270b01366e35285069b2b01749b280ff1ba12ef621080b4806f4bfc01b4ac39cb6020c5618e3f036a4df211fc23f049238921d9c25b277104a63518255245900e606182bb264d00de7518037007204a40018e9b064e39c436a8dcc84c73b54123840f00f2017435380a90df2201438683b31c72097419082b1058a03e46f1400384c601e40a6800284c702dc9c840039daa091c35186a524a63adc207808500ba02a437a88130dda000c73892c10826098c6d440038d461a949298d951daa3adc207824700ba02a437a88130dc61be440287810ede3b5475b840f00ba38e42ae800306f904a601b80391caa02145618e39177a04a26cac6a30d4a494c75b839724323aa25dec24f06a900e675180371daa3b0401c80bb016e39c46d483271d360c6472a85bf05c21a8c353806f1779233e71c8ed50caa193435186a71d6e161436cc55d17fd0c66127935a80733a8c01b8ed51d82102c03c812300ba))) (q (q (ReplayFast.packedGroup 6 0x19340a082d3006e4e6c18c823f00063a5471580951bae16fc01882b71cf100c635286a30d4e2d145c6812b1381000e32c864d05a604f435286a30d4e0b840018e351bba3b14030815d01860aec5a58b450d8617dc76081a10842142c39684770f9e1c4408040038cb21934169813d06ea000c1aa82bb26ee379a001c2e10d4a1a8c3538893112e2cfc5a283b709960ecc2df83b9018638fc76a8da502ba142c23b803902021c3c3fa86db0e76003c0f380310112081c001423f863200dc9cd864d0caa1a8c3538585047e3a547158e93012a15742df85fd17fe04ac503423f8c9a00dc32a858506324e6c32c814105a61a9c170823f1c6a3774762931d05762d0a11fc319006e4e6c0a092ff047d0d569bb8e3e847f08fc0328354863300dc9cd86590c9a050416986a51c8a38846e78e5b05760c641ba921d0d4a395499986c317250c6672d86550c9a39342c283190d7e2ea211fc6590c9a0b4c00086a50d4e359c6ae8d771cfe36e20a0c141006e4e6c089823e86ab0b8435186a706aa16fc60486c3119d0d5632686550b0a3af476a84cb06aa1a9435382e115862f8c71f855b1db10d5631892a50b6908fe00086a50caa193435186a71ace35dc6c08d8b05c216fc5f28e7f249a161436c8d7e8283000498a413d827a09141218e2a827b08fc72240f78fea1c1a006c4251b390006000800d17be03da000d2c901ee4d3c00084ff1be200dc0e88dee81ef4b241aa800d0002196432686a704a60c8416780f70dba37540df8dea801b00340009334801b003400086a506fa0f049a7813d1c3605046e6800a82831a8c3529253010a000435383dd028237da1eec6a30d4a021435383dd0282000402e86a51bde372c9788dff0176103c05486f9100a1e042098e81065a0cdc6fa839706f611dc240850b1bf50f76000805d0dba37bc9788dff0176103c05486f510261b8c2098e81066e4e620a0c14100564cb21bec37d07824d3c96484fe87670ecc6f343c1801a4b241aa437da592106400680010d4637bc1be825f0c3615bc0ea8dfc86fb00341aac0011bde00040dd8dea827b4de49c78e40801b000409e86a50d461a9c01b83551be602540408141005600342df932d1d2900361aa800d049e39121aac03706fa4d3c128835486fb0f0400086a50d461a9c1be85fb010a494c1ee8df7005605022fdc37d006e0f0496480011bee13fc0358e3286fb0f0435285070c9a00dc32a83750b0a4e241e0800100ba1a94351800b0bf60ec404283dd00560cb419b929d1bea37fc6fd9319072e103c361837d12fa1e0440286f9015202dc9608d928bf700dc1e092c90c9a19541ba8585000237fc6f58dfb09fe1b0c2ae8083049e25ec05a44ff80024e6a1e0c3c1016600dc9a78355a592000409e8dff06aa37b21e0c0b306aa00dc9648001027a37fc6f58ded269a06d46f443b38b7e373a18cce5b0aba388211fc2491c4104a63be86e2806f1064094400d80021a9435186a71be6391404092e90281002e0a881551bc61b746fd40018d4a1a8c01b80010176002c18c8e6500fe4b0470b83b3021e00347348415047e39042df8c388767098420c8e3c86330c9c005c001017600dc1d9831900164bfc2fd8e70801701e401b8001014a0c641d9800b012a13fc1288069126e2ef405b83551d2a0f043ca88050f024bfc9d083331d360174037837b022a11e474c400b80160c6227fc319006e000405b83b30d4a1a8c27f92ff1b46025474d92c1275517f671580950d4a195432686a30b0a3a4c2ae8d0289ff0c640ef803707661a9427f83750bfa2b0c90e8e9c8bfb1a94353803706320b841d98be9243a1b0476a44ff8d4e1a9401b831905c20ecc32a864d0b0a2f8c1d986a5006e1a8c3538be517d217dc71f81bf1d1d0c6600080bb07660c6497f8e611cee1bf47384319806e000405b83b31c3e4bfc751831900d24d3c1288e550bfa1b0c20a84ff275a39543529227022a335423c8e528633000405b831925fe0ecc70f80370c021b7c754806b256a1bf63618001006e1a940378c3a8dbf1a9432a864d06ea15742c2893525e6341a300c03707661a9432a864d0d4610542c28d990aba340c68386010be61b0c1ce9369199d18063528c368767000405d841902520ecc730800b85c2000401b86a50d4e01bc5dc40018016000430086df021e1b5437e81bb26511b7e3008001001601b435282611bf23aec90e86df1cd6102473846fda57a39da1d9c3b31c81000600580010c021bf436a8da88dfb1804000806d1bf21b7a37bc4190c2d180600582628a0301a458042638d5a0caa001c0991b590006005800100061b5471281bf1cbd08fe12c93b8801b1b547128e770d5a1a9432a864d0d521a8c35383750aba16146818be3036a00340ef85bf03c239ac54092c10465003672082591c11000e000800b1bf239d40eb8e5e8003002c01b807900ba39840a680011cee093405486f70df21bec37e8815100a1fd43e787170e6e1e4c38687cd0fee000c7348d9f001a4d3c9d48e40801b10540358e611cee09340a680371c4a365473885010d8611dc910861d0c0215541c74003801639840a6807900ba000473b824d01521bdc40a8793006e1a94006934f1c8217ec90e8002801b4bfc6844001801639840a686a3083208fc9a7825f001a390430b80010c4a0e7473a423f8016) (ReplayFast.packedGroup 6 0x2ffe20a842897cb18ac35d4be387fe026a5efc33506d52ef6016836c977348fc0c848198cc61aea409d2e70e010f76130861882670f740dc81b1102604ca40bc2df0641205627886ba8463108c911422d84621adc1164229809e08a404c4813a5ea4402406c54706dd1ee63dc8640900b0ffc35d480387fa0272400c33506dd1bce2ef82328dbf00f40ad808f0de607a219dc33b06721982115c22b0dbd0f7640083dc8eb30a7415e87590e9920068a381c525ea4372189c31303d91cee0a182d1818208fa164c2c90ca60b42189c73b26ce0c4a005c07700151fee0769228847f091411f47f988124baa3fbc077268d1fd603593b48fdf01dc72747e5800239fa038c05d00e104be03c812e812701dc04941e980f607a2098c079026104d603c813486ff018c1bf408f80ee023a1dec07d07790dee031837a8703018c1c041a180c20682080c05f020103ee02f80fa81fb017c07e40ff80be03fa1ddc07d07750efe03e83be812301dc04841ed80f607b20f5c07b03d51f6640688008fa720343f247b5901a1ed23c5c80d0f151e6e40687d88f23205c3cd46d7900a1b5a382c8050e091b4640986d08eeb204c3c847698eea1da23abc7750ead1d263ba87488e671dd439947278eea1c9a3e4c7d30f911ee63e987b88f5b1f4c3d647a18fa61e823c7c7d30f1d1c963e987248fd31fec3f747e78ff61f9a3cfc7fb0f3d1e363fd878c8fb71fec3ed47e190321fa23e7c8190fc11dce3b987f88f7f1dcc3df47bd8f9e1fda3bcc7f50f791b4e40a86d28db720543bc464190061902007c6db001d1b5e36b800e8da71b4c00746d18da2003a5c6c2e1029a09141894b4b8186017c96f4501882a1402454c06911512d16341929896870c149424b3f860a4a02580c08324c92b0e04192609553020c9314a8181064952503c06b242d0f5604283d4813b01fc04e454d8cca1532156c6690559069e03481a687af02141eb43db810a0f6a2e8c6a30ba106be03481ae835701a40d541a980d206a20d6c06903590816041820483fb020c0fe41ff810607fa100c0830401270604192128407020c10142fb8d4e0bea237c66708dd139635284e48bab1a8c2ea44e78d4a139a274c6a509d1138e35284e2871701ac1c5410b80ce042a04dc07f0135027e03f809e8a9719942a545538cca154a2a7c6650a9d1546332855088eb199c23a44718cce11c2236c66708d911ce33384728ba71a8c2e945d78d46175a2e7c6a30b9d0aae33482aa855f19a415742a98cd20aa234dc6630d351a7e331869e86031a9c18042fd8d4e0bf217cc6a705f124de04092108277020409d4139810204e2275c6a509d50e36035838c871f01ac1c7438980d60e2249ac3b1022d233e000932a8d331a0434c48938cd2490a3e6c33d24791f0e034920e8f2700046c54781800236123b8c0011b051d160008d808e6f00046bf472d800235ea38dc0011ae51c5e0008d6e8e2b00046b5470f8002359a386c0011ac51c260008d5c8e0f00046ac46fd8002355237dc0011abd1be60008d768deb00046c446df84521aea36ec261266d1b66290834686ab081c1aa469d9dea050c77146458a5600ba300c5dd0d7517f63a985fb8ff61d1227fc30b045d0f7679981d1228d0f062f386ba877317ac117423f80f60534170823f025d0ede97a910e8767046482a4391a5ea439a07cc14d00c20aec07c437d809e026603f809886ab0a5c0c6431980d60e4211fc23f03d9098e2838509088213a211fc69d0e35079e3e78770827b06e409e41418d720caa09ec1bf1ea104ce8cd81bb1ec104b60969075056a451a096c2bb0566422a08bc3270005035e409871480074b2400140a98d8a2d8a001c2630152000c9a78037273502a606b80030152398473c8117000235dc03492f8822f071470740a9800202a46bb40d784c6000c01b814d01ae045c054c0690cb2193496c8017015222a208bc0011b024ddc6c540d780064d3c00086ad0c8a1a9432c864d0d4e35ac06b8e050226373c08c805f01864dbc07c8e4305520b346da870900820a6c4098aa915621c0409580e081af01a432c864d0f8602a608982cc812b040c06b408982be0642001c00304c500e604186ad0d521a8c35392d3040100c637d80a8801b01849b140038d461a9c0018083049e081400f93b50006020c35386a3049e081400f800d016a00dc6ff8deb1be6196432a864d0b0a37dc2ae803105a6372c15d8ba90d86105c6fd4031801a00e46f9400d8d4e000c3518083049e081400f93b50006077c0188ea3269a383c01e8e2b00c200dc99c80951d2a01e435386a30106093c10281571d260ccc2ae800d1bae030c00786d3102a1dfc9758e14801b00046bb80030d4e1a8c041824f040a007c93c800c80631a9c00186a30106093c102801f276a00c2039c01f00e500c635380030d46020c1278205003e00dc0188073802e01ca018d279006100e635380030d46020c1278205003e49e401b86a700061a8c041824f040a0034018c64d0caa161400086a51ace362c6bf8e7f1a0a3612006c029003e196432686570596042c08b849880174c4404940038caa193435186a70006002c9cd814d029604cc74a8e2b1c8a02546eb924d0b7e161474985fd0aba04b45ff400b806237cc0a8800b001a372a018c14d029604cc6eb800da49a0032001d2f10cb2)) (q (ReplayFast.packedGroup 6 0x17742e847038742113c38180709d2702fc0618f948e071c0c0714e8f80be3a7a097c0bf0286052c097936101f539fe02b802e9cf3149c73bc6890cc139c62a885e70bd20272039c0b300e606a2737c48b1cd710841c7437388360dca734c31b05160be2732d149056a41da730c5130a6d397e21984a708a5396e3e787d49cab03c41554e538d0a393e2d8869a92fb1104272494b92fa1b244a54e4d887611b2540c25b150139162ec86ba86e70cf41c5436986d200641b94e43866e0daa6eac5b11ba939063ab829c9c7f19742a84e3d8f3e0f9271cc4ed087611ba71ac28524a1135627e84d49c5710ec2394e2586c211ca710c1071c3f1a2c2514e1b8d160b3270bc43908e10ce632d854d0a96015c19c836a9c2b10e42374e0f86121aea704c309055538163f087409bff0d842a84dfb8d16041c1664df78be617126fac51f0b9d37ce27783cd09c537c63458107098212726f7c523005d37b62918521005d37ae21d84e29bd309c405a4de7860e1aea6f1c0df029137763a482149baf07d42e84dd58a3e15326e8c1f505f1373e13e82e69b9b05840ff4d5d80fa01dc1f24d0980fa01ec6e5412d9aba04b468491528f931f246dc4dcb8a2a171a6dcc43509a536d612c82f5064136b600a818c9b5313bc2744da7866a0e226d2cda70ac1368e028809a9b3f368c0a58d9e9b47368c83181532199368e0a8814d02aa419a6cfc14f029a42526cec05f09021fe492381008ddb4b9c3764d998cd219940c94d958a4a173a6c9cd9323520e848d24d93872e0e6c8d34d8ba02615748054d89808a026a6aec12d2125342615d82b7236524de06681388edb17ac201471d89ba24da380c2b525f519160698285027118be0a882bb25f50ede06381388767063c0c8828705550e4619a84951a110cb62ed8d5c848b04e496280d509c508fe13b80b3085504ce296864481c30d0419f8660814701ec12292cc801b04cc070800d014608fc7a380b71fbe06d46c4423f81c20e44051c00d014602dc070823f037e3fd2168c33b06d508fe05180e1026606d40df871c83db0ca435d40f9882a0e2a051c0e101463c3419690be814704cc19380f901c200340518119021a07b207cc0e102ba04cc00680a301f20b4411f91b303660eda168cf6f05a23bd207cc3b301f218bc0898ee28c5f2cbc089862e81f305740f680f902ba2cbc987820703d21ce496d870081f3400c07c8fb683db05747b78f0101f30b8407c934503d900363b6800d01c206fc8c24d89965e439a6b5c3e31aab1e843aa482185060aa23b6c00d1e8e03841c8d18503660e42006c133064e003234ec3350922281a006c00d0d3a03840df90be8e771b9c048469d801a03840df91b301c2090c0ae82e103da1ce496d80f9026600340da81bf0e3a1a7408681bf21151a7634e8ff48e3b2cbc88046df8bba175234ec73b208d0036099832700190cb60d9832c86f3004c90f43138a3e152a006c0e10266003486483131e190cb697a909e86270c4c7e28d5505760544196811920450cb6121815d00f6018401d80bf25f61c2c38892450da64afc018832d034210141bc85550716433a189cb2f213e06cc85f400d81c20c4c0ae83b30d3a3dbc39d800d0e391a7612186df0d3a0eda39ac2550c4e09da34ec15d0e76003439a43b3810e090c0ae814307663dbc34e82e103da1ce496d80f9021a3c021d9c3b30486057417081ed0e724b6c07c873582260464810471d9e02043477a423f82ba08fc00680c102264082189c31301c2090c0ae807b00c21c747b78ee305c2053403f81ed0e724c4c96d935301f21014780806701691c76070824302ba04cc38e900305c207b439c92db01f2044c7db471d84860574597930f040e07a439c92db02261c0638080f920da06cc8454701a12635ac8d9431381c204cc121815d04de1c048018ff505c2053415983128e032cbc987862f9e3e06cc7b040e182660c9c07043558c5e1aea0f5c0b30851038609990ab22521cd47ec83551e6600cc8a981eb048a02dc36f90dd0e3a1bb404886e300e2023c10380e120620534170805d00f236241948d8b05fa4d9c410882325c200c2070c71d0e02030439d80e101c6055c14b834b031a015c8af41eba15644a41aa8f330e6a3f6405b8133028640c46c490ab1fb2050c81881332252454c17082451b16451c3b681d7262645bc0f58207258d36268a9805d1b16454c0a682e1048a01e43b6936725ae4c4c01881ed1b12002426481349b172e34086812c9b1309548b88411243a45b26c2c63108591cd61aa8f3302662cbc86e81cb228d1c76170824501ae1cd438e800903d91c76170814d025d089e1138c0886ab04cc97290ab1fb244a408c903106aa0c9c8a94355828600ec060824505c2053439d812f02ae056c38c871d21ba1c1439e804901c20d540f54221844a08842ea865d02ca147c15581929b07094c93c4d818c32185c6bfc5250ba935ee197837a9adf181405a4133826644dc8cd8d6f027935de062810a9ae7015c1b54d6f826644dc8cd81b325ea43ca6b5c2b71695359e3cf83e29ac70b1c16086609abf098491b4d5d8a3e1752378c08f01c21c143784d598bb217526aac11320c9342621083888dbf083436f4d0584fa0b8a681c4f108dd333e805855b20211cae07d872b034130e607d8c37a48a003a604cbe50859) (q (ReplayFast.packedGroup 6 0x69c3658979115e2614445819f0be20b548a74e41920e02ac01281a7090a432472088ad12ee3b744c74e418d96390276ec2d9033e4532720c907015600940d3881b010602044bc88af033e44b485882e106424562483c907090a432472089770b32239a720c9070b4e164c46f490790361214864830b0d2602b40558085010639043408321120e169445789990b3a0c444b8832d117e261430b888b0be60b548dd4907815600940d380ad010a020c4c788ad132604b416c85a1062225bc483832d1306185c2df91ba9c83161c0558025034e121486480ad010a020c34d8edd131e1684720896e9dbb1b2c2c3869b015600940d38485219202b404280830b3a25c4720c32d0a3a185c2be49418a2a14dc464ce410fbd230606c82a0917f01fc04185e9030e08d244bc4c52511206e24290c911921b3c45f4485890a206c81a4853a00a22f240dc0ab0642206a423c5bf227d206e242889710a6206c4a0869b1dba230c45f88470d9e2322423c847002600942d888c1032205e40cf90d5056a435a76ec0ad0b5e10b24a0c8970d2602b405586830d02457c49992391176230c19088d3106e231430d85f7104e0ad48f0481b90a6121444b8693015a02ac40d92890d0224cc461832111a6231430d85f71281206e242881b206222ea40dc4c5090a208c44b8853108e1a4c45c811b00fe020c08f881b202e3e4c80e90190566082c80f83272035206e23b88bf015a021403f808101be21a418482ab0cbe3b740468143116e36a445e850309ee206a76ecfb51f6206fc76e4941a12e4244159907a926702b405580850106193c34090e6920f449c83f82b722fd228e18482a8890b44a44199031090922760bc853c890b121449086c9125d210e340869a890b11dc4518693015a02ac012808122da140c2428681035e0c8441b881b104e0c4444e812b1085209e8db9095056e455a242d289098a214c23b80ad22da140c451869301021214413890b120e13dc095881ba186419c15b90ae890b1a4c451916d10361a6c4299289094a11dc0568503090a20de41b893309fa259241bc4f709f625023ffc6250859121633f82810d2602ac03f8fb9090a45bc8a582b50642455a242c433010a020c040848520ce42043d981e104161ffc41b90870a221cd42eb516f81560adc15d8321236d3ee67fc8fb9056e3f6a429c0ab10a300940d3481b88ee02b428182810102214c40d884d10a204ac21a84f72186134483382b524ed45b643380ad010a02048b6826309cd45b627780ad0851457e0568085010219448a9c50909d5228e45186c9116544a6366908a8c831904887c7ad08a143ce2f086baa1cf17542eb85d90c3143763018632a13f427c3aa50cf8a6e432e3ed8752a1930c2c03f808304ea207a85fc27b053d42ce3de9340a0ef02b4042808120ee142427350ad8e9e4cea855c1792127145429b4867815602141908002906f219c41b508b8d8a2592836c59d0a6d41960f085c2a0af0ed42675005810a02042769004a0ab114c81ec29f20471d5c3d75005887613a2349c6930046042c818883392be1b244cc45678ace1982417cd990469207e2f282328d2720bc3499005103e20ca432c7db0a6920ce18780ab04ee050240fd005207a20bc349881f061e1ad40428083021a050441990550622219416c905703c224642e986272045415e0418081216520ce011810b010a02040958832a04702ac01281a70106020482a831110ca0b64811897f0c0624640f090b2a07305e473050238b2e067c8585005905e40144ab491991560c444c54833913a20cc81c8441091a13aa44ec94106222272419c4ed20ca0c444b284b51231207e845881e8d271a4c41950058d721ad403f808304ea08ca349c82f207a02ac19086929e1f02ac13b4867825624e2349c10d0d6a1ae4349886700fe02048114693810a020c1958115021a0aac157865d0baa1a4c787827512ad3c3e009802503211a4e04181871e1e1a4c36689508d2707848c6869322fd3c3e3668852905f045441749578d9a1b2c4ab486785b20b6c433482f8046042c83b903d01560434787882f0642008c0859077113a38548499004a07301fc04182e11fc2050c81c500580fe42ac836905702864012855c08120da432a787c0230216043470a903d00fe02040898833025642ac83290211e1e02ac0128081037e069c85650ab8046042c70a88330d9a242c85584b711b542ae03f808105b24082707c6691c1d427e3d68452a1270c444a0508b8622210a419c6cd106541de042808120eb110427446e7806601c437387eea0db241c25a8932a0cb226425a88a2a0ab1b14459503f8d064a2281ec023021640c481ac8cd0d8a234a818c68309864a22811d0b91fde050c8205021a09243040a18ff6a017095c0b381a89feb3edc0af88a90d120634193832905064d0c1554fb784a23c7a7a8c051013918d631a863b09053d1e210922282db05b40b786609e3f057c0d44f0d88160ccc2ae83809deb030c7474ee385ea04e276cc423071d3b5612781ff04ee17642e74ec58c6210542154ec1849e085c75ec16103f93aee75d8f57037e44f275dc1d30372074479c4eb78d8a318a754c0671d513ac628a853a9d5f40f481f85bf20693aa6035849a9d4708246d74e9f89960eea74ec577035d3a6e041825901693a6692984a11d2b) (ReplayFast.packedGroup 6 0x47f61d083a323f947ce1cb839d073647ca921c17d247b0a9491cd0cb0a79456e05883fb22b610aa91bcf8507263dea918c3931e9d48b60088098a453008400886670cca0dba913d3b10e2924d649a87448c6b18d42af52179ece0e547ae5047a08e21f4909c95b23531b144b0504780ca411c8d48ef0a41f1e0c98392452612001407d51a990fa46a490752118ea604fc0ed520fa08e019408d8f62a38f14742a651b78cb6193c24f4f579eae3ce28d9c5bb0b7214742a851a98972469e3648994a34b390409c45838b06193c2bf518d89e238528aac3ed1c81411e8aa80b1015e01ac034801f231a41146dd902d085a10a41cb839d0c3a0f7c821904d07d60fe43ff904717ca413c20383330496157438085bd0b7e40dc102830703fd463608d9155016202bc0358069003e45fc8c68e832292472c1cb842d085222943ff91c10c3a0f7c8ee83eb07f21aec207824b0aba474c1998701060616f42df8205230d4636035915501620e6c1d08e7d239a46f421488a507d60fe41318e41076d45fe8bf83a5230b0e6c8e7517fa3960e748ed516fa2de0e8c1cb91cea2df46f41ce91c4901b0084008880ca12b424484a516d80d601a48a281c320e618c48e7515789de455a8b4c4391c4b13c47125161879a173a8afc4770a11456e01080110bc617841b6513f8162008489f515986660eea77ac14b1de9455e00e813aa2ab02c403286a50a0e1e028a8c17d0a7944fe2f185d907ad44b6125823d1ed2189c7a550b1869e10cc858928ea22717842a550db8a2614d284dc433251d249e2778e0e921b249c2d7890ca13317a435d50818d0a42027a6d0db038e44d2781cf03094e12cc46a4f0391ae12a448e497b853e432c29a4967836206d47a948c991923982491c27b02f6144c730867d0ff9237605886830a11226e44f819f129121f643e806b00d2019c03288dd0936248c7c58f651e063cdc7c182b708fa4a2c44d492390fa237449186a1016201a40df81d11b0a44ea491c06700d6126c03491d9239a42348a5847d25121a04342890d9246067c44d48dd816240fc28448b18d4a02c4214927d114b02c421685e3085121f626188b1016201a40328509114a21f48a58f370c62074489d487d916221f40588509114a16c42aa806b0ffe18c446e91cd098a3d3246ec5550aba13147a691e0914b02c4216487d91621a5c05884c5098614244bd842d0042004400f85af0b62229446e890d12ce0dbc840834f032621f40bd911292f702c403480670042004421685af0b622374486896706de0d3c8e19161056e4262458d12912f6227c36488b092f702c4261850921361a6c340912f225a0ddc4bd512f925a1b2448e497b92f61b244a4512d91d61b2446b509b80d601a403391cd21360adc8b451298d0a1a6a7abc1b11ead449e1fc86baa1af0c1435d50b3a0464cfa858d26d08a1425e13a818ca12b01a40328f2b2262071c86a5091837606d487650878bd2061c71f82a8a10301a40338283059d41fe03580690b320ddc8b5507b8a3a1602839c06b00ca3d7c0dd9198a0cf0ddc1a7915ca0bb004400f8193061a06427a6c02100220dbc032905d20ce24344b3834f037206fc7a6506780ca419c2ae81b9037e3d62833c06b00ca06e40df8f4ea0bb01ac03288dd037206fc7ac855d1e9d1ee633d87b9251d1ffe05887fe905f1acc41745cd8b9617342bd50358d16038280fc32f07260dea80ed2410715406e211838aa03314942eb4fb58c1a14942bd4e9184ba3a421fac3f51dbb0cdc1ea47738182050c09844dd89ba4a6a39fd297034d1c061de85ff0f7a1e5a080c14b01860402135c151017e1c02133c0630aba01f42df815d04ce07a439f93130ee64d4c13585fe84cf09a413390b30bfd39a61b380530aa139963f487c69c870c0c734471f80d206a401280b4828f134438f81469c831a9c18186ba9aff10e4540c68b0cc1264e1a789838a2a14d231bc6370c7241524bbc34d0b3e14d2497c17b05421d4c3aa87db0f5a14dc31d8452924b147c1968a810b9d24661e68402920f0f8c47dc7a10fb9239e2a6854b00ae390a471c68b093122ce14480eb0559221e3f085c0910717c428b85c08ebb02140418d7e8c2b121440d89071c821d7430a86c71165219e8e38f69072e474230ac4851036241c720875d0c2a1b1c4bf461590360a0424289071c821d7433180ab004a069c1858867015a021403f80270046020c33e819f110e0cb42f488bf0c2a08d414a869b0a8e4bd42a0838b0cc210c444185f10a2e3692441c88311c60b54456cf2b22860e5c8a24887833e12147208887115a185624290c9015a02ac30a881b120e39043ae8025034e1a4c01380830d060c6419088e70d2e249448c88fb0be244ba492d07322b645448aa85f108fa249247dc08106220b84732892f20ba11f485448e78106020489690b105c24562456d0c911cd221e86488fa8ebb432418588ad12ee067c3ae888711f724cc473c5b50d35221e864896f12ee0c2c03f80831306145c44387d51cc214d40b882350bd623ec1a688e6910f25dc4c185170cfa067c3e785610bee264a3aec07f010617a445f8233046a221c132817105aa1d7499d4e41815600940d3848521920c2c0568085010639042d9832d117e185476e88ad12ee263c4c182d9033e3ec689291470b7e453a76ec0ab004a))))) (q (q (q (ReplayFast.packedGroup 6 0x3f1c7e18fbd0ca615742c2894a8b8b211447283df10be17142f648f380ee01ec2fd81770429171603e807700f623cc4c68d5d0f321e8c3f087490b8a171c10a85ef0a22145c0b8894b0d0216b434f854f0af610842458da691f31b244c848f38d8a2642472c07d00ee17a42f2886392da34243f887a107ce0d34472485b9302179442d461f8a66218c30f86c71311218e2ed85df0a6623cc3d187490d8e218a479c5331aba2112431c07700f6218c4b9888582fa0852425c17d110a085230fc8450c3e01f403d884b1a1237dc47948f782be069a479c8630bd225ca425c8450c3e1fb43cd86c710c617a44b9851510d9187e03e807700f6187c2e2884b0fe1187e03b807b11e6187c10948f380fa01dc442c74710971e841f2484580fa01ec42285db0bd217842f388f711f2212c4428df711fd221603b807b0fe61d246ee4845908a01dc03d88f30bd6178c2ee885512da25ac4428ddd84d2084a442c07d00f61d043f08df712e5211603b807b108a221470285e30bba260442f8d0902fa37743f94e05910a01dc03d88f9109617640be88f7042a381468448858bca17ac47c4845908a41b42ef85eb110a23da836c84b0bba216c442cd090a2a1fb43cd886c91030a2c165486d82f641b2422c07700f605f410a87410fc2342436788f10bba253a299c53324ca2212299c5d91102178443c8d090fe21e8403e80770bc621b41f385e5108a01ec3f9874924da14cc10a526d8bca21142f088790bb2220468487ed0f3642aa932c6c7111d498e18282f8a073163c81c526184a206b292ac029002a064a580c2fb06020c1c580522982be06aa90bc65d0b01478628f85db0a99475e32f82ce86ff0cbc1bf51d580a603d28dcc3511d6145fe33d86710cee352a8b7cc5318b217c462f4c538bea17cc629515b8d1214742bd51578b4a164c62b512d8b4e169462744dd81aa1372893c161032143c621d84e4a12b14a4017508f866a281a843c32106064942823c56d20352b0e0b38ac29e9b3d340dd9046a0bb15bc0d6504d861a421a7fdc5dd0a560f2c2e7499b9ff6266c0bd89a09ff705dc0bc89ae8c27057c0d746118c2202cc3094c0983ea08ba433c64f0c8e195432d9297101b09440d447ff89e211ca3a5c6490c86128a38cc43508a118be0c6855085d31994925421f80ee01f47ec419b889619820acc3f10135024e0cd815901261c4c3c3880d00ca3d74197921700ce3bf40348f2b016201ac3ff8867081e15741c08477090214247b24093816210a4406806502b2066c90b80b1085a01a479580671dfa087c05f862f1eb635c438d82e91dc2024c1f6832517c90ba61ff80b1064a3022049c80d00ca066c7b0840700fa0f7c10f81591eba010c197921700ce3bf405f80691e5635c438d80b100b6021c04988a5080610b435c912d0c6243c47a58f090172052c9a94159843e0194033819b1dfa02fc0348f2b1ae21c6c40680b122ae3b8401d904d07be0fac1fc8f61080e0ccc21680930e1618bc3a58f5b02963c241748be506aa3d9c0de8f4a812701dc03480651e5602bc02d801f1d5a1bbc3698719077a056479f85bd1e3207fc1038217012602e47a5474b8336019410f80691e56019c77e8d71209a20341f580bf0c5e03ec7ad847708fa12047b18f6510fa48cc263843b1b520ba4458419b901a02c4035839d033602dc3a5916f1ff60ff4214474b833602ec05b880d072e1d2c8cb91571fcd1d2e0588d84833720341cb80b100d601a48bf80650e360084008922922b6066c3a590950a8e0db482e91268e97456c91480b1015e18c4215827707f2492a0cdc80d073a02c40cd91d7033b0fac214419b901a0e7410f8069229a06ec8d08067211e02fc01a807d080e0ccc0cd870b0c5e46e20cdc067211e01a48a6805b0da606740cd874b02a246e619391b8a31347848ea85bf231148b60338120a2db054c24080fa901b2034058916d085947f61f592191c720daa8abc01107fa026a750c3a31d4143c68ab8be4a08f06d4878490d860604e2406c06b00ca3d7a38cc07b02ba1b4a382c68b05a5038e01d814301c51bfe382871885d30074174813884cf152c11ec65b08e5087e058842d08522434406904700d601a4033806500b6004438d8d711ebe3cac77e8f5d081a485c0a98481065e1ffc318912d10ce3d2c2ae83810f0e08f47708be307e22f947b0922d04ce087c79f423d80ee08f405c86fe921b47f4486806b02364112926c20f0125483e28e854aa3fb0e5c40680b100d601a48bfd16f228610b431881bb232d41360588428901b02c4406842d00ca01ac8b68f5e9e1b1ebc3ab82a4901b0194486880d02363bc2406d047081a0084008904d06d60ff4058806900ce0e74406908f229a3fec0a98481016e10b478681bb23413c36034914d00ce423c010801106d60fac8eb805b0c52478c125920f1e192036826880d016210b43189094a09b019448680b100d601a42348ef1208a40b41ce904d085a18c40dd903a9d533aa47af83a123793aa61cd83931eb92436486917f00d23aa4839d14903764672754c06b00d20e6c8399144921b411c27a8ea900d601a40328f5f1e563d8c23c83991ece02c4216891d0c3a12e4494928b121947be1cc839f1ee945fe058806b22fe02c403580651ebe3d8c1cc8d851ecd45fe6c2917ea3db47f48f683a523dd) (ReplayFast.packedGroup 6 0x494c0ef83b124e64a0c3f990911f8a161c95a8fc70d8e2fd467f8a011a4a04ac3e488829f8f3f1c69752b58d921b3c6e5ca131a2247cc6064dbfa4ea0b9a3f9cdbf1b22372c3f98769256e1b1c5fa8cff256a280295bcbf113fa33ec95ac12b1b9d36fe36486cf142634446068d3f02561f246e5421b9bba086c042830b04ea109c1f88e491b7e499411b4cc3a56a1b1c3628cc2a56b33143658cc6a53b4a7436386c919594a7666286cf1961377618386a71bba4a72952c34f18c94a769429299a5324a7436386c51a594a7694c8d2f0d9634c294cc6c90d9e1b346a9528587da2062941d27d1ab54a063638d2aa4fb1b243678d4ea4e749cc58e92778d8e2c82939c6c90d9e2cd2936c7e91b95499600c8192a4c7036414f524d821a126a909c443005d483e3438498a4031a0c24c51f3825636e493a8dcea3db1eb43ee505d883e096c82e421ba1221994444925307be081c8f680b304720964127825b258a39240158019068a0cdc07a921f0aa2087410d83ed17ca1bec3838781260a1c5c37e932125721dbc01d800aa3db081401684271c9142468368205016639241a283370a951f263e487f0a0db05bc0b0854ca0bb08140168e48a09f12d425b8c40a083196c3278498a0270b34808c0cd0275400e404874f0f4e0a7c31f84529fd348349398e5e9f8b16b428e8fc49e1b3c342294fcf8b5a483a7e3cee319f634844fe8c43086a145c33a85c901be1fb43d487d308aa114c1c9855e9f8713f47e14fc58d0215ea7e1c377240131562f985f718a93b8e2f985f71a41325627c84fb1929306e25784b9183527064e084a915f53a7601782931c0b11143304df7886a36e493984509beb13f466c4de99a5213e46854ddd83de021421393bc9bab014c11b4dc59b9e4a0c99d4dbf803e05846d0cde9046d36761bb855e8b93145c2fb85c898b70d3c92f405b80b613bc62d84e49aff0e242c24c5b8c9213bc352924a98a7314c62d4d758966129c6174d5785ae42fa4aac365124b06242a842f7a082413c361904a85d320ec36386cb166d016e02d83f109de1a944aa82e9010a0f144928889126e048c0ef83b11aae35d417b8d7f1b2214542e387f30ed2373c6cbcbf50d8a2fca6c8cd1d0d8e34626bfcd2b0d8a34a26bac4ef0d4a3576331924a9ab734ac3638d269aaf2b0458b8b1b0a2a171c3f9876905ce09e41408ab305a61a144b6495589de1a9418386bb00b60f1404289550cc6484a618c4b3096a276a604c4b3096a313a599c7c102892c067868456959f12b464e481d8d922bda02dc05b078a0fc4277881c938312cc2538ace903b1a94174842d05ef207417b491184b618ca17bc27505ed22260b38257040920ee59a86c516650bde18582f6903b005409c47f7896612d42538c3085ef08dc0b0819280b70fc427783c50d4a02141038307026e0bdc17a86bb12aa190c33183df0022019c03480f505a60fac444891100d601a4032805b0cc6270458080df107620743fb82d701252c066e28dbf1b8236cc6e18d5702aa00fc124840d016e002a4e0c06900ce36846c68d911b2e037c15d881c91132234362888892231b3448847f780d2019c03287f7103a35d46b282bb1ab5264665786c5196126364ff89818d8a28024b6cb1f12d71b14590495583de02d2492c2591dc6007405a4919896612d456b45898b122322380c40b0e01028e0a680a2905f1abc417490f82a63672479c65d160123962ef8c0881c70304071403d807a4932463c1bf212122fe8f991ec90cf1adc492486389de246242fc6671afd215612980b489ab10dc26a47f980c61fe23fbc0330fed212e128905c908b0c2472a483984be3a723f7c5e11ba91c8e05b87ee815f1a8c057806700421a940588e4900d24c7c00146c1850a498a311c5db1be918862b488668c3f0c3445f45ed809a2f8a2bfc257138114ce2f285e3013d087e10f85d90c3e176c4b68533108a01dc03e807b0bbe212c42f421f8c3e14cc03c807d00ee01ec10f857f0bda18848078fdf1f8a188c391885f11e61d942e288c705ea400c36089908e4701dc03e88450bd2218a311c5ed0c4201dc03e85e50bc214cc311818f1f9d188e2f085e510a91886299861f108a0f7c35a86230c42217c479872311ca20e247fc41307b1239603c80770292037c06c890f08260f641eb843b066e11ca310c6210bda01dc03d85330c3e188c2f0818f10aa3f22310c5330c3e188c2bf884507be1adc35a86af0d5201f403b807b158618845f2841307ca0f5c3cc833d11c923e600b801903fe02cc1eb48e58b061f844a585170b8d17b6299861f0bd9238647c89548bdb15fc2f688fe90b7104c1eb485582f605dc42a46238afe17b647288448aff211403e807700f615fa2e2c07900f6373a10fc61f0a66211403e807700f6087c2bfc98110b617844b5817d042a1d1c3d083e7069a238210fc5330c3e17b410f884511ca0f7c03b807b00fa027c7ef421f8a66211430f88e5158617b42e285e111fe087c0c7898c843f01dc03e8ac3043e18b4311824f2022404c0ff8559003e05bc4a58e33084215fa4c6c07700fa3f3c10f81b11fd12626212897384b602d247fc84507be027a2f6c5330c3e211447283df0d6e01e403b807b083a0f5c1ec802d00320d1419e84df0bda02747df45ed80f201dc561820303fe096412d809d05f6)) (q (ReplayFast.packedGroup 6 0x16e1f3805b11fd221e18186a707da20649b88c650fe305f41a7899c8fdb1a9c99687a306060fb49b647a387ce23fa1fbc6430c8e15ea1f3c7a326c21e8c4f283e707ee1e8c1d887ed0a2a1fc40be8887011a14ec1a68c290d923072443c5e326511fc62f293208fdb178465b86c9194d14ce13d82d71c7a0a721f3c3f70bca178c3d185e10a660ec450f8adb15e626b457b8aef011a14541b48acd069a0f9c80487990d7a221a3d1c3f707621fb44fd85e30d6a1d8c3f887a326ca32323d1c5e30bc21ad4642808d0f460d2c62547f18bca4d123f6c3b10fe21fb44d0934d07ee17844d3931c936340f422b49a793421fc43f683f70bca1ad41d880df011a1e8c1a589a70d8a28744d489af02ee178462489b116a928762f08c4e934f0fdc35a87f10fda26841d8808d0f460d2c2f08c5093430fdc2f189df0fe21fb41fb85e30bc20ec406f89a1261605f44ce834f134e26bc3628c16934f178c2f289a713522d3460889b184f64d8c99849a78d8a178c60b49a18bc61784644817d1832267606f92e91d611fb63f883f70bca178c2f087ed134226c41a88a1d134e1b144d285af06d24c7c4ce4a1d934226c41a883f70bca178c3f887ed0d6a47cc89f86af0762287436288f9135e037c2f28d6a943b26c41d883f70d6a26841a887f101be17942f187ed23e6178489f86af11f2291450e8aa70d32129416a817b1601287606f86911aae077c936875293630fdc2f285e314bd26861fb85e50bc22a6c3648a888fdb178c11583b113421fb41a883b1120e05ec8dc49a98516390c18d868515860b2a3f6c5e30bca298c53393310fda1e6c9b58a509343178c2f085e514c22a6c4d08a9501be4cc43f687a90d8a2a6452b834b24be115c22a8a75094a10c490047f187ee17841d88a1d0fe226c45718351144e26d42f185e10bca1b144d985af06d226a498fc18f1336168c88a4a2787620fdc2f08a1d0fe226c45138ae29bcf005c4544ae387621fc42f18ae70d8a26bc57249b1964e1b1459289af8b5e210a3f8c5e10bca1fc44d78a27136a26c499887ed0f364c7a4d7c7f10bc62b9c57193310fda1e6c9b58aca8fe3178c2f08ae1164e2c8c4d79331011a1fc43d0938e944f0d4404683e70f3a1e6c0bc91b891f31a2435380852606390c27088f902da379c0174a1d87ee17942f185e10762289c50e8a3106a24e449c686c5108628ba9c8c5e50bc2289c28a92ef145217043f6879b0a6a163450d538f87ce0d2c569538d8b5e1b14517509f8866427a9c5c19f21c52cae592858d16554e1e3378ab6a673145c2fb8d9c9bdf154c2a683651bdd0fde1fb92db09de1a9c99c8990a70b09ec14e5383a1960a921fbd2db09de0fdc9c0c6651c814dfe261869ea6f7130c9bac6830d3d4dbe84f90be87ef4b6c27783f725a74cd495cd31925710fde96d84ef07ee4af499a92d2a54b1a2c083849c87ef0fdc96d936f09de4da49ba937b26ee05f4277933501be4a943648b9d04f60a8c3a987db1d624df61a78c44a54b2ecc13d82a30ea61f6c9528eb0a6f73904721831b0c864de65618880a6ef4cd494f537589de4cd498653718d4e4ce46a053698d8a1b3468e8a9302fa037c9b887530fb64da4623537185b60a929b7c4ef265a1a9c181936d90324ada9b5c58d13254da62cf8992a5df4bbc518453b87ce23ec29d536586a202343d153638fda1d44151536199821b24655535d8f3614dc2c3869aa6b7013c04e5353869a30a29a8c68f13214d3e2528698a69b05f41a8890723714d1e13d82d705394d1655086c915194d0e21984529c7b38f43a94c19869e30626b5ca4304f60b546b5829ea6730c0c40c53358cc639023d1c0df07ce1e743d187a90e4e11546f184310246139252fca670d92297a98bcc891c8614540be93170ea61f6c2d085368d231b1406f8a9b14ce390c28a8351148a355c3a987550fb61eb4348533390b60d16016801906894cc628b85f70b814cb6366896aa6571b1459349e593ca1b244f1532998e21b24633532194e21b2453449fb941e1b244fd531f933646e24efc9e10d92277a98eca0526371b244fb53198d9a2602646cc7b0d92323298acaa1262a2eb298bca6716c64c560be931184f60a8a987cc7f0d92324a986cd410d92346a985cc770d9232223b1c76316614c1e59386c9162d4c0e181862f85160c6c17d4345868a0cdc31752ff86d6154297ed0cb05454ba63ee87df0eae1eb497482a2a5f309d4979c22f25e308cc975c04f01354ba631f8454a5c323ec1f3499193224b7e36486cd198d0fde1fb92db882610a296cd2bd25a73544966c6c91a514af636686c51a551a4629a869108ad4ae650a86c913fd4ade59b86c9163d4ad6327854aa50714742d5854ca3e7112409b84e4a12305ec730505d86a249727e3c6870af5379e353828b1cf108ae19e841b07ad016e02d822b07ef016c2778dcb0cca379a115c3070d4e09d41178233084e0fdc1158e490c9600ac09d82fe9bcf13bc1e283070d4e021492582750c9608bc11982f9012e0c7405a801f0325377627883eb082611b421e843b1c91372e3538de69a1f104c2164ccb8d021612441c4131c911fce27d8cca8f930cdc10dc4c508d9016e02d821b253a086c6ee81df07621f2417487f30d8e1b2c6078d1323e628523f9cdcb0d8a284460591f31a1d1f266ee821b20ba) (q (ReplayFast.packedGroup 6 0x10a29f4c25f03514f6621484190c65334e27d8cd2992b32549ec53e7a292440c0da8f62a7cb045474d82c8916722cc1568287005d4f8e64083b519fd24f60e381b11e5524b64b0893d09ee24b28d0cf67234206ec8a653dd8d1611141478660a7b74f74942d3db25094a563459294a7c3041c16453df8cbe0b2a936ce21098d2dce9368b72a7bb319466384b31a614f6e25b84b5188d2ede25b8bb6a7b3325c27e8ca2a7af44c44638f4a979b2f2c27e8bcc9d773aec0eb81d303823ca29eac0c9019619829dac66d27694f4e14782caa7974f2c89881c31e954f4613e827b16814f3e0cf8d22a79b19bc6754c0d8d8a30329e5c1bd03aa3caa9e4c31d0169327664e84b7095630ba64ecc23096232729e3c3ef0d754f16343857c87b348e414e421b87b2086a9e1c347221d4f0619a838ca77f107c9df4c1786a2305a9dec6c715b14eee2f88d9ca7730b5488153b58cee19e45c153b18fce1eda60bc34f182d4eb61a793aca75f0d349d6c5a311394eae1a68c46a6574cac14e4a2d8d9e28b29d4c6870cc242562939094a74f2b8c0174a7389fa29ca9d2c35b08e54e8e0168190a743110c73c539f973e4e763638b9aa737408c22a5331a6621d329ccc17d272530561a8834f18294cae8658eb09dc73b8c9958d2ea72f09ec33f87d8925f167449753958f1e1f729c9c17b14614e462c3884299a313e427d8cd0a71f178c40c538d8a2a170a9bcc5170cfa17c4732c19f0ac1170673285c0889700b422553778b1a39829b8c17d27094db625f8698a6d712cc4fd5369a3da14f29b2ccff0d8a2c6a9b1c49d093e108428353618ca61a6a9a7ccff0d8e33ea82ac27b086a415293ecc911a2249f49708c62a69b097c39f53458a96015c0c647c98f9248321ecc41d07b14cce2218660a66349c4268499d84f605dc4ce532b8be23492994c41d07ad4c861a5925e9acf2c243668b128f8f359c3e3531f82c241aa98bc51d0a9d4c562f09282a61717842a952e1886a0ed4259834b08a20f8c3cf87aa8e0b041c38252d3802e00b41b54e778cca147473b52cd86ba154295bc6730cde2db2942ccb1097230a2936cb9d09662d6248cc91915ae2c7c2598af4923349b448c84b9159949b656884b715d947ce5b484b716a546e620e8508983702b421647f7a3e61fdc60d91b8a4c7443c17c51f3a4da498c8f9526d992e32bc2588c1ca4c712ac25b8c2ca4030e242c151f3988a12a466f51b9993e12b461351558cda19cc3378ba8a27f44fc58a84f7160d44fe27d84f915f14446040808305f9443e1488293005d43ce05982769107220c201506b849e07fa81ec66521e5402619b83d69fd313143504e3d876a0f8a701c279053935ae2d688429aaf10c431f926308e534ee18d88809a2f05dc14e4cf98b0215f42118388990b48fc0c64c4b9c860c6c9bc4c19a22212048354b4d866e0f6a579c4830f931ed43e2405b969a016c27686a70f922bcc18188190bc2131454647c984364b62299c5e51b95086e299805b04361f2447f4c13973e13dc5c247f389f21fca3e4c4f1082639241a187c88437016c21d84ed0a66086c3e4885a8437016c29983eb09da10ec10d4b5584a218ca299c533169b2bcc47f4b318c7a0a8a58dccfd0d92344a579c97700b52b8e34485290cc126b627e84f919bd23e632d865111f10bee92882fb04b207fa4bbc6670bc613c472048f98346161229dc4fd19ad14ce02d8667076213b472085e50bc2178c29988f9164a26cc5728a2f0a2a023429d834d15ad14ee0bc853a91f34ae4299805b11f2199c2768e410bca4a7a47cc05b0a6613b43338e410bca17842f188f912ee05f428a866709da39042f183b1261e023429d86c9069a31124bbc4ed0cce39042f0930c91f30ec45538c931a8205f404685150a760d3463245338a6623e436289b491f314cc02d84ed0cce39042f083b126561b1428a85e30bca2b9c518808d15b20d3497089768a674c6402d86c5087613b427286671c82178c2f0913f0bca048c8f983b1135a2b8c47c86cd19022a4c5cf808d02fa14ca571c5150cce39042f185e50d9a32045498d25011a05f42c5853b1cc20d243ee84730e4a03640a44a8d89da10ec2368e39066e2a0e02a836c94f317849994a638bc214742d5854a94c31a1c3304a5fa19e0a9252bc4ed08761e8e02b805308e50d162f0834480b71e8c2f1805b0d4e0c0c9424a51994e40e4534405b80b62642513c6530b0128761f3898293f70d3c4c983e7a21e1f7202dc05b07ce178c47f49e5834e16124d6cd41134f1b3468e49a186a20d3c609405b80b61e8c1f692d2933b0b5414e488789660d3c22847f198ca1b2462247eda65a4ada348c05706dd143606c82a480b70f9c02d850d068a392421383da8a1b016c34883e70fe226a428686c9110e2c6c06f87ed19f22e640be843504f60a8c3a987550fb61eb481c8453269e347a443c6c91a2d14361d88d0d1a762cc421a80df262a1d343aa92710f5a133c229850d1a551fc634887f10d8a4b323f8c6911c051fb61d88a83151a3fa48188a788d231e8c4ce87a300b60c0c34887ed0d4e221c36483ed10324ddc62287f12619221e3d1805b0d221fb41f6888726ed1a463f683e700b61a449b4899d8cca4552348c6c501be0f641ed80b3005a00ac00c8345013e06540ff80f50d224c5c04681771f2d) (ReplayFast.packedGroup 6 0x285c55a81771475285e0bd8179142d521e2cb85a10b4a34d28abc049190934f68ab8c6198c2168c69e51578b4e455a428c851016952161308616a907009c1b6408f8066023aa40cf2507364462a3fc6c50d96284aa3ec0c301f551ee0b681fca8f30bd412254779f06132c7bf5291896219c42d482db0d2a4a4468b4edd883a3b72a3ac4c9027551ce0b68aa88df74b2437d5471806601c2a37c413201151b600a946c85cb0a04172419580ae00bc1af8194a8db00ac1b6546ba5fa4542a21c51d0b5a15320b3c16704ae069aa20c41b067a0c62971c18f01120a0c184805305554b3e3108fb70aa1246e2ed891a89ff179427f52af879a36a293ac25f035946a606f90be832b015c0ca51a7897e1a7a8d2c1a30319459e9eb802f01ce0aaa897c6b70a9943c61419443282942de32f8653093942d63349440a1030c7c195507f8a4a15f283cc4130c0a173a833c3091041417e222849e924f1a944934fe180ae3f82817d27509a1405e2ae8559239d126693c841509313c0e04092e29de74a5c0d54ee78ae6488a70fc15308f6506260cc40d203d265638592af01c9256e032927892a7101c199837a82df08040fe816f0b9d1c0e01a870292930c9435d4943865e0e4c2278352925b104c1f8809b00320f52494d0b520be120485b491b8a3e174248ac4ed21e123560cf8564914b1e9c3c4488d8b124cfa41fd0bf0b13408c72f406982f61622008c01f0d9a004200ec5251bad0046897801f12922294034801f003a004449484c501e901a600f91a7114a007c43e84c509f6235448a888d09f601ac0338065107e037c0348ee709023bca034c09300d2019c48d81bf202d246e0358069090206fc81749098f06491407d48a59212229400f86cd25122652484c6c9003d229600f86cd114923761d885ce91af04ac96748a591ae242443e88dd11d6190c328891b09ca22944a1491b8c861ae445848eb803e24b427d84f91235235646a84fb11d524a64ca84fb1251252643e91a6928700748d2491d856a0acc83c49098d06227e44f88d7a34e007a44fc6cd003d226e8a28481229521de72d8562803f007c04988d6803f46a44ad806b00d2007c44f82d510ee40c446b891d1286194c34088451292226c484837720fe3c0c34b9166928746a44ad801f206224744a988d700d601a401080110d36225c2d785b112120dbc4a4889b20ce250a00fd1a912b621f427a895300d601a403380210022007c8408e5325161a1443b819312860b3c0bd88d70cbe387c262891d12120dbc1a78c18a8d31f5c3f58e61271a05c40ef822e9ba3179413a863292c30c1c6e8495392a61b1c4b05467847a15426ebc5df1bad51960c98191061a4a32a0fc5d9283d25562f589549bff179c6ff48e5860e239201ec0b90079218e2ee8862a89317a4a245427860a509a726c4ed1c99088610b82209deb01e477a546384de02d2a30c7d70a79517e21b812b09a1517618686baa527042c14482aaa4d74a4c935933ea09f413c61184b91955516e11b823504de0812a2cc5d10afe1612a2bc07f010a100a7c0c081010a13a27bcc8bf1ef23e047c654558212127ca07849ca8a7042416753f3a5de4fcaa28c103059d513e1c386091f8d5136290835f0a952dce2a9854d0a420daa5a7cb4f16e5512e21d843f2535512629181810a9941b68368204a88f180c3058204a79b238c32f941499a726b46698cfca1d3148c87453338d164cca8bfd17f279951160c6944382be4a52a20c2831cf150fe0f08210a87b014c0c6542b8e2e50ac37e543b86ee33caa1cc75710221a52a12c35f087a11caa0fc6030ba150760b0941c9c0b1a1c702517b8102020c92850e98bc2507a7f5d17921ca083c7ee4fe1810a5092540c6a515013f467e8917b1fd6083487a4fd19fa208241078fe09fa33f4410590e895034bbc54041978e2e000c0cb870ca86f41d42739435882e14229e2c583278a1f32540c441150148069e2920091c749b44715433849e09542e852838a3e178494186031d821742a18c8e70c4550be12781fca7db147c9f64fefa32a3fbc10790faa7db15349f6942d80ae152a86ec5e10b564372a15d2c3150a082c38a542982c2080a9a2c65d02c64d12a13c285055536b60148daca84b0cdc017542388260f529fed3fd177612dc5e753fd896a4ff2a10c3db0a420cdc2a8541f802e00b497f541d816607f2a0dc19f1951506605f80faa82f09d411b52e1998e34c46a88c6519264b84689522784b208128f9c6c527b5065e3518197244d460e2df81e89d033a040015181a3023cfc1cb9182969f47cc25c8b4ea787197c32e93c2a0e741cc7b15415820e4a5470d941384ba06a28dcd1b909d15046130861aa81f10841c553f5a7ea2a9aa06c51f0bc2188c2ea816127dd3e061ca8f80a8174ca42744b4f969e2d4c25a8b58a8131a249778660a80f00d403854058b2e3162a01c7e10b85500619a93d6927b24f478c88c721a94ffe0bb81d8a7fb12e45da53fb82ee4cea9fcc2cf01a219829fbd19d220608248c353f59aa2078460753f38d1638129f8c54d0cba0aa29f7c5d50c0e07f2529ca55096a294a9f6c51f0baa4d542a64a7f8e3229fa9ebc287051200ba977c28d27d928ae9778a2a900701444014a5b94b62a442598a6e950f2a4c54384f714f924f649e93d6a7db0a3c01753eb882e)))) (q (q (ReplayFast.packedGroup 6 0x161c894808b12f21664474408b8036030c2c3915b0116030c00d858722b6074c13280a329be19940098083004a02042f08a63262a0d240b890c9031a44a498183090506261443088cd05560784a1f80d90e2a1d0c35d8e770f52118421884551225074e051808b262a4324a6f8013010600940c68e5311be2614466886103c23cf40e98f3e8147537c05680ab0c2e4a84531408ba9be02b405586168037030c2c3808b29be02b4055801b10a2160c180861704c652da045c0a30186161c04580ab0026020c012808104ee178471a86150646237c928818d0cba1532045c379010602042c3861501160bfa051c37910b21a7c05580830102161c843808b8116194c05148598d3e02ac0128587034e0c06055808301020c04843469f8d3e030a045c0ab0186537c056861b004a06bc4b488a70ab6022a34fc07f010623f424285e9061608ca180c653242d098e2c1808301020c044798a2681870de406189090b0e098c894897884c7030c2c382630b1a44a44744263a25225c2061c90904c6161c453808b0ab6028e34d8978811702ac05680830102022c30c861b118619748438e34811702ac01281af010a3ccc203807f1dbe020478280831e4e018c2c38f411e76155c4bc89750ba6175c2ef85dd0cba1a7c42c88f5210e030c046808b01463cb2455c3951e5d030e0408f050182030c77581111df1229e3278653015600940d780830102421c18088a7118622e445548c3815a02ac042808321cd22e64ba898b118a156c1888f2c914f1a4c0558025035e02b404185bd0c3622e47808f410ab6229c4bf831111853d0679385bf1e753c067a085bf1ee522e60558025035e02147b78f011e6622e415d88a69e1711a41b74909a72224ea3fcc14b0186120448487f89c6b23f4a5b493b92e2168c47448fd8106020417ec30305f9237e0418081060a38d2131c8df2722098a46fc8df2422163c4b84263933225c439b80ad010a009c009808112be24ec131850709de401447e837112260d447ba493b81023c2c0428f8328ee13ec49d892b29cf110427552118b0e1a6c05680ab004a24cc342861b035e25a67c385591e61237e4b485a311bd37be2f38dee8543484415054e58bce152aa71c5e5103108f62788361047a37faa70c02b088e04e46d442938a3e00ac0fa82931bae0cb417f841f026e0f52a6fc083010a0cb2492c5e906ce2492a6ec1f5060e533e04d8234a997148c0c08dfea953224ca1380532951188680586210ba1532631385baa983020405a54b7a1921212a55c0df13e130c633286630b7521c63668ab2905302fc0a980fa893304541664067893221c40338829020e30c264fc2db05b22aca414c4a5105230c633186670cd2533c48c49db8c961acc0128083002601fc8bd882f090920a63218649093a127c21086b10c9637ec18f80b51f024d8a033c4a500ce20a2438c9db10e212d4a5b49db8cc6199c64f494389be140a24cc4990cce198c334891913b61b34a6044998932250c25286430cc6199c334864901261fdc48c849f093a10846184da1817e03f2618c4a501b2199435986630d5e048474492e525ea487c2dd8e0b0026012c73d844f1b42532a24ccc31022635c425286650cce19a4a6e810729561264a6f818f1c16532ca648aeea9bf1acc137832b1cba09740dd8e26a9bb21c436694b6a9b72c940bc8a2ea9b32c5c0bc8a24a9af2c1c3628b04951305ec0bb8a8891f70fa447d853ca9ab1b245d954d38c7a0a72a68cb9d0d8a2e7aa65c1770cca199ca654c9f993e1b3464b54cf85aa2d3a618c6630cce19a448c80df186227fc25b94c08f771df43dd54cd8c6216eaa65c17b14d553260bc8a1ea98f015c0c994c5805a0dba094c12912a5530e0fa8e42a983307406f89d6a97f1de425dc4bb0d9a12f2a5ec3fd1b4552ee3778090a9730544a0c54b78cc619a4a5b49db8cc6199c33489db184d52de58286630cce327c06f89eea96b27fc06f8cae8933019c3218649093202d2604ccb51812346aa59c4b72965307e61e8c09183d52ce25c8ca6a96319943338800a95f037c58b54ab8c961acca5540678c861924033806b093d52ae8bd8692928752ac4a185a10b46198c33489db95ae037c4ed54ad8c164cdaa55c9430cca198ca5584b70966346aa55c6650cc6313c4a184b50cca30f24a1c6650cc6199c4a18cb50b52307a4a1c6630cce16842d18c269203010c4a148718cce19a44f48afb01be325a414c6670cd2240441480df10e10b9e13e81e105cd52a60fa81fb0321399633e8e64a94f49d49308632a94b1cc49ff54a38f9e1d32a50c7cd1995527e0bd82d504f62502a4ec58529360afc330416984ba4acc0d381691145526e12e873e977b005c5de5499809a02729f9c5e90a994eee278836108d944f69f9802e8b2316449dd4f57a27a3d5c792513da27a06ec0da90f8a27b438c0e3913ca92f10e43458107093d525633386a509da1aea525c6b50d7208ca50cca4b02f62862740ce81066e000a6f8c4391be149be92e843324dd0b8e188828105c5415e21b9056a927041c090541f8a4a507aa48c5e70aa5523e3018d94a7bf19449ef548d84b608128fdc415071d45c62788474a2cb0d3429a48b9917245942ab91709173156c2ac91fa90d322e406f8868a917281ca43c019243d34f6a438d3ca91305dc0bc8b24942f) (ReplayFast.packedGroup 6 0x6de0db81c111793e8e0db88bd037e06cc7924fa18bba45827cfc02d03fa080c12d8ffa9eeb05ec7ba82a49f3b14b46c64f9b87fe2f927ccc029002a06427cbc5df03ea0c1c11a4f3b89e24e3a169c6cd1e761a52066d3031c860c6c066900b05a517362ec948f283e12842e64e458d46391200ec603003935be3038d6e9f2b0c349eb82ac8a6b0d4429a4f9386120aba7c1c30920ce014c9464f75a19614e27b9c053009204827b7c02f01ce51927abc28325293cee3368cfe9e5f05ec4a04e49866e39222bcc5791fda3f4c1048fe49e5b1adc1954cf789ee33c2666cccd09f633da793ccfb19a23442780c6510cbe0b3277cc665213115961bb85649dd709d419547c7876a1f1c82b4edf84fa05f417381e1110a050c1514edb88724eea75dc4c11c2939fe06f90b308ad22ce1af836708d622ca6f3c6a509de19a4a2e4daf8bd21542171c1e105c5363e2ef81f50ba936361e686de9b0b026420147858cba193c16541d38be2145c0e945798af245f410690f88af3083c10590ea89b30c24946442b8c22186420f85d4862f0fc404f424787be2ffa058c4d90275002605880091db607447cf40b19f3a39fc7d68631244239fc7d680b11b0904061f5842a81ff093c08040b19f4a091c3c283170d721ad44618e7f1f5a15bc7d78317040e36bc20280b3016202b493c84131f5603fc7d343179cfe02cc9638fac848f39fc0598fad258e002476d8247044a3e5c0e58f9e848f363c6c6924a81ff0ccc2bc83810efe1e0c989924526ce091c1588de7062e03fa123c8a902ce091a18bcde7062e0b141268fa08af312042bc8f929b5f39fc7d686311b5e3a4e13b80b3085936be7498f991cfe09bc2aa8daf1f5e15747d284150fea009c1c54e938aaa39fc7d682511f6e402c3188277061608d42f485b49cff002476d81d71f3d242694b81a880e7487c03989089bcf054c0aa8de69c37147c2a84de1866a411a6d7cfad12ff189420c842c92b70194916431785620b1418b8fa0928710744a143f387e61aea48ece4907ae13bc272457988f2256a2bac5750af2198247cc28d11f22b8a425c255266d1e160048edb1f3206fc7cf42479f36055c12391828e57058410b81fe863318a421642b382da0812080c21704ed03f62bb8423063100260048fad1f3e07343c240098e563e9407e80091f5e3e840808f9d2542095439a8f9f023e3e8c7d4839310963e6415981131f2611f40a8891d0e261e1c1bf901f080a36ba425c30b0c4e15bc42588c3251617a42d9472b92fe3e640d0d4871bc1002619381011f39001e13090470846009c05a400582a2017c15d800526124c9c99780090341001600280070e55379e7c982c51f4103fe07f8f92833b104c0ce4de18ae601cc1c54daf8aaa156c30c86271f5926b636289ac944f03845034985867639fa4adc1151f51205e0429278820304044c28f988f0b4bd47cb410181fa3ebc12f856f1e3e3e5c0e28f9e81fb289c0898f9302023e747cf89851f32047c7d48241081e4a847d1901f0efe1e0c989924501fa0ac415a81671f423e6c12e92b3034e3e5c0ab8209102e36ba07ec0fd01fe3a4c0a8815301023e847d5825d12b50406513840f25423e8c08f8fa9203e1e0c3c29245257e3e7c0808f990496157415b81a1001203f2080c10105623602080c10101fe3e540a980811c5e105c7d54a27944e11f408f8fa89b03379c90f4985836206ec4c28f969ab30faca374a2782263e4a4c5c4df24a5261697a8eda92ff4bd47cb81b31f3d15aea43921a8acf15ac2b34979876e11ba247c7ed01be4ae2244c48f091219824bacaa7152612d45384969a5de386a49dc68b09390c0621b830092731994334815f0325247623e80fe921300641c548fd8c623a22373c0b70dcd23d602a80f491e701fc2e0823491d311f423c8de09187402c7db8234839f180c83f41b7836e441c8a681b51ecd06de0e781c3036e3c620e7d0d5039e3caa45ec8bd21c6075c78948bd8396073479c48b9923a209a457cebb27964682453c4d9258921669a2818e903f207c34d41c98a0e41dc05a41bd81a604e203acf57039201d40de8f57039201d478b41c99eae07240e781b71e5106f60de8f1290a31764a1986070c65207e34194348eb3130c282474191ce0da2379c01729891a7e21c8a608037006c366908b0035185e04280831ab112be25784ab096a2482257c905095e242a2fec5e709e20d84a2b45c1802600940c94461831a4c521bcc07f01061bca180c3b50b82133a00dc8330036009c0118013004a4074056802700360e24340858726fd0bfe181917a84c7177c3ae41e5810a020c80c41e38ca619742bd41d3a87e0784a018740824f02341f4412580fe020c40f40a39b02174a00dc01b0b0e44a405188430c29028e05585872252020c04088fd26c2421a03ac1c303aa073c869401b8036075c0e781c300ea233446f888b01024c0c47e88af061e266413d86790eb101d605189850036075c0e781d5038602ac0098083004a161c03a81a9034e24ec8ad812510c20784a1f87430ea24cec44590671fea45e2092c0ad0156432430b40c3a7f617f4a1f40a38106537c4b8858f0b3a25e4a0f898e80eb20f400d805d010a01fc03a80830102451c7eb90a3228a449405b8033024a049c203833303c60794965408b917a078449c401b8036)) (q (ReplayFast.packedGroup 6 0x284650a86c714211bc601d80b9041603040a186f08e63491c98445f38cc20aac06589848be317cc2f841dd8e62077226ec4dd076e229c237537f8ca619742be53798c4e246a452c4a924be22941d347fda6ce144c3fe53678b1a144c8b253618b1e14e29a0d3bb0cb637fa3dcc4ad086e13dc3dc4095851e025299bc439098211b27a3c439098211b46fc8f471be14cbe21c8ebb098237e4829833508d914b6977802f0a5a217a97fc01329054b7628b8e64a58f107c1ea5099a97a4262925c02b003203d2817d40f236d0b960958435205e0b9273fc0ab25de39fa4eacac913aa037c5eb51e780ae151c40051afa4b623d273fc68b25ba25a25e9c65d1f5914be0de852f02712f4613e8f2e801702e40054ac5869e39fa4e8c9d117a5273e4e7876293a3274406f8ac4939f273c06f8bd0a2ff408c151497d891a24dc4be42b38ca6192c32c865f0565033e067810aa2b304e4274510d81a64a6a885c43709fa120a863c4c1140d43163628ce0a0b31b2467946e1886e1b823e3c4f70f8d401e82c90cd0dfe401a83cccd31a25414e07480ef005d158633a8560819b0a3c066469f8cce1a7a828c3c929c13bfe2ec90789da7101c8ac4ec38c8e492a483c6a3120d379e2f58de69ceb13c49d24e59a5aa50aa6fec0b728e113fe13a84fe9bf31304a4b4c1988f23062336c68f0cd937ae2f28efe950b13b46f543138bb60c4a211c5d9291d02be351864d0caa18442c084230d4a494ca42800281171a8c3528261277e37e405786dd00363b0c0408dfd243a3b4c26586a7064e39d4356807f0d524edc1198a8501163962800c28f27f13ffe185945a9ee317649f74f6d8bc24bfa6bfc6811afd3dae14b9398832f1a9c0cb466d8cda45fa77fc30b282d2b8e1468ae29acf0cd419f8472985713c42328d671ed63bfc5ff8f6d090230ac1ca8f71085e18c40a04d6788ca13c482886b909e21194829844d235e359c8868c35089a13c42328fff265e4004862910b085e04ec7758daca0030e5c863813b00560e8c1cb8429085e281c05991e71dd64b1c0a04fff9ffe0e5c800510d89ea509c1558289027230d46cf910d072e431c37f900197fe4002863cbff218d443686286ff1ffd359e0b882af0536359a829d2eb235e072c8865051a0a230d41cb8bff20a544368858c35072e2ffc88651afa35e30d41cb8bff236130d66158c3b09f630d2997c14f0dfd25ce2e785d5084625ca993c18f0326058452546ff8ee61bfc071528780a64a1a984c14b28f9023e105808ea597017c0a893408203104c08040b1818e02c2191c3230d754afe26f923aa52f096c2e58dcca3af19448eb524b8c9e197432a87c8a45b09740d6521781e23aea909d3952411469e34191a691ab166446a52118b4619fc1bb8513033e158a8d0c6811f8a41ec8e3825f11ed18d61bb863491ab19fc1bb88d490cb219462d51838a3a37fa8bec6812511372e2f58dcaa2c3144c73247bd8bca492a2ffc7bd0bfd41761a8886520b9456e1b08a6290cb21943d550eb8b32067c8b54eeb86163baa873c5ad2251353606f84569a8f037c0a24d438a6e432c7f245f38be6351c2fb8d4c8be717cc2fa8d428be3352c6a985f11aa10c6620c8318a16b0a2c0de4d818d0e127a039c41500ca094490f948b00e63604009868710aa49e4780849c8ac3145c2fb8560a16718cc457900b0c062222294c5250a52081284cc237045a0c1ca4646198baa173c12d8618a11713c42364f0b80aa3c2a83fcdad23a9298628e8a60a033164c9bc4fed8b623eaa7d7cfaf14b93f9613e82a29f5f1b2452a4fad859a0b3c12e89089f5717842a64fa986120aa432992888a6b144c29a4fa786360a2c6fd4e1b8bb6386a7d1c31114993dce08392a31ee64bbca224c6da1e2419a598c17d0fae1d3c5988536984b05f43eb874f29a614da0dbc1b71f45305660a8c25069a31b27d2d03125313a7e347929887b309f41ec4e498cca25545404e3f8a3e36342f38e1b10c6013c10e8098919315bc93a458b8b16232231ac67b0f621f3c31a4b01883a3922035c06b28012b4e043820b1fd52b365698acb95960d44566437b81be2c02052c77f0dca0dec05280708e0703043814a5f88123a7a507c0cb2425241e2ef8d5c91670a0c85a93a690170c2c2f294948f33031c09d44bf809a026a00fc01f097e13142608cf2897f007c27884bf098a324a25fc01f097e131463244bf897e007c276880b0f311f26070838c8f3312943cc84c51a26352c1da84f7086e1f24947480b897e007c23284ed0f32131468984f70f8e4a641a68a631a811e662628d30897f007c2628d50803f1a3c96c84ed09e2007c36693e2803f12fc00f92f68b8f05ec2d08a5e8b3f1684628401f89e2007c2cac6cd1901007e2328467094a1b3400f43e583be390c5fa401f8d1e4a642cf8d1d14c6349400f866f0b2a145c549808d07ca1e743cc880b0fc21a542e381e117ea509c16d8b20803f167c68e8965003e22cc590827514c6349433785950a2e241c40482db0d29241e35c86b50f221fac1f285c7010e077c11948b3830e22ca25fca0f257213c44f084ed13ea0ed45008465094a12fc4ee89f1086e13dc90687c70d9e1f141a68a130f6a2814531928f1415167e2cf834d0a2a241c8b248b38d6a1ae44598e3f05590fd62ea8235083e0fd245eccd31a61) (q (ReplayFast.packedGroup 6 0x4ce00881328c0313bc300495b86b6422a491c5250bbe175c2bf8cca8b23145c2c848fb830e17a49f848eb8bc62052465c0df107d22d60e581bf21c122c60d88d64913f177c2e8487d8bc6383a008c89f00220c2443e8663206222c44754011a0620042432c34f0a262192454c58f124522562768e2a908b13241ea40a1814201c240dc1b91e2d1b868be85b48d27071c79a43e98faa1f7c99187490eae3b7a144c34d04ab023447d412d8d8a007a010c2550d262114144865f134e03c47c98309004211cc02b802f284a0eca010c02104aa0fa426080f1108a197c32988970cba1964184928d134e3e4c59f86670d6a13c427684650a9606449c78019218e078c9148505025a007c37086c50ffb1ff469b85a318ad1ff62cc858f189d1b863628cd30b03477c7c781bf22ed04b63ce83d5083e02cc0fe85d080430954422865f061203c47c9812d004211ca096c0570a8e0eca010cb3f01e20084184928d09e2024a010c25507d2130425280f1108a197c0108653112e0a2432e8309251a269c7c98b3f065622a497a812d285e1f347f084730ffe1ad42768b2f2536045439a85850ba2007c37083110b021b249d246e1803e13b428284a50dc216049d2881b09f21ff4866481b9b3e13b42268c2b200d1ff609586c513891b8627688270dc230ac27e84f9025627a2096c9a7061203c49468f93108a197c3298897065622a434982550512197409687fd0b7616dc31385848ffb151c1a39214825b0fa426084a501e2211432f80210ca6225c144865d0cb20c2494689a71f262cfc3338375218e39d46b386b509da05043ce929b0a0a22a497a801f022a160409683110dc2209c2658c2a8dc342e485282b720c516069da86c519a62e0c5b08b910dc22eaa12ac693108a0a2432f89a701e23e4c59f8185005e39d412a8d67067a160435a865d1f260c9c97589730af2292a2c0c8450ca6225c2c042558cce211432f86590ca6197444b869301e23e4c0c387fd04aa374494c425584aa0c24078928d108a194c44b8b3f06421606775929884ab211432f80f105121a4c4d38f93030a00bc73a830904de098412d82551e5a08cc6d1933283c7197432986590cbe16049a681e28ffb16ec2db8eeb227e5272349c3e9108a194c44b865d0cb2197c18480f1251a2cfc333802701561214863873f0c2a187c86485bb0b010fa618480f1251a3e4c59f895b07d21a4c97a812087d303c47c988450cbe11c402b846f09e22cfc1448309251a269c017835f07d210ba3e3c05707650956059825527311e762e785d504b651ea2bcc25905650fa602b81911dd6024e214806b81660c82010c8450cbe03c4010847309da1ad423884c10ffe44b459f8309251a194c44b82890cba3e4c035818b209a152c04e86cd16922f1c4e98bdd17ce293427b808d085e16ac085922924663ee2035c8450cbe03c4010847309da11c426087ff225a194c44b8f9302e209e4184928d167e10bc3668bfb16922efc5e38bdd17ce168c1a6867f086e1f1c29e87fd180e1f54601927108460ec49064021967e0c24078928d1036211432988971f2605c4144865d0cb2197c4d386670692015c03583e9030e024c0108e750af22fec5df8bc70b4623ec043842f254209d477585e504661b74859949d0b6d15e6366912c87d303c47c98057225a2cfc184928d1036211432988970512269c1f48579012700bc45a889511960b640494579908a194c44b8b3f06be1b345fd43e981e23e4c02b8349225a2cfc184928d10362114329889702e20a2432f89a70d9a29344658fe1005e2efc73a8bc713a6023447d83e90b1a15e43ce8c030f36108c7588c06916b22d4017513f8c124eca896cb3f108a194c44b8d9698171b145fa49a7850e2112133c28104fa2aca0e4c427039107962f3836109e2099a0d0c5130b464e9a039c52302be1532032ca07070e15dc95081a125ea044c08f807300ca01fc05581e480cb281c1c38065134e069405a49a7a442487c00b81a1023e044c2bb8073034e0974796863290bb1b144d3485795125362426c9f313d213f4500484985362c222bccc0b0b362efa116c5bf2335079698b80650232047c70b80b50106021400d81e5045a15e442e8857109221341a7918e959b2b34577834b15c12c2689f93951611318633387f71d95313663085a1225a16a46264c6198c216748965417811a00224ccc46f0d5615d2104c2091f95263e1b7836b0bce471a4abc9990d8e255c4c7499992ae2662a01c30705f146de345849f236e195c32f913ca803196416650c5a18a337a9fcc07b00ee01f47ef5333a3d611ca89ed33322794fbe12f81a6a113414c2384357889e010c1ab5085992a32c283ed07d211216fc8424c918d8a1b2c64853e38d4a19849e5c449088e00ba9dfc5250cc14ede8ea88f50aa14e9e3ed878d0fce14e41d581b50ac53b8e3428896880310046d14c839b1e107c6eb4243963e3f945f9415d82ba090c0f44c699dc6349a4c4c08313110bce17981bc98233044634834f19054e965a98b9706ee2de29ccd3b302814d86289817b26c14e5659084fd15f514ee29d8d1ca6b313e427b8c32a3ef4d6434a48158cce20528f8c30305f12a1602d8a84a31f47dc8c785bf23e140be8179234a72712dc25a8a54a72305e49c951e38882127280bd1e3202e45329c7c0490765) (ReplayFast.packedGroup 6 0x199c6e552cd8cb611c222ac63b08a93e56041807f04690ab60c385eb055a3e5432e92cc9f2b061c30f82ad1f2a19744aa46458c8a51baa42c4c10872422aa41c5170bee3992a33c5e511e7020c4794bcb8d721adca334bb5976a12c45e5547d9ec23da42df8f3e88eb17f4a658475277510fe1b0889481d70d840758e75087e1ffaa3cc35d1c1d51ce1788c171ac9502e2f391b329214fb621d940b12294f5e0bd93848c730a7431c8694a727147434f5387a366154a91dd23b00b54c360f581aca58717d48ee40eb9bfe17f4075823ca3430ddc8e7510b80464e1a2bdc51d0af503ce32980f28ffb165c3fe4f6f8cee442a047c0b7011d35961788d648af3217498642f18a424f5a160c2f10af1033e16080ce9ceb10f473a43f587ea17420c9cf6f03253a763538e9c8b8f0b6c2e34ad38b5a4682124c26515a50016124800492f3512c4bc51ff8bbe5372888d2c328e5296e2ed93ec94a7294c52d4f17a2223c5a2c8c67b0b21294e5299393097229a2635c34d18d547d68fa91ff072e3e3a9cad34b07ae0edc9ca547780aa0dc2580c34f069a2f0a251d2531602128aa38c20b0dcd22ce111809c8fe7179c459453b8fe614ea978c30b0bca4bc427f48fb861a23ea9c3c3070056005478b81ef0169078e32581e29beb19cc9c34ccd999a13e46fa44b5997a12d469242f385e651be1db82aaa5df2e7c25a8b74860b0a1418288931b9a0be236ed2ef0dba0502a32c1050af510fe21f8c16a8c74d2c71c545d8bd62052a2cd1cb073a3d8aa2ac43909da13a40de9330a8a3179c49354458b52499aa15d08f0b05502613d917ea80b09f48bf53f18c1210a29f4c6c50d9a2e7a9f2cb5b0d922d4a9f1cc2b06554f5e1ae94e4a797402c9e540d181a20b3283dc51d20f60cd467c53c9888a4eca75bc35f279139561b094e48b4b0a0c72a42bf8b4a0afc2d48eb681d7148429180eaa79706a4128822ea79314741b39316a13351242a991e121314f1633286a30a3e4f729e1d00b27d217425aac1a927d22d529dac0df15f54ece3459454a7534ca402d490f8cba243a9a2c04b024140be32e902e921f193c487502fa68a1532740c01b0b0e2c3e6e886dd1dd5243e16782cd00e6504a459c01b0b0e51341b081e50a96148c829459f89823b6a2bdc521205d0ce60399294858b109c05a42bf857e1b142d49404857f167c3478a63262a015c28e86890aaa1784158801b0b0e15ec9d482bf289a33e46cf81a325ea4cc498b802f0b9a14145a68b0f1d021d1405e878107120b1439b890f0e110afe9d48a63262a015c34485e10cca006c2c3836b0672496c26387f7066a41ec97a87711cee22cc15f8eeb26894ea6531931500ae147434486650036161c1b0835d098e1fdc67c81a325ea00bc3b893d509b206349d3c30b07f240f22bdd3a70d12161c28e857b08514e9e2c386890a3a15ec531931500ae0d7400d81071cfe02d29cccf01121114ee29d8cf4a72b245420e934aa71f0434164538d85b62c5a2cbc5a10b52165a0b7c16f0ba54d363048c2aa69710ec2769159018e13a22bdc609070e15ea644ca051536023464453338d9a215a2cfc6c50b3d4cc633386a508761982997c9351cb14c5e3338c03200d4bde08a82ce8a53096429442c38d6e18ca079c65f0586128a075c0f301d50d6e278847508de11b41ad905288eb13c421e8c0320a60d8c23a51b7845e46dc119459f8b52167a977c6b50c65404e145831b20264c0a296c6a30a59463e8c7933e81d703ac01752ed851e51420d2c1a504ed4a1e365934aa2ff10cc06f917f08a542ce22190b2a4f31fc4933c6c525ed498e61a84f909fa30b261ec6c9187948560b393c4a3d70da41a3460f8c1a183c05a4fb58c1a3ed420d8d94a36f013c0c9519b82da080a624c27b0b15165e2cb8c489b7f0ed421b812b1b7e134a8c7c12b26611f863ea87e12719420ea4682329dfb420c83481c71df900460089332931300444c451678022530289fc011236d44f600893e2a25b00449e5510f802244f2844c0112111433600893988043004401050c780224cba296c0110a5942e600892868be700442f950538022414a73fc0111cfd25ce00889729ee700447b946dd80221b727cac0111f293dbe0088f6e902f004440b4a0f8022283a84ac011212942ce00893a89c93004472448b3802222ca6b7c0111add001e0088006a14b00449764985802226127f0c0111fc1212e008884aa0c700449d94969802225a2803c011281137b60088dec9d3b004474e4195802206527dcc01129593c5e00892629e070044a314eb180223c0a74dc01122cd38ce00893c2950300445404e2b80224f22707c01127ad37be00893e49b3f00449774d838022443a6b2c0111bdd357e0088e329a6f004474d485580222152665c0111abd315e0088d82989f004493c4c2b8022499a3fdc0110ff5305e0089214816b004405a402f802200ba601c01123d52fee3f18e648fd71fac3f144e7845613aa122c24509cd2f9e2f58d5c97bb432c81c444b8a4a5162175c0290895072633281c90ca20baa0e4c0111be60f3427785d9039235bc0fc85d2977f0d9c7348472975702747a8804d08e52cfe04e8f51009e386a300cdf30cb62cfa175c01129be147c30082eb1c7d2cfe27783cd1b1a51e427342eb9b1a0d940fd82eb27c5269e6138c17189d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cd448d85d7294216d2110c5df030e061411085d10b6a02143068f02806700cc4b38f21037643d2019d1390d26437a006c309055e0034019822d0e53228c1438309060a03b48338893296e3a6c32e8fab0ca61a6c32c865f0cd21c8c3fe81e307064f8ca4d906326fd08b6006822d060b0c2415586530d36131c179422d801a00cc1848053054e046c08686a10fee1dc43788729065609cc7fa872b0ebe00cc1648e3506120cac13983050c8a0034334862923f6429462782c506aa13cc34684eb05a2196c11692788ebf0c2419582c91c6a30ac13986090fea160a394c033001a046c350805306120c9c39492ad115d1ca637883270fee1dc43948089115d1ca62f08a63207a0fe49ec46f1a1922c3a1d9c3f905a10b761f692da845b444c1d98f450de2308c16e8f7b1f0a3e441a5822c8de33ce44558f3087670ecc0e181bf239e0e5c8e243b387660e741d1915c8767458c1cb916a85bb168c2cc8d32801b0c2415783090cd2003416e90671146197c32c8653104e0cac3fb84c729363cd216ec00d0612131c16e82f3a51a3e1a16ec00d0612209c26387f70ee200cc195866900a63cd40af92b304ba504c18d82050b5606442f2875e819f151c7bf400d86123cf416e8c5f006616bc18485b10ff60b745678827065622e41d98019071a013c9468aa50556033c3e386590cbe2d0c92b830906560bcc33482970c4a216c0068c2f0de23abc0df81b91df63d3c7ac8f551e0e15743fc46f1923a003461784eb0e521bc248ed0a9214e0e5c78248b980a6046c0448f348ff70b7456780331f52247216ec0330b6216bc184866905ba12949459289154a193432982ab00a618c43fd81911efe449c95d802d071a22e43128be510b604f2116c55d182104f609e81b9037651f209ec13d22f208b48d1413d837e04f25f2cd9310b7216c5f24d939e66211c0e891431fae44948a383e128e122e618486690c4a2f9442d88b91b2606e47a98f4307263d7a7a9c3a1073646f26c9c4a51b2648c47a148b9917222b242dc3ed10b51fee184832b094a4a2432982ab0c9a16c433490c90ff50b76019830905ba4a2c55286311e6b41cc7a98f3503a244e27a9c1b91ea5247618492890ca60aac3b885b10cd2432477587fb8ff6247405984131ef93d4e0df8f529efb193c32882c517fe47aa48ec5e504ea34dc3afc2331f364bca16ec0330b6216bc3478309052e1a5c7d48f991efa2a9408d8b4305560ecca14865f0f8e0064027838d104e0cac08a8139185e0c84035891d04c213ac3af873f23120b74378d033227642bc7ed86f122551d7e3af88ad1d5f24a40dd8ef11e123cfc3788ee0925346648cb83971e951d7e45c82dd83723abc83e82b705ba1d7c9738b4b1252368245ccf3303a244cc1cb9134904f18c401942bb9172209c84682bb22953ea6019830904ea1794775811b0556196416094e325e23e361ff8232993b0c241574c5d993a33b465f84a918b93e1e94981209a173ea4350917d030e16d2172ca0d197e301c1728d0a9eff4e8c1b74f7d89b20a0c9718111059d1ca62658728954b3a2c959832a90431b2c3628aa4855f4bd4157472382361fdc8ed8f8d03964472128c4c70fee3e348ed825103a246b2128c4c70fee3e348ed8b2f0e4609dc12881bf22e91c8e26386f50cd2081c112872303da0fe41b447238fee40547c688210dca1bbc39183df085d3d2610b931e90431fdc26390151f1a37f491088be855f046415742a991460a1c18482af11262084076842f28160aa41ae84851d3500ce94c83091e9200cca604f779fc20cdc0c1836e9e930c2497a92369e8307440e581bf21a500ce18480331e7b0abc61ac11b1f511cfe9318c3526b2311a019c0330d024a24184866902360aac946873e9cb331043638d7f8d9e311a09ec13d1eb216fc79e4615a5660ecc242801900d6418c6bf40338b6a061c7498614801300d401980088c2b0c242da81830656504c72c8614908f448c42391369cb34a2c141868525ed18562da854506120cac0c3818b0132396440c92570a82151c30a82a7085a02cc843879928a210ba30ac30916860aac30a865f2502383a62ad16f18a93cce7a08f329e8b3d247a183951e893d0e7a18f7d0b7e3dda7a2cf7f1f0e16fc7a252379f5204741575095a12a13aa69ccd150d9234e27a4cf891e9216fc7c85185917e48da7b3d1851ecd53763638c92a9b3179c40a4c419882310aa69c6cf19c133463678b9e997332e466854c599ba1b2467854ad8cba0d1a8e0d4ad23813c9e3638b5a9aeb1f3c3d24cf78cee4ce262acc5518c5336e3638a0099a3337469784fd1e4d1cfe32f86590cba1cfa65cccd119ee3c9a620c6c918c530be035850898472dbc0cf8cb8959f00848188acf185e308c2538c40959f2b3c6ba84a919b52b3e5678caaa9831a8434d865302360aaa62fcc5f0d923102a56cf63072e472aa4bc06b085951e61a7936918b51cfe4bf842d0166105439f8584a50310bc8fd83ed068d42567378346a09b1b3c9404c5398a6317a73ccded1b3e217a008c23d0bfa0d8427885e7284a220c027801129960262536c43b27da0cdc274461f9cf24254803430d837e158a156c5fd047a37fc07480ef1bd90aa618682ad0c3e061c82682a901da51e24d1c9a301be29b2075c5fd01d5523e263914881d703c4075546f89e2) (ReplayFast.packedGroup 6 0x385a1e0c4ef07811f863f0909291f713dc0a348eb86ba502a459c04f1165237e3678b7090ef19f40cf858f10ee40e2196c3b1065909c62f2827104b23e3497948bf8b1e1454a348bfa917b1b3463c443f886a10cc4f34011887e004245cca7b011a31ca03ac1ad00e922ae1bb90ea845b3e6411641d384d2074a451c1f50ee1224ea1d8c6490fb066c2a8485b8cee19d4671484786ee157a395c72b134d0036367800c867700bc50780c50939066e19d819a904f35bc2e847fb804e0dbca2b47c78f8e185a3fcc4250c311d7e3af83f28f8f196c7c047298bba1ca23b8c79924a106be05981ae8ebf00a48ac473586e605bc01687348ebb343c201455f8a26157c72d85368e83194432783468a57197ca5643438a563e7c1a147358a561c8a141cc1f2966302212ec28304b91cae395873519691b7e32e865f0f9a42541c643f38bba1b7c1f985ce8e6b0d2c1a78c868e570d341a78c6e89cf122c273416f8716406c1b980b302dd1ca635188148e4717647b885ce8c1700ac27683d322b115d69588d00895f12bc489895f094e24aa1e5c1fd04410d0e1e586de86134c3c362859485cb1b2469142d1a3721392155cbb10d922e6a141cccd1a0e13dc675425d999a34920c9c3c3068d061e66988bd20f213dc6794007993a001a070c0e1093d05fe36486cd192500361a6834f18cd001e18480070cb20aac352864d0cae003408d810d26c505a69978002800f0034818800681130f2c1964007801a001c8338f83011205fc0c3819321921bc40b485b68327001c8338089030e05fc0068f83183643c40b4c2830cd24e840c940938eba1852044c00d000e419c8788007001a3e0c8338093253221f404483f914c502260448f56800f024c94c85750e460b44184816906e60cac43e86dd000e109c07c8ffb058a097469b872882d3024c18492990aea0cac2f189270e460b4443e816905ca509c15583210cba182c12c83431d321ca609e92d88e470c2446f812509090b960068093253215d418480210236043439182a700a6178c4938799065605a41688387061e21f4334921d246a18340b09259219a507c74c8f35169e4f6c36282e5027b04f44238fb103a23cca172cde905c91c8e2f189271146487485b42d18126003418492990bc6249c90e82d08aeb024c2ba92990c8b109c6154575815a237ca5b842c8127003481880932531078e1c281e286ab305ca2686b528490b4616882ab0cbe194c4c3409381260034184866917fe0d5421493eb0826008427994e70c8a509c168c11b2499024e00683090cd20084049906709b23e0c1418f57020e1a2c08d82d10aea04946368a6325c5024e184832b01260034a13811b021a2ffc24dd3eb093515d634582cf02be44fc50780e10aea03e238ec82115450d561aa842e8d3f132c7c446939ef222fc8f791848c2b1a8c292860d9c0a42cc017460186e6406c31145f3817e2654a0c45678d46149434f455b80560dba2acc46d0d6a15422abcbb30d922e72006c0210019112e2d18a98879f180c2119215283d0db6475836c86f3281c2c243058c06112a179c5e10a461542154cf6723b50a1e3e68ed90c450a169568fb70655064662a8c52830b13c42014133826615642ad91d0826745142ab914e801b327400640eda83e246c2db400d830a0a143948185050a0c1407380ed001a176437881331ade0094a6f819082670abc0419127026651cca1842518bb20942142c00d061219a40c28e450bb20a1483388a31f26224c32e828701da52dc74d8d6f0b9e3fec1e984f2850b0a1418486691c8a176426382f300a6039c154832b068616dca6f85411ade174477f8d3686870b7421142a98bb20c2413a8627055e020c0b091271abe3a6c1e78622850b0c243348e450bb20aa408d92890c9e24cc14242a9861219a472285d909b20aac5a194b70cba0a166b7825185ba173a116d127055d06160c2800d1f2608b412891e1189a1c8a128c185045a0aa42dd422d830a30d47c9418b83663cda0c2c18b030a0a1446f800d0d460c24334942700a6039c086811b02661a841168183062617cc7bb83430c4607e405a860d1e3e1a3418d82c8845b062c1284221885617420c5c3790b7208b42a285410316060c0c2828511be003418486691d3608840fc80b50c1a0f3c2e74379801a061411685410a8a16b41bc81f9284e151c0c5818311be0c2474d811b251202d432883cf12e60d1a1bcc6c112360c74215422d830a0a1400686a3061219a42dd85b50a4a1a04a1394a90cc24f5436092510e3a04ec300842e830b061411684c7001a0c24179805301ce0de447d818306263ddc196862307e7096c0fe4379830a09461168c4d04a10d0e18985db0a3e1a8c1848669065a0fcc3a042af8ba2174c0428132845b0c24a604185830a131c2dd818b030e060c00694df0b720c243348e9b05e60a9c1108f9f085d0886351832d12360d0c2b341858442003418486690656061494592890c9e1a04035832124560f7412c85450ba106161848221065600343518669030a537c0c181870a82151455489490ba2175420f90cc830b088400685b50a4a0c24195811b09b20aac03586151a6e177c0c292f306f217541e58e0e84430034760822d044216ea116c18704590886110811b22fa342c2da822d8e6a246a110c30909b20aac745865d0442)) (q (ReplayFast.packedGroup 6 0x1a3c366929925b2527c4428b9e8b2b1a3c94c86c512f230241f2827509fe23940ef85951016269c4f3c68f02f63714366931902564d924d3c6cd17e916562ca89a70d1e05ec1ec83511321269e14b89d517ae05ec1a8923c92f300cc42e488586363baa25ac6cd18f50f963628595134e25e425a86c51ed64a9c3668a01011a279c3ef87490eae221499d83e493cf4ebc93349a7896a419c9964979806612d43628c891536419c5938177013e3f2a25ad445000e00cc25a885d0d8a4a9c366868f164232045cf899d2532527c3a98d2b0bf6507c0ef8885011a28024bad0cb22a11e461a89352896b12d401980210d8a21742cbc68f0d9a4fa43f68d251ed6312225ac0070066165c01984b50d8a1a3c36693e90fda307c54944b58f22217436284b527223982440c4b71985213e1e8805a900f0c0c6158e2b06551e4634787df0eae1b1497789750fda4dc42bc466d9bf215cc94a44ab976a12ac5db45598cca1a94802843b1c9a2b8c75b455382123eb222cd4df1c364f1422f42cba0a6225211fc4c1047d08ae21c84c12111085632d865517a5065e721930320161162019c2cb0066314c60b80070d1e08ac2f4830b04ea4e1c6d192a118aa065c10a88c30b720c6c3c293f289cf10e41af93b308bf0d9c1af8e7885e7518c71c8e4d066e4e5211fc4391be237e4083940f0af60d7c2ac422b84563a7a08bc8ff022d08ae0198c1718a6129411f85e109ce08aa165c23f006612946298c1718fa08ae11584b0858f10ec2768c78845737e431a822b28c508fe34791f3006508562f49387254209bc11a81970b7241b20cbc5e9061608d4041851d1b5e1a24332892506be0b1c6cf8fff11124cc4a10893502da117c16540cda7aa4eda019c21500650166362868f05e500ce0198c53182e1a3c11f80590bd20c2c13a826f270e16e46d1836727e6512411a864f040a020c0668dec80b31a3c94c8007182e314c019823f288a19942f080590c62154a02cc4e7013e0d241949495032e4b145a681170d761194235805920424c62273c3030636390c98194951586116680882c8847f00cc6298c170d1e08fc2f4830b04ea09bc27385b9046a230c9f9906d0c9e34ea11fc033047e1164019863126151166347929925a6001c1a48033182e511413992a103520c9c9f082c9022a01649f342f38d960ba4661863714250b1e35381f3262d00ce0198215a62a3a7a019cc53182e1a3c01985e9042a279c2f4830b045e3bac53f82f3244d08562f4830b046e220432794bd1b5d0806345843912fa2f4ca2a403380663a7a0cbcf4709da18d202cc66d18de203c3c686c505b6319a019c059000e314c53c8c170d1e00cc35c8f47032e046c5e58349000e51143368c6f10121e4495486c50d9a4c640938c80832f51140038c1700b21a3c6298a7900661ae47a38c7d0402027c30e946312f23f44282884f032e0b6c51541978cda31bc40386c5150e0852019c5e106564f64163845900664a8408c92cd134d00ce0cb903d14ba0bcca09803294bb199422f853f08d6358c09044598cca045408f8197207a11642328fad0cba269a427d3f927ee46747fb918723a643048ec80b9047610240a784cb109e09b2163c64d0c9e0b1c81e89a708d64a8423281208c6b10e4260868b020e4d8a100c1eb0401085653e8a9f0c6a297202ccc53182e1a3c02c85e9061608bc11b821509cf16e49c3805116e508568748eeb02d70c6c91340599d3e1a3c60b8c7d0bc2139c263809f042a19944d3865b0caa19743278fad196a1ae44a4864f0cca195432d865d1f5a040c3c28113021a01640b54cb586563a440898032842b314c3478c1718fa43a410184e7098e3d447e8925b0272001c8d78349288a19b49508c6f024220243d38ccd196a1b3410a4ccd9d2200ca65ac68f02820b4421884511321279e2dc93872892279a273c4e71d3d321e487854c89cf1a3c0038c1718a6321c87485e10cca505432f865d051e06f42a893b709ce13cca0a865912924f8464ec1eb0351139e08392a10242139c9f5926c990f1a2c64388819c8607cc2f4830306364f2c4404c878d16312a63ec30306360caa258c6c50d9a499c2588ce098f325e416842cb86460b2a637c68f0d2a31b616d87ec98cf2b645968b0724122c8262ac4a50fee46bca494c53a3c2314c2d5842e98a7147c8f0868f0b723bfc2144c358c4a246a53fc30b1b4608da10aca7f14d1084e1098214985f067c65e463781be18dc80186949847037c9cd91a8982f001c4388c171d3e37ac97284ff02ce09d449e4c1f8ce650e44ce4c1797f61b343628a9324ce1b143668c81182e3024a228e9f0d8a1b3434793e902ee26743a9813f0f3e4ae498a8c1f03b6067c6924c1f8742049a60bd2a91d3e4c54a228c090d9a305c34a88090e9e26749f44c178cde19cc5cb4c09800e4cb25fdc00710e30b6416d887097cb440c7b181c723392d0e6aa8126961f1b3463e4acf96420b5c5cf4aa3837a0b421fac30703ea0fd2525d1ff00a23e5a507c6871d39042e08581208c330f347d084190c31279e6d18ffe934f153c2a885e10b71188631386208427071410943058bb20c124cad42f26f1261e31285ce92e73bfc05a487d8bce21f24b3c6250d2505ae0b58ded015606a2049c5df01251f860f087e092bf4bac525492786e6406c2e9491d8982) (q (ReplayFast.packedGroup 6 0x193c49b8fac8a071a8c33392b91636061c282812b223e42842db944b221a319a1b7c31b032f065c344901286a3003494c43298826108c2db41cf8d12507c2bf81ce834b1a24182400d800e14c400685c10156004c0129129243e06944d781a904c718c46ca41a5801a14c40d28263061623cc35a907684c7003404285311dc6004c013928b015a44a42da90310712487c25286851822170400d80231e1e365407a856f12463a6451685d71d35069600685311dc644a42da90310036069413185611216248446d89fb12a1069605685030a62004c013836f243e17047878a231d223a7441b873f069e2412006c007001a3b8c50d88bd0d0a1a6c2c39289094a40c44d78663110a3bac18f8115016a085477f8a8f06a20694568817b065106961a781a50f561f6c4c98d1f26c21d8a1a8caed183a32a464b8cab06a205ec42348bd8d0a286c34d858725121294818800d135e3b8c33188851dd650d418f8115016a08542098eff143e22f43648ad9186605ec63c48bd869e1b2447287dd0f5a497c45e8d4d13e1287e3648c29194232f457b8bd70a2632d413e87b918e232942778244943740c477191290b0e158494e8a1b0d8e311c59089e119c1286e66e8b1d188627860bd94788ac344a42c3929d0d9e1b2459a8c6302f615824d0c377109b316c0d087aa8f232beca3c8aec8ebb10e457190c68b2f1d742174561a8f21b3c67843518cea19dc64d432993ae30b45688bbb280a30720d2c34f18b6115c9da89e8801b14c49458007031e1a1444b90312252161c3318115023e00344d78215109a1c34194825106360c7c19381a51b2a06640d48017005a0dbc74882c506a239843ea87df26461f3c3a487570b2e158436489a11955165e3c88a6717922b9c6468edf13c10ca6945811f0a62001c0c790310d0a225c4d7884d022a198c10a811b2252161c35b86b906060c9419482c91bd20b3478094351d36402c9e1827915463a7439f825d1612286c2cb8a8e9437144c9ae86c90e862a1c4ea8a1b287e07840e88f14943734343dc8cee909b14c442b939102f205ec5148a1b143e334c5104251935e4f8c0598ee8834b39146b78250801b4a2c08f811b0a62001c0c78685112e40c425291290b0e16d442681a506360c7c19380b51b2a15bc2b4857f1d323a6c00685d7145b28b4547cc4719c234ac4fd8cb0945b4a743638a8e8baf49cc94e86c918f252aa006c5311d2a175c1b483d1102e3a4474e8c15001a1cfa0d2d28b022a0b240d2832a909b4a2c298811f02360454003818f0d0a225c81886b9064a0ca41668f01216a0b443ac8a2d1d3a3a6c5848cb90d9e213406f9084945b14c442b817902f628b2511c53110ae4e440bc81c5039605ec51184f91ea93bbe3428663005206a48004ee98d0a198c9cc82c89d5f04ac8504e9da1ee07447914e9ba04e07447744e998a62215c36493909d2343bc0e88f1a9c6b07140e58eee9c1f22d47914de9851a12626cacd9510373d0440d8f129b2b07140d981cb1e51211e2fb88469ac714146b14d93851e514a6b1c18720b5357e36394d29aab08cc11b816102d534ce5538d51142a2cdc1f48c0e9a1f14140c3920695b70d3c56d4d0b8fae4dda669c34f1929333633d858d1326396c99c48478b1a211a65ac34d24264d9a1f4c17d07d127ee21984a913f53046145831b09312a3e5478cdd163a30446214c95896619d41bb84fb24dd30460be947897971f34847840286a314c46088351179532062768c8085cb0b946a54c9181320612644cdf31f4226246c64c8188760b4263ecbf3267a2c7a53fc6c514fd31ee0038bfa90c70f3443183f3002e026263cd479178250144ee4c6f89fa517a633c689277d318614681a325290c1621187cd0609183e3078e9498ab17644134c53a5420482624c4f11e8d309618580b51e064202610c2750b7519b608384c11bf216dc3368385051a367c11590532689307e7758c17863e0b12567c0130ff521c629283ce8ff31fe42e7473d8e7a41840a990c28e7b052c0a7908c8e5300b493245a1831e0f92054c00710e202a20aec73d02b9165e64a80df109902a62d0800701524cb4a4f93e881534af4567859701520c2c3944acfa65a1b1434793db159d279e30382c48b2f3a7c60b932d257a02a44bb86c50152165c36685250c06507c5fa8fa103be279a60bd32d0d8a4fa49538673184a20249428694917b2bdc62d8b0685af25846418e2a8153001ca228c171922307c60b8b4d02e202a413d82d70b1622f461086cd128231ea610d2db084502a660b80a887d30fa48494c1f982e1b145734c17a88a21c43628b4d265a05c436693e9270a1d4c3ed93ab0a79128626484a0969b0f945a6906717f70b6c9964bd3944240e457f4bcb869a3082567c68f0d9a4ae44c88acf0c6d2ed616d8bb4976f05f40468fd2976b0b6455a4b4d97f60f9253fc2db11210726a6f81c888b31a8c22c48778a2621da53ec58f22c1182e21d860a94db13b45364a7989da4fb252ec2d527ad28ae01593c892b710f44ad452fa59214ba3cec6a30f39269e2f49098921f147448741c98d4607224ccc6671331260e13a92f090cb1474a32459b8b362192491c9231b2925e63318c6091cb260c86d8d448b2b12dc31b43e5a88a16543628c0907ca00cc472885d02f61a3c4d3827d12824b62472c03310ba) (ReplayFast.packedGroup 6 0x842114c1d3253d084e34586a50882041c7d6828d042a3e9c39a879d2786238c26b894927c1068e27386650a8a03cc35282130d12298c2d5851d262a015c83d92a3200e068c896421383a6151427382130fee178433280f3253e05dc11484ef1c821b2450a8cf3198e501460742298d9233cc6498d4b198e0d2c2cc88931149084e2a281d309ce178433280f309da3904114823f253e0ce417984a50d9228546798c931a964fd46a8867b06ee02342cc851704261d0c3c587d3061a0eb219cc66509da390400883b7190108fe34483ab262908a60e984e70a8a03cc2f0866509da3904a4a851f04521a2494f81771902243449b83b7005236b444a93c3190e2654950881a83971a9433384ed079506e611f84c11ee503ce0e980f30fd9066e2f084a51ee6041c98a857b145615449db8c5281e715140e984e706de165c0cd80f30396147c2e683d5037243a470d8edd0e45072e36492e0837317841ea873521d24f32079c54509ce165c0cd81b9243a03cc08386650d1606e410a85e10aa20d941ae8e7f058906e62f08a6303724c52079d2a301e6305c9f040f3a55a37ec07c80f283730d9432e8547034b0ce40c6419b83a6061c28284c70fee3b242f08665034a06e43448a630b56147498a925b10b2066a0dcc1a503a6141426387f706de061c2f081b903960f5488d41a583a6141426387f706de061c76485e10cca06940e5868914c6147498a865d1b5a066a0e5c36f0fee131c28281870372156488d835120fe50a46b1919103c21b244ea41b98a0a061c0e681c5039606cc68791ab1f1645cc95092ce834b069428f85e10c160944a069173078e06e461591aa8c1717848f0911b038a06cc8d5862122e5165e31a854503a6139c1b781870a0a165c30592b916361b2496c930f19e6303c9fa827d1b7d182e1b7860a8b9b1a242d585cc8c17139c2a281d3030e14142cb83d50d922a9c6898a15181e4b140bb8eae87ab147c2f092a3281a0f540598ebd104d165e2f08361055a1fcc4bb8a6325ea4a8c1c6878123ea53643058597094a0d6c4b381611235182e15692a309e20d84008888301de02622cbc54114c617844338251078e30ac79a86251bde246a2acca6f14f62694a028a4c8a8b074c94c44e783a6139a297c2f120a60792273c00d0af112663528e4d0ab2139a1e2c1d307890eae21d83aa87971d747a343c58c3a4a621d5c6a50cce295c64242eb837e0eaa14dcec32782152a128c15f278508a621d84ed0bb6147c998860b177e367a0e9c1d3135e439c2eb41d384a2074c729818e83a709449458685182244a408f8115031e15142a0866304520a1427292f723ae0c7c1938659051a444440c83cb08560b7409e87631ab61b240e98d4e845344a40c785470a8a1ae4114859684a30a6c7298685112e003424c928b0236045408f8251064e4c7439f862d0d9252bc65342518d0a5004128429b9d264a2c3428c11112e1264331832b063e046c08a811f016a085417586a51dde04e439f8d9528260f149699273253a0a6c06f8e9113be0d2c4ec86c713b90f161e284ef286d0bae9458499022a0cac18f86851822225c818852f0cc619b430886b70daa0baa35bd28b023e3652336c6630d0a085435185db04420bac8eb947a8c333a740e581c51ea914be2da912889cb18649454499893244a431884e48317383c45a818a85d70bac0d444e58cda1264729903106061ae4a1a8325001a1a1444b90312516198c08d8115023e3c0429784e50e7e18b429d86c910ae3a72336c6b7064a19b2316ca050c5a2c9a175c2eb121119b694586850cc604546f482150cd91cfe71a8e9a8c3304541644499864a4a2c81883030d721a1430c84990cbe2a8a30cc685112e4a2c3ac83030c3244a42da90310d5a1adc33181151dd2085416680b30aa219741c7873f24e64a740e9927d1a5d074e82686cf15262fd4692817703a51cfe30886c90d8e310c9a78d2118d23f0c66e4619a25216d4342889720620c0c35686b70cc6386c28f873f063e0f2c777828d25a6186443e473fa2524a2c2da851f0d6e1a1408a8de90cdb4f0c164465d86ba0d946cf462d81be32da2ebc00d0a07364436486cf1a7d0036003800c828b0ed4807400d801a051463d883287d34ba429e435198ba301c5068ced280a32fa144c3692229051663d800d028a0a2436485a318890a262d18c64828b00343f68351001a31ec2988145110a3bac378830f184a0ca495c92d90a2a0fa43648bf302f6350c84980df0faa32bc991880b051231f21f4c515181e05ec6a1909301be1f544c8932310164cf4144c12b16350516298818f05122a444ff817b07d24c0c721831b0606048c0ef81970656099410887430e8e1e6c392889d028a351c1a480d9112a32ba1f4ca9113fe05ec5f983e91322037c7f287530fb64df444e43e9952227fc5f983e925b2176429885d7152227fc5f9866707d24b640bd85310a0610ec2768561261e2eac5db81a50b6d0a260bd92b90d920a2496f80df0c5a3e9c9818cf302462ccc72f462d981e3f946a187550c761eb44438c6485134a7c95c8531031e0a244bb831b06064c3c0cb832b013e52543168bb685131b2494f817b0a62063c69985d90512175e3368df9039e1cd2144c6c9181e199c95c853118ca140c21d856105124c3a2b0c6a3079a322495784230cba)))) (q (q (ReplayFast.packedGroup 6 0x118461944878c7a21b21d6c525075911863648c2c881b05dc06143cf801a0f3a1eacad926762f021e7cb5905aa2b5a1e5c189030200ba004c00900e10f1e3628fa314850f162f092f5254215421e1c30b25e50eb62d783ce8707365449e435d94d605dc57743519ec23d942658f0885e70bcc29d8ce683fb05840fe8ec12852181c2ec8632867310e484583491db613c48c68d1b188a168c06c9217163e05ec29e87df0eae2974152800d17390ca680c94a3217d0c9e2498497247d0c362b68ed885e714ec2ba42cf87da4f1a159c0150ab50a8e2d385990b4634d2143c13b05f5098e75491c0848b3fcc77083971fe108fe208840f239908a61c691ca8447013464841b98066064e1b09490827b08f401940dba8fe2842049d145081a452a006c0070126003406d819300260094864846081b700343328093010202b40558085004e004c012871f0372041c81880db23ae051c09e85071b523e94864818d1ed906e60c9800d012602b4055871f00260094864818d0446394c0409303095e29fc466888b125620f448981b910c1088e7298093015a004c2fe90050066142c90f81870315064e60d8092801b024c05680ab0026003443d85c105b625c48948947243e064c4d786cf12dd064e38f82630b69051e8028634827b009c0118013004a407447141039b0a10ba049c0070125036e3278214812f402ca0982f88127036c0a380930de209d42d580970302084c27f92a12016365204bc14701b6024c77585e9183e04f40b5851f1dfe3092049c287012608a40a380db012e03469698212812f024c068868b0452036c0a385e90cca040c818810727c216e4151821523ae239c122854b066a38843fc816b0279024e068822901b6051c04b8c61020e025c11f8fa7012e147487385e9270e024c221838520a2064c28388e2812717a428e854b020e25543328d9f1c9225a494a80930c1a15bc35586d50446220a11fc51d12aa155434584770cca0ac41ae865d005e3924049860d088a128c90f87450df61c246128b4b080a0e1c38987370f0e0ccc1c040979f4e40c404b85b928920bc411f40d181a20a1e0a390e7253104f6185832725e5040e185900b035209bc97940d1828e034408185b905e210ba081c42f2516047c34280db0616051c2f480d10a420d742a882852516139408a82cf005a309419383c30a563b64143816b027a1b3c081413d85661b2409e8d26856704f46a741038d8e04f469540d18452036c0a385e901a216e408182a306d64ad412242a38b72512418585e903124e1c8f0854d279601443278d3b28b5040e2dc9449061617a4332826b0206243c643854b0546504c976864d07f22522151c285059109aea24802f03123592068c22901a210ba122cd9f06d609aa068c6852516304406d8147012e046c06840978bd2005c0c48365012e0912068c68501b6367c068826b842600bc08192ed28260b32068c2010a0a44a42a392a101a21c1c3c088490e190346894853f0a8e1a14332887d01a20c7c77742459c363ffa121c68b1b3e154c017423f805e04240e98e7f035108a6771929883270e0c0c942138bd2148c0c085508337196c4928c02803f1b2400f4147801a051c8188578828f175c06d8eeb06360c7c13a86f106161794a1a8147033602d419484131aaa091427789831b124bac4448d9483373bac18d831f0cc61a144d7928b040204544c18215201602d41678eff0565051e006814703361b241094147845200342eb80db1dd60c6c18f8275061617943318685135e4a2c08a8215016a3bfc6aa8087047e335c4fb8d1d194e2fac67a812b0a7610cc0a3423f8d92339c65b8a051a022ff4219812b11f508a60068ee30af1084e9c68d1a8337066c6a042018d4a13bc5f341d38d16364a068c0d10cc1045e2f0866503da1a8c352811683a339aca20838d067e138a0e5d4dd191d06e60bb940481b7036c0dc86cd05b62b420dcc0db03a61fc20d2c2db12d5036e06d81d318d9066e16d8b268247147c11040f389de0f348ac40dd8a5e148c72a40db83a600340798d1b0cca0f1469685e115222c7c69889ff01b6048c69180dd039605dc657819b1f4e037c5f982430ea61d543f487ad0426114c694863b0bee4192091c1d3001a346c2f08a630b564c5402b8859034903760e98cfd001a346c4ff8a91163e0dbc0bb81b9195e066c06f927f2046090a06dc0f303a60f14696800d1a3627fc5488b1f19be068c06d817701ba32bc3fb843301be45fc229827d0f5e2fcc39393030246351a06ec1a31a46166466f83771a6219dc33285e1152213b47208bf301ba34a42fb81e10a2e4ce43f585c281bb178433284ed1c82525421d8b1f152205dc0d189ff050e158459f8c7f011a0b447e68dad1219036e07981d319be33f421b81871a6219dc4ff8b1f152225744ac8d2306ee0dbc0bb8bf304fa04ac26887c50f961d443da87d90ed2090c24385190a364cf406d80dd186e09aa079c1d301e61fb20e5c4410d16178433286a509da1264720820112fa0d1410a8bbf1501068e3448a630b564c5483d8057234903ce2a284e70bc203cc35281a30882072c2d5931510b239da0e5c1d30a8a139c07981a30396110434585e10cca1a940838fa7042a3eb49ee8279276e084c8cd822902ee1b2450a93f5198e037c15190250ea6455c2fd8eed03a2) (ReplayFast.packedGroup 6 0xec7eb820701360064022804f26523cac86a85bd00ba205c11c81f1224a056c0f487390dae0cbc1f69144813700ec04d8fd6811f00ec6d18fd6809700ec7eb83b11c4e38a420983f10096452c04784db1b12026c04f8f2b007a006405d83d72262177c0f6408f807624b47eb404b89be24b201dd149010a02f4816803b1e5602dc0259145073637f406990a302861c0c04784632285034e01d8f2b2292012c8a2839b1bfa1ba43bc83b1091a452c05e902d09be4864919914308ee113c25d404b876200ec246914b1e56452405e804b2146137c9278120809702dc05e902d02861c0c06b91428077452405e902d1c4e00ec19e92a12286113c503921b046a0fbc089847720e2012c85180e310264c22025d2530a4a0214758804b0c1e07e494d404b867a106c92483730f9a0214014801501aa034c24e8615131500ee05e804b228a4524089907108fa02f48168393083a14648a5803b203e48bc8a6840f0c4a453a01dd145065e02f4816844f00c600ec03b80bf08fa10748a58519203e0dfc0538133283217cc61c89890e161c4c13f91250db61efc0ad83570b1612f228cc44f297e1e0a20ece1f248e30621f7c0bd205a452411a83eb2286113c19e841b24920dcc3e6844107de478c20e842c891b3cac05b803c883b02f481691492286113c8c6869914c60a0c95280a9184e0e840898f2a87df132405e902d092a137c83890a302961bfa1f6c3f1046b106c2144155a5ca3f5a038c0b7046900f68a391491e56104c2148413017a40b401a8e271c520f7c1f883ed07d60fbc7eb9143074201c409a86e30dca050c3b592e70dde428c70f916720e208e40f68949126e44c48a082df007a055418a86c3229d053e0899070829b02f48168477092220a4838413180ee02f481680bf02a63a3c11c916681af0fac5ff408f817a40b40a180c10dc61b9406b86ef026202f48168143029e05348a59141083a34dc42a808e866f2ffc9f5889a8097450c19b804b23f9118e2649218877f132c3b94235823e3caa118d2eb1699023e892808f2261085e8a78241226104d66fe80b70e75032e7958dfd115e06dc5978fd68193105c8af40bd823602f2062c3df07c207ac8529146817b02f48a19149008e3cac1d09279018a40fca1a40c5a29640fc8a480bd228604640868f2b20e20e8423d8460817b02f410b8518817b02f48a28217018a031c92d90712146032423b9309248a046c8a480cb02323caa065c6e9073637f424640c9842e0acc92d80c520e2031c06580bd228a01547138e2901924524263811d1e5604d49ea853f0d3504d634b914d073a1184240914b0a0a36a49578d58819311f4230839b08c502f602a82171c4e38a4400833506d60f7c11a90a30a3200a405e80c9018a41c409a851d1c0a4f5434087f7291d04d60a5833506e60e341c5940f046218048a38477016610148a5930909961c2c96b8ead026a0efc16f82051f61146600388f4891b0ff47eb4235842e0154400833506d6179c04080c71bda031c00393b6842f08d4246914317fe4fac8a2914b0a32047445684c108c2120410b4519a29645148a4839308f24934230450b8f7612f2246c23517fe4514234914900aa07ac9f590a52296451c23c809b1fae094c231d21f1e5508d67138e290236256c11a9145082a123402a846307f60d84924842d102a0c2c5dc921f09af06dc3188382891b389c714908b0ca2197c21c8a2684a70e6c09442358236452411a83fd07d63f5c8a38119021a3cac838839b08fa04a60948dfc846b45248a1908b1c9a10e49198799021a452c851907108f61cc460c403d8dce00f4103820b21aa4a5c8924217822241c20b4c48d20e1057603993ee821f37246e386ba811700340548bb4807f355419540378952426a005c65512aa17a4005854b07fa487c1f5816880171aac35286a30d4e0f7c10380371112022c0c082170a8e0874913948d0eda4e241d8925325ea233c982872d0df61c5c37e8793081e00fc3b7800a81171ab432c86550c9a195c2f484d725420ff411b83eb126900de32a89550d5a17a401b823507fa39c201bc6ad0d561a9432a864d0d4617a42a39457011608cc3b68631006e494c20992f50f261cdc05a8e2f0df61c54129870f0b0a1be42ae82e11801022e2a386a507be081c59792c125ea4874001872d0df61c543a2878101161b541988a5f021e1c3c3cb85bf02b9139ea1992f289cb10d49b541c98a3e13bc1e6844103921d7a22ac7ad08a90cb60ef832d09a5136626c900b271d135e33285510d5219821f4c0df07d1134616d8aae85ff0b5416c8b0481fb20e401680fc841f132428241fba212468c1078ffc812f4c0c72181f91d620c0c72181fb05161344211809706361e14721828b09a217640fc82ff0b9e181405a41978d461344181903d0a3e001c72181f903f60a2c17f94c3063605046b788071daa205c4278196895f063c70e84a3894612ba268c493253112bea448a98894705eca6d44998c9a393a0f1c68f11d600ca013c02703c6183224bc6230ec50b5e00382d7277a310216bcc4105aa003479340898a3e25540fa80891b060b5a249c68518224a2a1fac5e90a3e07d470d83f51b1a292a12fc51d0b5a1a0467c88f70166097c1c48fc48523164c134819f294a26720b2c5d9060607d413a84ff236e059414882d688c3)) (q (ReplayFast.packedGroup 6 0x116022804b800e2bb2022c2971322081c02584990089012e4c88e5316d20b542d885e12836529c00440459ca616c42f086650d32147498a8ad325462164244825e808705e4510403da666128a01dc73f205240ec0e38ef0806b2c7c16a8b9c801f30bc5ba4009801e3cac01e8009228e01f405e902d0076450c0218477008a452c204803507460e848a6914909221054838842d017e054c03886311d1e02ec8984035808a452c02180bd205a003c795803d006a053492286e9280e02ec20a9131085a18c40654035807a091c02180bd007640b48a19149089e003c09081050012451c022914b08120cc4795803506a6012c3bb40458086003c01e80bd092a122c09040438086011404d4043807a010c1c4833f071e00ec8a1800f1e5602f41d183a1229a45245ff842d0ffe023a022c03d00860e2400c80bd205a003c7958e271c520114a038dfd01763f5c8988be30132089c06540458012451c2048045007a010c1c4802b0076450c19886e300971dd41dd8a5f099204ec8514045848e00f2021c415007900ee01e804b007a2ffc01e908f082a00ec05e83df008641c434e804123ce10b400784d6808700f40228fd7082a00248a3803b1bc2453c205800f1e56010c053914a8087003c79580b7017a40b401a815302625064851870b028652ea01dc00f1e5600f40049147017a40b48a68415211e010c83880451fae02dc02783a5229200ec8a5840902a60534098870b21464b5c1df404f817a40b405f914d0036003c7958dfd0dc64b9c07d94b902a645048a58c57115d01161fe8bfe808700f4912908f082a453400d8335001e3cac1c8869d009e4dd40218045109622ba022d1412296453c90086c30a3a1e1463280a918a1010e01e8415229a006c0078855115d003e08f92a1001d01068c68428801f053c8a4914325ea43540aa80bd205a02fc02f844f0012451c198804300fa0f840208359008a003c07b817b01c90116004914706620f8405e902d089e010c020817506b1010605e902d017e017c2278009228e0cc4021807d0eee1dec36880f702e6039201ec041007a00248a39145066602f481681131e56045401a914904a60e6c7eb8953014a52f43c186db22861de4480844f07be08c425e4041a28a11dc020914908f2026a020c115007b4514838803d008211f408f9148808300f483891450082452c05e902d023e452420e92a1228501068a28009228e0ccc2039071012202841c080810e163ab41de85170b7a3b4c264871103ce155401e8041131244940319141008a428c09d92c5002a00ac1818f16808b17bc2aa8009228e02f481684cd05c22e34097867d05723f5c6d2804501323a043084063884a5042020d1450012451c199840720e20244050838101021c2c75683bd0b7a1c440f3803d017a40b405f806300fa453c7d885f90bee4bd486a80410da6055c06090a30296031420b8d36818b450418a82df04060814185824f065503060318009228e01f405e902d017e0ccc02086d302ae101c75683bd0b7a3b4c26480932282054418a82df2589024e17a9226810300248a3914520e202441998407007a02f481680bf00c601f46d0916d261252e4158914b2146450497a90d5008202041de87950dae056c6da91248103020466580090125028605e902d017e00248a38333080e1dfc3c18ead248a0ef46d0916d261252e4158914b214645040408ccb012736d47d8403da0e245140049147017a40b47958035014200f40498952807b028401e80bd205a3cac01a809120e202fc0049147228a0ccc203806300fa0e748a6897f229e029c8a5815322da30e4385871302ae3ab43c383bd070216f47d885f91d1e02ec05b91311fae086483540a7817a40b405f8009228e01f47138e2927d648bc1fe83f907f601c47eb80b71d1e05444a49140814341c48a284770902026ea1a914a807b02f48168f2b20e202fc0049147228a101c01e9142812302f48169071017e00248a39145080e0f7c048914307c23f5c6c48f2b007b22b401e914b0192010c6bd80938f061e1c92286eb01425062048d07107be4514a5e8fd701224a847954091816e02f481680bf0012451c203807d085e4fac19b914b0252054c1ce8e8f00e24532047c5af098d01c63188625042d013e1d2839d22921a748a2404b88ee423a01dc48b084210a421683891cde14142778d67135e131a004c0091fae104c1f88428801300ec08f804b08ee021c03b819d228600ec05e902d1e5602dc02781432146002420d833d091612448b3914b20e208e40a680bf02a6491474786e908224dcc8a79047229900267958477033a450c01d80bd205a451445680090dc61df49738d7b014e024ca0c8168809f3cac05b80bd205a06748a18043009e22b40628134809f012c05e902d033a450c021803b17fe122c1ef914b01221bb40a6404b833a00ec08f804b0f9a22b2025c0bd00760674816804b2146050c08f8f2b2286010c09a83df25b5012e03b803b017a40b408a9071017e250c8a581531d6208e43e69145012612040388e8e807b45b424087130f0e35ea01dc03b1fae00f40228158807b012c8a5803b1fae45241d88f2b007a02ec89883f107da22cc8a2839b08f202f481694bd169a450c227850b1831012e01d8fd707e200ec7eb809f017a40b404791430086012c85180c100f2) (q (ReplayFast.packedGroup 6 0x168ca3c4253869a168c7e98f51222908d62aa932d163e08d458b85b10bc2394c55994a703fd091e33d85991b3908d62988763265a2c7c5128b210bee08d455989a9225203ac42b85870fc108d63b18a250463163c81c8e5b290508be0068034844f0b5420641f78d9e03aa0f8c00d05aa2eba05bc0b707e90776134817703ba345a0d0c0df009503ae117805f80be003416a8b4080bf365c0d080eb00962eec0038ac12062017c5ec80d9095210cc78641a1845e27340d08bf301d6012c5dd81f1095240c45ec41f183ee27340b881a117e6089c0f841f783ee179c2f0842e844f07dc5dd94430b322fb20f8c171139a06845f980eb0096037c0f8822703ee510c5f68bbb02624124822837709862f62113c1f70bd205dc52441f1852e05c44e681a117e603ac0fb81f10a3a16b48e3854f0bce46ba0f8c0eb0096273406f817103422fcc0fb8bed03e216c45f88177149217a41188bef0652089c5a04231852e012c33286a30a3e386c9db834927aa26c434293d083e303ac02581f7177608c41a4834b29222f120d0c0eb00964ff400394450c6e2b02075cd9701d607dc2d885e1234e51347298219046903ae0758bbb17e2001c56081a125162d0416a917d20623fa45f68bd917ea0ddc2fa91cb061a4772075cc0b17e63b8c6058bf3094a45f411a80eb03e22b02075c1f701d610ba0f8cc0b17e612948be8b4105aa07dc5f68235033e2fc41488a4900be002491681f083ef365c0fb8663034248ac35041f797d607dc113c685044d08e61a685a302f648e452e4235846a07dc5f5423597da2d042d885e1234e2eec14d8bd906ee529c875423197da2eec9bd91c517b24f048d041f783ee08be0038ac083ef07dc2d18bba83ef2d04a4f8bef000e2b040548bf3075a07dc5f6422783424a2210cc25f238d085e13a93d883ef2eec5a0867d033e4f4416a81f90eb607dc15e41f982f6342a0fbcb41061e001c7758ac114922f7452e41a1a0622f6433184a5098a085c5dd800700961a5c0fb81f917da1eac33d83770fce017c0d08beb0b622fc42c88bef0d46176c28f80cc83430d3c0d0421797b213140258433000e2b0425291291682017c16a80d926dd07e6252804b0866114c06c805e83ef001c5608bbb03f2012a0dec2c70a09017e818805f03ee2f642628bbb000e012c56081f917da06f45a0922d04070b540ffc19f001106f6818943517ea1a14006903117b2017c5dd84c50096001c56081f90cc62f645dd8bed06ee273406f8dbd208a412c9e087c909fa06f436f8be083ef40c45ec805f177613140258007158207e45f6837703ee003489489cd01be41141868e6b05ee2fd20fccd6b10862fac2c389e083ef017c0038ac116820b54262804b20622fb40cf800924ea06b45fa80b30a120bdc06f89cc80bf40c4945928922fa2d04328865317da2fd4704819f15820b54004927524c206b491681410166142423789cd05ee037c02f41f1861617a4a4a8be1098a45f48188ee317ea141423a832b17b22d046bb84fd097e230c15d41ef912e1314629865108e107b645c89ee83d3361c75c81e7872e3aaa0e2cdff0065067602d923a82eb316c8f6936682e7025c054416982ce4acc1174159869611820abc86910450556a16854c829f001c84b414d8ec617dc59b414b82624a8c07c413181f248940984135a36a46c41cd8f5a82673cfc8bc81c721c904c61a08550825f19d433d8cf281ef14842a840e5a34644240e38f6881c74a0c86e40d78266405a06ac66514c1034e0b080d680b713bc2f193810d4a13bc2f180e501a603dc07183c900b64afc06a8e4082434e4454d8177164d038e09085e309de038a094c4a31c15048635284ef0bc650dc090864b05da1aea090c0d3084e38ac8f840fb8946441a07bc5e309de0f343e389e70ba5038e00990050ff50356359864b24a1034e18186a509de178c06a83cd01a6038c35d864b05f607dc04182c481cb19a486b40e38d4a0bbc26f86bb0cd2016a06bc1ff20d6244206ac5e309de39043248da905ea1acc041842727c5034e2f184ef060e1a9435d903d1bce519c06981ef0589034e325830728ce500c2138e2a81a300340038aba819700342ab40c9838a424a062c00d0d9203063678bb0816f147c6c7818103120a4c1e9802e814f026444140a5a05640cc0da8ef68143196c2a184728137037c4fb408186da1a42025c04b00e30114653805f1322394c94e4045808a2644894805e808b30742d1817b0a62017c006804514d226442498bcf04fa250465585df00e216bc94e40719322017c945804514d20c2c2da827500e208bc08f8069a0160e0a02fc04514d22da418580812836017c653800715da0b540bd806904ea1794038822f02ce0022048d4a721c501a65b4800715da0b5413d80811952017c65380691959017e0258b6905aa2da4040941b008a29a4185805f001206ac3e1926107720342040c0812539023e7e7944315a6015c5ef4081935e2642038c991008a29a402f800d09262f3c1958cb1061e001c576933b264a278c3a6812b2646328c3638d05040232b40ef898280bf2da4a0d922900120b54025404f80164e9a022d29d13220114103800715da013c5b4800d2252124c2d78bcf19524fec8658a50809f01146538c1d0b46001c576817905622674a4f875319561f6c1d68e611951) (ReplayFast.packedGroup 6 0x4a2c8be83b902264a24326903f03fe06fc77c40bd831602f488281b51ec906fe276846b0a0a097477b9033037e412a0ffc6a1254245f42da92890c9a0c2ca2e903f2516538c0f7d46d08d6042a0d0c00722fa0db4596411383de4a2432980d91c1245f40d08b2d06b207bc944865301b238248be811303422bc443f81ff0d42161c327864d0b622b54591834f24be27ec3d587630fb62274514830b1dd6538c13889728343044c0f7917d055e044c0f7917d0d920682157ca0b01be32f20d0c1a113f1044e06c8113055d0d663638b28855f07bc8be82af1a4a1b3c6a442af83de45f436386c91a4107fe0f7917d207e07ee67586c919b107be0f792890ca60364704917d0d4240fc945835903fe0abc650819f03f60b5457441fb83f60022157c2af01b2044a157d03f03fe357ca6241ffa512194c06c8e0903de0d640ff82af06b60b5457b42afa51645f4944865101b211bc35c83b9207e38e428281ff03de194c704819f05aa05d45849173022612b416b41ff83de4a2406c865122fa4a2c157846f0d720ee40ff42af86b207bc944865301b238248be86a125160efc0cf800911921f0c9169229035649841dc91f1002e00a4796830b13aa02641578a711fd6078466043bf86b20d6a0fdc0d91c1223243e1922d245206ac93083b923e2005c0148f2d0616026415783bf0bee46ec0fd8311148d0efe3b189cf13460c447f743b9a45a4984195435986b20ee406f83bf207e27c21dfc3b901be0d641df84a714010efe1dc81ef077b45f4945819f05aa002491481ab24c2005c90f8be487730d640f792890ca6036470486a1207e2c1c0ba83b9077710cc2d88ad9164e48446ba888687734a2432980d91c1249ca1acd2890ca60364704836d01be0d6481f8461077212cc4f443b983de1a8481f928b077227ac0cf82d50b6200244f688c925850ee68be928b0723067c16a817b001248a488143598d8e0d6406f81ef08661a841bf85b10d9222a44fb437f8d9227f21acd2890ca60364704836c83df4a2c0f7837f0d924e720f7d2890ca60364704866b22fa1a8481f928b0b6207bc5578ab715562ad41bb811307222ab20f7c0d906b2044e35085b125121944681847128da40fc94581ef0226042a1acc37f06b61a842d892890ca60364704866b22fa40fc9458358875b1b245ca435981be26fc4dc8359136e0ddc1c8c4a907030d3c426437fa512194c06c8e090ca245f4350903f25162e145d48abd06fe16c45ad8ba507022dd406f89c6870305ec681824705da2d8a1bfd28b19a22ec21b6c6c902e90d6e364804a86b32ad406f89bc814f13c44ad801106c2179c0778e4d014d0d5e0bb8a7486a74cfc0754347974e0ddc5c043418d9e2e8a19fc6cf1701091e5a985310b46091c5ae84c5112e3fa48be8651172e16d4681851312ee03646a180ea848f0d3412385a316a5091e29e87d524e21f3c4dd83e900962d4c1ef8531168a2de426288971fd245f43278b9f172e16d467b8513048e2e642f786bd0bb2173c1d88a8d24162e1a091c51f09ce048a19ecd07086e33aa19bc02900460d6c159432f801a13445c1415b8476056c7514329804a004c0c643158d9203aa187c51314ba05ec2c790ce861b037c17dc17b054a3dd422a875485ef4d0401942f582f65182177c51f1ca902dea6f80b6833b06749d4415d91920572176c58d1969085632782148517185c62a425f812e312a097c66f025d03762fe80dc81c3110c07042158c8e085210cc5d90e69033e02b80ce804f1a9c28e86650bd251240aa8a0f0c1a0a2c013408f8b5a178412f8a6304320d7c04742b98d922d6a135cc3d18a101a613a8deb09fe4b94034422fa79e2e7201cc04f0b6216ac01c822f173a0b940cf82ba84c3151c2008dea809f432418585e91ba2512415c82e100160bc4135804f1df209841898015083209d4185910b17c6420a170cdd1083210a215ccdd121923ee201cd0c9007216ac7dc8dd084c3374420c82750bd2098430d86a306264e9c9ec40399302327c34782752192199414882b90b0e0bb41f292eb130610a45ff81eb031206042a3854100723bfc20982051c660b840cd83470cc208ac34642e18d1e0b82176c68f0616002ca6c82e185be49e215cc291057219bc64f868f04ea37442f789a702e20b8402580df054a1d4c3ab87e710220bb400593a7288a0c4c34a904f25ba2d3a176c2750bd24f62170c275219217a406e93d885bf165402542b98d8a3492148c96d02eb49dc58e823506162c8456882b9163219d42cc90310de22bec2d88b17052205d444b8adf0c9a3cea15ed2290f8613fa15dceeb245a002215cd277135e2c72149c5ab10e1007600e80e284bf16bc98a82f104bd0a46025834f15f627044d041758a2645943ea87cf02ea48440258ee3156508d693982350bb20aec1488987265a2c7c15d85b1162e215c56885870c9e0a4a148c2b9265a2c7c15d83730b62063c42b829115a22c6481890ff06ee2bea15dc235057647849968b1f0a3e214415c91290c262acc58c829103fd0aee9968b1f22520ae458c8ab3033e08d42ec8b1710ae063c2c7809085734cb458f89af24e50a4e81888970f2108d6939823505230034559932d163e28944d78b1920622bec568837710ee2c5c2d885e1294e0a6c8754235846a2c6499689af163d09fe262804a84d3))))) (q (q (q (ReplayFast.packedGroup 6 0x6ba089c015004600a4089800b1b5904260b8811d021106be06a941482130a3c08481d300560054014802320a61a2c82f833b08423b9c4c79414823b0a3c01480230056111400a800d1e160474332871b01aa090a089c6650cba150c88741019b7636f435d40c982ee05ec5448a19111a29aa052c97526e101263648ad8808f05ec1ab4043846e0124993402d808e1a840528007005a16c481f80c915fa144c9458aaf033e118443a8b070b0e4a2432786530c9a45f4080818f1442010c5e9823110ee1f543ef87630f9e1d242ec8e650bde17440ef87c30422437c132839307064a8486c4101861609d42f281af0ec617dc45f40c98192001c016836c81931a8405280070b6200b402385872512193c329864d22fa4a2c4488ad9157a2c9c1bb9211033e21dc3f18a310fae05d413a82bd035e0aec256913901921d8a07ac6c905210296003802d24e502060038290805b011c08992890ca619448be903f25160294016808102020a5c16a82030f860ee40d5922d035a47c435c8017005202cc09c80f50a120b4465c904a82030294945802d05550206016808125121944845842e805b1a842d8804722fa4a2c01681dd0202067c16a82ba82030a5c35085b1031e00b41358047207e4a2c0808857142e05dc1de84ad14e9040635085b1005a09ac04080470226161c8be903f2516040413d819f05aa0ef415083a121f904061358b7b174a091c5ca402da512194404086a10b620a5c02381130b0e193c329864d22fa40fc9458101126606bc0c7817b03fe00b436490390fba1f7c3d6875726222d6c5c28c5b037d00b60bd802d146628dc522824786ee13ec25691171cd6446a016c02d1f5d07fe0ff9039147200b452a41ff82f61f743ef87ad0eae4c445a9824716f2316c02541af86163bac0d782af037b09c41904101a51645f494486a10b0e044c02386510102040481f817b005a06f45d68b9f170a27ec0dfc2ed16ea422c5b141bd8d922de41238b99199a012a09acb7f147e2dbc176830b28ba2d7a016c17b04f6067c16a839100120a840168f528203317c0bd90930fbe1d5c98893e481031a84080862b25121934080903f25161a8495085b1037e042c14b88f508d606bc040826b22fa4f043318e4110320c940869435058e0bcc0ee81bd05aa04d20eec3ad174906f60c7816920de0ad4882416983ba215a080c16902024a2432680bc82d3029414b804702264a24328917d207e4a2c950819f05aa00241dc81ab2452498435c8303005200ec47a813905a206f465c9105233e071c7b24101810202948be86a1207e4a2c5d18b811482151c62093c1068e05dc88b84ad17350206052810125160aac29882972512193494592a103fe0c2c77582750bca05a41c180570e5202020ffd03f22fa1a849e0928b2542040402385130a620d2414b81130b0e4a24335818f142e14e43ea87df0f9e1d5c7f281ff06060ee41c186310d4107fe2c38b39167a0ddc3188563118e3c720eec6c9024106be18594e282030b5413d80470a260d2408986a10b0e25ea052c6c7035e35fc16a903f014a06bc13d861d008e044c944864f085a04040ee84190b9e0a7c3a987e70d9e41342c88ce083bb0fec21741bf866e51b20d7c047207e4a2c5c286a1035e4f941bb917d014a4f042a3861d251219345cf84ad222e05dc05e8a44835f1a8430e86e08343166c5ba40a5814a4a2c3638cd0831712a49a140a5a5161a848be92890c9e011c30e80a4805b0e341c7802d035d02960cf82d50b6a0024916922924c23cb42a840478d424a24327917d207e4a2c0d080a5031616c40238b971a4209ec16a81bf187e47ec13141bf8b0e01b497a81dd1b5e2a2a023d28b207e45f408981a1014a1b246758ba91a4a316425682d5209247ec02382628317068414b811322fa1a8481f928b037e081c0c7818b19d62ea4692812105aa440c2568c5883170a5c103818f0b0e1b245cb8a8903160b548818c3f07260e8487f856b1e3106fe8be928b037e2ea43648b96837f068414b81130d42161c944864f0ca645f40df817b26221d4c3a687db2646424c0ff894d1a4a2a2c68f89070bbe0abc07583111a0a077c44f85d5083e1b1c86686271a410abe0b28c831bae0f744b041ff83420b540df86a10b0e05ec08993110ea61f6c84987550f5a029494486530ca245f481f81ff1cbe1b2454f8d45197a0c2c2388e4d1416097419e8d071146463c60241ffa2fa40fc3648cea837f45f469c40a583420a5c08986a10b0e45f481f928b069202940ff85b10316063c0df8a9514ee28f452c817b095a4ee20dfc1a1052e029435081ff0b62063c945917d0b0e044c1a4818b207e05dc15782d5037d0abe921826b220612b467141ff814a0684350858722fa40fc94593c10b6a151c1578b971a4230fc0ff8a8a855f1a848be85b50a8e02940d0903f25161b3c6748ba7153a310425682d502ee440a0ffc27b05aa05dc0ee90ff0736440a0dfc6c91751062e5cb8d15151609ec0be946a817b10bc1fc8be6814b0c2c0d0829722fa40fc94583b92542062c05281bf249651dc100850504ba23d492a80bc837f02940c592a1207e4a2c159810a814b062c350830b25424a2c8be83b903420a5c089903f0a8e06fc0ff82010a0a097405241ffa4b6042a0dfc1bf0a0a097405e41bf840246ba0c5c30b2542) (ReplayFast.packedGroup 6 0x7d40068b8f0d9e2e1a0fac00d03ea2e4416d8007156107d6006802d135e2e2c0ef81f517122d4481884c516ee2e1c6698b6683eb077c00689af171616c434d8fe9170e193c3418b6722262ddc5a88349192907c697a858080874b9402141df9876077c0f88d130b5207d416988090fae1d3c0fb8d01000e2c540bd933b21262fa40b98d0c83ef07c468985a903be07d416988090e9e07dc0ff8171000e4d1c58a41ff83e2344c2d481df03ea001c01981ff162907de0fa81f11a2616a40ef8007162a07dc01981ff93ea18dc1568ca483ef001c58a8b9303e2344c2d481df03ea0b4c404874f02e24cec5f4819700ed07d60f88d13001a0b645c941f183ea26bc0f88d1083eb077c68381f51a0207dc5c9800d19fe40c466a82ed06ee31d40fc84c512b608a20fcc3770cf6077c1c08ca483ef07d46808d07000e2c540fc87e3242240c466a41f59a0e07c468885e10b6244a49bd94a71726335414d88aa83e31b3c67f41df8386344c25c8cfe8387129401641af9fd6092410690ec8323019c6dd40ff8cb611041bc40bda252210c18581dd077222bc0d781dd03be0c2c42191290772002434d864f0c9a1bc413780ff044a088421581c303220a8c05e854a8387070c7b441df8616210c89483b9036d077608f802c835f44a401688430de20c2c08f83b9035e22bc91080d78632035a0d7c69b0d06210c37881af040210ba0e9c589054906fe3668234833b2e0c1018b0482b3003457282d516c1048e0f8883a815f0bfc197409d8b1e4242047cae51366023451740898d46193432a86f5015e51142be85f10f2501f61f5837304c501ee57a87191625005600a86c50d9a258a03cc345033901de18d8e4306063d24195407183ea0224091403789ee483421b867b06ee12b45794015802a01c40df8007006e1b2449f4037805a131410f903100f201dc03d87cb0e4e00dc03e89031bc620aa03ec02d098a023c27b8437206200b4262807b0f961c9c3e287b50f52129403c807d00ee37dc6f18349013a252c94786c911d902767e78825110e20d201bc07b0f8a1ed43d4887310d621bc21b84f7110e00dc43c8d6b129501ee03c807d1b7248344814071802a01e403e895d126240c448f843700e2001c0ba821f09a64cd43e580eb0ed21712038d031123e10dc03c807d000e134c0ba87cb0ed2171407589630926001c450817500e240c448f40718cf21ad401684a500f201f421b84fd09aa1f143d487b5098a120c46c807106ee497c62d894b06923f3c4a2401580f201dc0df802d002a001c03d81752062131448f88d900e2087c99a84ef106223c46f187c1264101ee00a800700f61b24420407b8606087c99a949509de077403d808f8d92245a03dc02d094a01e403b80df1bc61c843d484571cbe40c40ac88ee802b001c00a81f7002a01ec04781dd0521023e03c80770b8a1d9c3928de30d8e210203dc02d04fe1b3c00ac08f11c2001c0ef80152252207c03d89af0d36027c4a582190c9e21440d6809d01e70f44214409d80fa01dc6678fd880f737cc328869a802b077c0e98663005a16bc34b894b043202741e6807b0c4a3e8404c865b002a03ca03dc07d00ee01ec7ef857f0c4a362c7ec409d831e1a9403c8077013a027c0ff857f042208747de8fbb03663f0210ec449027108460f5947a83ff063c352807900fa01dc03d8fbf1fba3f7c7e4893709c2285c7d98ef3056e3f5204ec07700f6003404e809f1fb902762bf800d0bb201e403b809d27a61e149ef81390f3a0c5c7e0409d80f201dc8888aa90892005c09c809d1f81077e0e985d9005a1a9418582011aba09d417085af1dd6039c08f827120160c84006838300f201dc92a821d02723f020e9c5b10fde074c10082e083a7147c0fe940d1b1a4b6a047c8e1000e01e403e807700f6074c0ba896301d6253c41885c50eca1d9c3f487250b9234246f1894b128a01c49b690e7011d074e0e986c911a10776364888e83a700b403c80770d92223c42085c50ece1c942628de3122d06fe4cb86c912b906be282825d23bd0686721831b09b105e600680a882db4c6400386cd0d8a02a415f816d1a5642ac3ef87570a2a1a3c94c800d040e14c4148818f27f6171c5a680eb01be25dc4c8416d8d9a1b140bc80a9001a05cc075816d1a4a40e43ef8757267602020b6c6cd0d1e05cc0758179253202a415f800d040e14c4a0f852503be001c148818f07b237145a683490256218c9b241478152217208ec31f0169044e0d08b8481470d4c14840858106021405580ad014503be19a8a8281cf179497c40e1a6be08da028c6c9166d008e011810901ce0c2c6fc8df10b4a10840288d9b1bf20e1434584390cce48fc2e09255130a08aa028cdf11bf210843338f4707161aac81a402380a2008c260810701ce1a2c18584390cce385c23680ef0d6a1aac7ca94cf01c205b48294051804637c46fc842109820424073830b08722ef4a3692ff066a431c829802f281e1ad44cc80510e0a215411b40238982041c21c85eb290a340c1b1830b1f2a039c345843908d2127c49d83350842503c6cd84390cce008c30f410981ce042442f8107098215ea084c655124a003490f871a81cf0c2c07394950c69039e0a3828d0d6a431a015c5d1258e1752011c02b004600a407390530212496c1598113088a0a3c014800d1c1a)) (q (ReplayFast.packedGroup 6 0x2544428e9e812b0254604813510121e9c3a782bf001a055c0198171267612ac0ac829d0c7e4d4431b8451069627220accbc30c6e272a0abc0950d1e1fdc347815702e24c540ac8095198505662f3851d02ae05c42a8836506924c540f18c09026a20243d382bf001a18dc28e866508a24974218843f105a1a948034157838206cc0c0851d02b20254604800d026a20243a7933b09560a5c33286890f4e0afc347829d054a18fc13c8157227a1b2c4e885ab14c6275426385050692481c2288bcc83670254604800d026a20243a7933b052e4c540d941c1812a302414b800d026a20243a7933b034606ce15286cb13a1025660482970a3a071404a81a303990256604800d026a20243a7851d038a05c499d81b30cca1a240c0819b012a1aac7018660836704d4404876129be17f445d88c510a622dc82b84fd11a5025628e81c5030217a40b88c09026a20243a782bf033606cc96484b1038216ac531944d1d9a11a404a83ca8383003409a88090e9e07020d9c51d0cca1a240068eb7036619820e6c00d026a20243a7817103834cec3658c0c8367197c13c88c108e5064625c804a82b306244aa8032826b1a3c94c81590d9a1b14347896503222a4c0b68579026a12949ed80071ee60bda09ac68f0d9a0afc00686c503222a4c0b68579026a048c34a866f1a4a16ac98a80e303fa4b640f0918a8323056436682bf001a1b14011804b0322001c148863714010646011928482b31b3415f800d0d8a338433884b10d2904d609a8fa7096104d636682bf001a1b1434a86711f4e3382091c6cd01d5033633280cc802b00549654113802a4c02018c015006103d600a826c81a3064474140c5991629940f08bc680f74c8c938812b065a373a01bc081000e00dc939404986061b0442c82f8806f001c01b80490102031403d85b72062014414880f5165a2c1c1dd8af681972b2c047c34d15b501ee4d7807a806f012404080c505b2003406589af164a1bc40c784a3145e21c41e780370ec6168c84987d526462cdc1718ac700b6056404782528197003406580aba45a49d40d69261015602cc16193e28197012404080c505b21bc40c780cb079e128c1728b2b2715032e378818f03ba06da062c007006e031402880ca818b001c03d40c181524a1a024c007009202040068aaa81030b6c0604049801a012434780c10102001c55e408180921a3c0608081001a001c01681751572130c2628037135e2abc55680cb156e334c55a4049818a034400380488103020400386cf03ad031616d80c481031a3c06086cf0101030606282d5052e0034060903100a200dc0658113174a2dd45ad8b8502f609a2065c5b10bc21a6c37886510c9e3fb48898155254636b40c6935506d63e7402d84ef1ab24562060c0cb05aa003406081138d92032e14b803705aa0034818805100962e7c0658a39273a05dc16a800d16a62de401684a5135e2e5c9d2811316ba016c9e8917f1375044e2cc867706964c8493787ab0d7a1e343f382eb0ac9032e028804b05aa00345a9903116f20a5c1008b5d26421eac3ed86c7173626bc7408039172e14d45ca40c5801a0b5414b81b280a313140164037806e00b40f88037005a00340d98037005a012636681d6806f07d400684a500a2161c03d9031098a031401b8049172a0a440258b5316f205ec1a78c5b0f5626ec3ed81128093161c006804905ae0cfc065834111be05ec367834f18b61eac3ed89c3022714e431e917e809300344d7804909ee044c5568ab7155642c455a4113801a0ae400689af009213dc21b811311322db45b58513251e05ec3dc87b304fa0a643eb8b3b1662424c3538a3502ca04d2089c00d135e01244f086c9174901262308b7b16fa2abc5b2817b069e144c21a83e70a7100de062807b098a01448188587094a07d416a8291022626bc01b846115fa2bfc5748875069e1394289867d086a114432087630f560a043ed8abf02ca2f4a01bc9af05aa0a44024867f09ee10dc16a812303822c8c0cf8377006e4a3c93783b10f6e0d2c3f38ae111aa158c2f185ef0a22145c2e78762838319fc16a834f24de0ddc3648b2c82472bbc578921127624a3a089c2d524e5031603d80512062161c25281f50b620b5c06282d50522044c3678b0282270b546b581130d9e2ca2089c67f09ee10dc0cf8377006e4a3c1d887b70fce23542b185ef0a2e125a062c05100f616c406240cb8d9e2ae2062c00d018a4e7a03dc7ed05b60702028c4a500a2022c06586f102260f3c0e68b25145e168c09184c115ea0d3c9d691ed00f50736028808b0226070600682d50367535401a4123801a022c01a86f10946063c0fa80af09ee141488f411383ea003481888430eb2048c58482d50381032e028800d05ae032c81884c510861d6409182f3161232e412e82d50d8e044a091c00d036648a4930811f0c31032e045812301160034367803480a3003406584c317f600d402882d5001a5352028c0cb09862fec006805081972fec10c81cd019508660e681f1801a0b5416c805180a200d20ebc00d034a2e720e6c1f5001a210c3ac82190366097458482030383304c27c84fd16f106ce0e681c1036607c488f41cda2ee07340eb90e125ea3cda10cc69b0c9e210c0069229225e0ee20fac1f505aa001c14882118d92077a0ffc6cf162107de36381de83eb) (q (ReplayFast.packedGroup 6 0x3a1403f808b1d6a423c0608ea6811723a4057408780fe021c04580e11bb603f61cd809c81c3423c6ec80c187420272045c0870106377a043c07f0032004c357808b08f61204043800d010639b475981bb1c6e03f428086328117198c33387f7011502be3318669015d022e3318669015e021e3318667098e3a0a041c6630cce131a03fc0371ae1019e03384770fed0196032807f1ac206ec700407f838e22c2032c0131ada381c0da8e22804b004c33286b30d5e19a40af80248033082400c86650cc601fc2dd8d871c3a3b2c00d806480ff04543318667245e10b426384150e95019604e80130736071c7334055836236ca00dc4150d621acc357809d00fe369ca58847700aa019c08740198032006a012d1b7031d006e04e8c31003630c404e80130cca19a420a82091b0e39cc03f80250e520e2c1c48477091612447688de500ca15dc0dd8e3a80cb054c0098e730176017435886470c861acc3578ed70afa090420881d70062043c92294188033015c00986650d66199c3578669031e1ca46cc837107fa0382009c019002602743328663189a09d4a22844a803300643328663299207c200cc08301821994331866900ca16dc3fe8d871dae487c00b8019101a0e3471d8eb90aba0b940458e8880cb04a404186650c8e190c33186690afa0fdc0328d87189a511413a818f09463582032d21f00320192041c6670182198c04e8083211e04a403f84c70049020e04e80c10cc6199c09480831d720e6c2638eca810704a43328663189a1ff431483f6802719943348207031e004a03fc3a507423aaa012cea507463b2a00dc1e900363a846be401b872a0e746bc40138026081c04e80c10cca198c3348129003600946268629288a0fdc251908f291607d2012c2070252009200dc129013a0304332866323f61ff475c8dab25ca200c0f38d868027081c33286630036093c094801304ee18a41fb87fd0105009633286691c3a4ccc0f14013849e004c3fa401b810e027406086b10cca199c357801b06d22f2c012807f073a4a846b4820d1ac1020e06086630cce18c40ae401b810e027406086b10d5e006c0418bcb004a0e5403f40838cca198c333872b040e19a40c4407f80fe08340948e5680ff04a470e40259c260834725401b9c22083472340138026020c012807f105e1acc325917b090a0034787801b11f9075e0298938818300dc06081298cca198ca6640c1818219943318e89057e04a413a8c4c825319943318669031e04a2060c6650cd2075c0c780c103fa198c10482010d8a128a0ebc26f13b607f4332866318423c0c0eb86470c861abc1c38fb50dee3f1a104c6650cc63132060c1fd0cca03040fe86650cc6354c6a0859d0b763a22102c34f0139080633286630b7638720fec63113b609cc32381d7289e02d20facd61074638420ebc1f50cc619940eb85b283eb075c33286631a7a07c601b8e8883c719943318669095d075e13a86650cc619a40c785b70ffa00f470e409da4f202744d78e58813b075c93c809d0072396204ec00724f202741b68ad8813b09ac0bd826b24f200dc04e830f0fbe1d5c99d81f10d92078c5ad41f1a4f203ac2498b5283c7124c1ea40858aaa0ee41014071810a0c1c03841d798b21b2461f4191896e06420d7cfeb035e08247f340fb831e03ea0e6d203240e132c86841a58ce619bc95b8df5137e16545ab419b8d9a202414890ad1815062604585a083030a4499d80ea82bb131c4bc403f81b200fa085c6cd265a012c0d2805f04ce18dc4cf89d7252227a2066d2a31b5a04e453c406390121d3c01fc6cd014500e62d88fe90006001c34d864f1fda17842a5815500720dac1948645007d013e35583b2807f16c42f086332252057434d864f0a964a84457403980324a8ca2682f116e5009e0cf8aba80170ab426340038006013c4428275061617a431280cd0426002c0f5842908264bcc31182048017013c312800304ea0c2c2f4866500160b3c7cd8623007d000e03180031ba2096c86482c505c2000e01c80270016000a013ceeb0bd2199418586bb0c4a009c16e8622804f018c12c80270bd2199418586bb0072150406682130b5616c486482c1058a23fc279819b0cc21a345ff81b3045500e606680070072009c18585e90cca37ac70d85510cb6195435d8f9b0bda13cc00f8470819b151ca5e8dea816f4b946f5406384ea0c2c2f484ff04664bac03185e9061609d4119866500163e6a049d3e90aad018e2f4830b04ea08cc332821700162012013c5e90cca0c2c35286bb0782075c18586a50cca0f042f480930de216ac05b802700c637ac32d8da30aa102de04985e90cca0c2c35286bb10163bac13883c104ea432444281cd0c0a4332013ceeb1b6a024c18586a50cca0f0440590c90bd206240c0912d00c614742d594470c12239c013915280c73bac6da85e90cca0c2c35286bb04e20f0403184eb0826172ca08406380c602dc190409386161a9433283c11ba216c42d58eeb0bd21aec003880b27d6098416e82130c46024c0b594e709d61a34263865b08920f14066810a83af09d44af84fe839b489c96890e8800709d435186a511fe000c97592d481870a446948a91018603aa07bc35f01ed070680282ca837f178497a854c836710f436c41598022088c0c24157837e47dc091409582ae1a2412f809482af) (ReplayFast.packedGroup 6 0xf7c14b8531031e043c094c09d025216dc096d115290244742608368825300dc5a2836921f904768d38288821f00dc91290fc821706ec86c4101a38646fc26590ba809f10f429380b4800b001402740f5800a0c9a079c0050f79038600290b881a300146e540bb800a391205cc00511f102d6002949c815f001488840a7800a455a045c0051291020e00293d480ff0014299407d800a390203cc005247d01ce00286ba80cf00143304065966e09f46074063823a4e3a030c475014d0176745807302ce0f0c0c6405b80563a7a02cc147006651140158c7b000e1a3c02c82f7047a460c25280d922aa1a54404874f0d8a1b2c17490bf17610166a22802b18f6001c04e868f11020162015cc7b000e0274015944500af1a3c36687ed05be4c6202ac4ef002501260a38003028e01542d580070092386c0158171013a064463d8587034a1a54404874f0d9a08d49a382df1375012604e81470056064463d80550b561a3c0038587034a1a5440487a70692015c0a380550092161c015809d0322001c02d81c90215015e0098719132101560a38049000a0c4c8f085e107d60fe4720940c8093051c01580070066012402b836b00064a8a024c1470066001c18980032546018c0a383130c4a051c07986228057051c2f080070d1e017402485ab00aa147c0e292a30a8e01840328e69287a4d540b1802b26623934260868c80cb151c951889500c71894a11862280c3051c02a80490b560174003851f038a4a8c300854702e245542c3868f0bc231ec04e8e3f25ea5214346806122e21ffc25284310d2a20243a78761186a4d5c0c283b100c61b3411a93471375018e00984cf09a62c241528143048901860028dad2546147ca6f86a30bc239a485c935508ba259c48d4055828e017402485ab22aa161c2f08c7b000e01541b089770022036495d81851bba1294031869480ab01240a3805d0bc231ec003809d00660ca4951854700aa004c03084a5097212c411a84391c2e08ac23680d902c2058c35c877101d61b149358a0080c3051c02e803300c207ac6e64061828e17840038c7b00ba01242c385ab22aa00cc0b8805502ae36b409d82fd063a0124318800700ba051c0198329016a10146d685e100aa04ec02485470b5648a495192f526b631ec03080650b5617840a5406598f6098c04e40618c3a027408a84c100120e34a1a806123020914494873d0476082c05c80f480ab00142768e41019901260a3805d0bc2001c81780490a3a4c54531915b288a0ca46d6819502be06fc37a939327e250aa024c1470bc2513402e8007013a06e41948dad00ca03e402492f50cb6150c6f68693025a1e8a024c1470bc2017400381b900ca034ca2680f9288a05c48aa8c7b013a39542a581bf0dea4f6413280550092055c25c80eb046a1b145cf8a93044e34aa02ac00518f60c8c02a846523b5019628f8a5b1caa4b6a02ec003028d015663d8147013a129402a809d094a064497a82f680ab0aa4a2c8399074a3d7a026c34d0139006600180790bc20d840ac40138032004c58d401ba9be4f1428f843909e22efc2964019800e0144818809d0032006c148401980a2027400c802d094a124c00681f7042227cc0258cfb01d600e45628cf48063168c04e40258a3e3bfc04e800d078a35bc14586230afe37bc03e40198026006458d401b95f207fc5758039135e2c2c586834f192a07e200cc21100a240c404e800702ea27cc5c3804b199209ec06f818b0f5e1d5c01b829e80271b140ef4005806e02740098005003239f41c992a11cf5006600284150032521c1c44019800a004c252847702320342009c037000a047c7414005800a027403f83a50c86129433386630fee1924018839b004a127c00d841700ba0e8400980191b8236dc8f38ee700aa019a00cc005013a01fc1d28031073600941d080370c86129433386630fee192424f805d0cca0a0c33489192486294c00c94b11cf5009602e86670cc61fdc24a810d1b85006600986b30d5e01346ea400580fe00c400986650cce00942108005003239b4752833500ca488a00cc0af0061001601280310026198c333800501c239b2002c025013a0e8c01881011d9600141b98573010500160188025013a0064045810107463b2c08784951bbe11dc3128ecf04820f7c05d86650cc63afc19885b7081600c421080190c3a15542b987011c6e16fc0028e511a6e3a5a087c03108421422080c6630cce038624584c6815f10842458508804b0094045d3eb0061009604e80130d62199433386af159e022c05783971cce00940e38e12804b0e5c0188c4f0026399c0dd80251c6102be33386650d5e1ac456780310026398c62781c703763844716802584ae0092045c031082e0064045805b0a0d022e01884170a0e0fac333866505661ac43249158810f15741724083837638da032c69100c9019e70c805d1b6101960ea81c700ca15cc70e403180fe00c401b80130cce0454741809d07420e6c1d28e7b1cfa006c20a91e71dce0e0a02ec6630cce019a018c0370106027403f808b0746006404384770026374c72e8e8902a618947468241082201740098e5d017600c492286b10d661abc0e394190376382c08081d70011022e041874b00fe004c3328667006e397473d83350d22071c7054087806e3a12041c0870116020c763408b810e)))) (q (q (ReplayFast.packedGroup 6 0x540e5412d802a0ce2090c0150e55047600a8186821f00549fa410b802a2e0a084c01518e5033600a8c7e8153005455d40a3802a2a9a04ac015181d023e00a8cf280e300546984063802a2eca02fc015198d016e00a8bc680b300545264057802a2d22024c01517a900fe00a8b36805f00544e9402b802a285200dc01514f5006621d8012802b006400a801b015200ac6048c7b005e2d340b8805b026a20243a7933b00bd00be054801b00321a3c01780030b7100be00a80a905de042a015c5df000601c200dc007265a00ac003801b031e0164404874f0d8a00ba019c9eb01be3262015c01b0056015c934402b800e1b2c00d818f169a00ac02c88090e9e051c34780190b6e1ff402b801518f605dc9fd8d17054a09e44bb80d91cea02742ee816f17ee44641bb811d17b500ae0c7805910121d3c0a3801518f6015c54b809727f62fe200dc6cb003605dc015803300b631ec09a88090e9e4cec60640338056006c0bb8015000e31ec024819b026900ae00a819700b5006e00d8b4d02e2001c00a8c7b00b604d404b819a8037005428f85db18f620840158135012e20241a1874f0ec2042c0e284f106c2006ca068e3f1aae043c1d884cf002500be0038c7b00ae2c9c3168121054900761ae80df133500660548e9f002a176c29293150b56507c0aa801d000e4d5200ad4450152042c02d80150a3a02540e28109000e36b41948e9f0b56298c95086f508bd005602d810b01521a3c05180150342390c9818137005e00cc00c808e805f401452b816126aa00bc2f480030b72513200ac0a90d1e00540a5810b0146016c09a88090e9e02a463d8063007e04f2031c10b200a1a9402d80a91b5a4a8c52b80cd1cf2018a051c6c50286052c02d813510121d3c0548c7b014600cc0b8812c8147004c02d813510121d843a7810b015231ec00882ad0b3e03640b880a3054a04ea0a5c0210215050e1b7805a8217001ca228c7b021504b63668180814336b4327852301420eac35c828680c704b402d800708764eec71290050d1e0254005934901ba16e42138062825b016c1b084ed2996042404a81d103820f240d940a98d1e015c2bc408f8d1e2d342f383612366064a02bc1790152015c1f2808f057e04d440487d702e2013429e408f8d96023a091c8950025023e047805701520afc5a68171026a20243eb909302e612d2047c057161e015c047812d1016001c09186c51791048e00980a9026a20243b0808f025a008c02b814315ce2b7463789aa811f02a404e813510121d3c15f8057000e0f940b8812302e65184047933b1601048e09a8809057e015ca30834f0fae424c635946080af02a415f8c09052e027402b812d28de048a0a1c0a9026a20243a78142824702a409a88090e9e3024091814382f64cea02fc6cd00bd04ee4da8ac911ae2c1a096c6c5027602a409a88090e9e0034298816d154205cc527812d02424cec518412d825a04ec0b68aa10bb202a409a88090fae0afc29890671f0605c411686031cc22a7a09dc0a9026a20243eb82bf0a62424c0b89067266504b60b688208253138c0094127922a004a08ec5671891043e0098a8709f229ca085c057013902d6879806b1e59021e1a5809c80cf29b444a40458bc601ca00ac0032531000604e85a306920bd43e887890e5e01b40bd92a10e1a000401b8531002a019c252897f022a13141d383af221241a41b482b300de103c1fc83fb07d601cc8808333010e02d41bb848108fe4414287922f008a187450e8700816b3bd4486909c810f00dc120824b03b1019e016801580da14c42dd86250c6218742db8555211e02742d1834905ea1e240bd92a10e1a00dc04383a7075e01bc08e8115098e4424876838320d2116c20782410ae215a403380b504f243ec79785ff0029021e84792a1013a00dc043839b21fd021e01b8f1880b304d402c406d82f602742d18037220d000604e85a302f60d34000806d222a4a84792406d806e02742d1817b069a14f43ef80010fba1e3c1d784a507520f7c02087570f4214c403685b70b7643f495083690216021c23c92331e45042e2868e38810f004c90c8e3d084612c4676406d813a168c0bd834d0a7a1f743c7800103860eba000c17b013a168c1ef834d0a7a1f743c7804102161f6c40787df0eae1ccc01b8531021e0e6c31c81270002076403690ed0c6210ba036c199222a43e41b484c5063244842c18086800305ec04e85a3006e441c0bd809d069a00dc87e826500da0f7c2988bbd000232741c14001824e14c41ef836908b606ec0bd809d0b460d3429e87df0eae00dc000829d04f20024033c5690ae2019a093c09d021e0e6c0bd811d806e440a087c09d02f6168c1ef834d0a7a1f743c78041021600dc87f410b813a0dd48fd908f02160ea2020c17b013a168c1a6853d0fba1e3c298804102f602742d1834d07be14c40878129006e4a8487e410f82f602741a6803721fa05ec04e85a3069a0f7c29892a1024e047409694bd1bd616ea020c3df013a0dd420a810f07520e9c252810b06d203bc020410ba22a3b142b9810b21dd049e0bd809d069a0a5c298818f006e43f4298817b052e063c04e85a307be0d3409d811d06d205ec04e85a3069a14f43ee87a1052e14c40c78df900b208e44e28127148504b6096809c823b10bc2d7811c827705ec04e85a3069a) (ReplayFast.packedGroup 6 0x66407f8249158615fc04b816680f7043c0f0831480f34c8c21a812b00f60642036c51f00d901660e9888d02ee0162017c037267600bc152406d82a605e2009c13900250196035848280bf473485e84cb239101168948007019e40c493980010a0500d60c39042805701540684015802a008c0018fa701264aac95c8309133a05d45a140158046000c3538fa725320c0c049804500aa005401592df02d600dc82a402b852e26340258035086a42fc82a8c230ea604fc02f4015852e0054015405f86920814529816b02de03042bc8177019a298c0a1402b8056017a011c0070fd9000e5a280030af200c45a280230083010c94c40238006008c010818e8047001c5a280030af2008c03282e9008204d2032c023168a000c2bc801f009b4aac18480652572013412a402389e2008c1fd9336804713c403e84f1168a000c2bc8023290a3aec1a480d900f20ba42dd806c80f3010c95587ed00ca454402b92fc80cf1fb402b894080cb1fb494c817d00b7010c9554003968a4a64003802300b645a403285ab261a13040018b4500ce151c9558093026e161c0cf87ed02ee26743a9813f01fe033413290df01fa2ffc7a6406780b62472032c05b123a13041b380650d0e016c2f0944d1c2a055c04186ab087201e48b4814f27b1019602d91690bc2513407c849b00b61784a2683671c2a055c5a2916901061aac08280650852055ca3a85e1289a03e409b8543037e05c435c8367089a02b4920835507964f640b0925904ca0a2c01b817301864b6c96c814d039a061403380fd23f1019607a806481074c547d580f90a4621948208065a482059202dc08300b62d14074933706be01940448957079502260418053243e020c02d93370a8e15240788439168a167c1af8065205e4d249ad84c10112035409b8173014a3b9480a80fd01f24032032c08300b64cdc2a485470b3e4f645a2859f00b64cdc07880830a9201f401b85470a8606fc029802300ba0d7c38d8065026e03e406b40838106178498a8131021a1304156849a81070ab4217405b821a016a032c02308721a1c9c9808300f20a9c14a405b968a119c2bd806508d61ad42a584f102ae10e42dc86871b02127425083870162016a032c46b0d6a15440ab86b90006019405c8029805251d492c406588d61ad42a884f1000605c40ab80d90172060c3f692ab06124ae4032808d0eaa1c940a4812b018f0c5404a40b981e250f2032c0370549016e0b28157017101263648ae6804737c46fc842100464cdc0b28156804713040248df11bf210847d384dd020e167c1b3835f18a6008c994846b0171008e02480070d16008c21c86a308b201e40c64049800e40c4011818f00b601240ab868b08723e9c453815d126e127406384651239016e02484f10046016c7a894991239016e95c80650af2016c0be87ec80cb008c955405b809213c401181570d720194317800d00b63f2a032c00d02564272024cee325323e9c75d8023266e13046fc834901de04b43f692ab0af200340be86c900ca02541ec932b0b0e01243fe419185ce4b620c5c06b24dd01260e792d8805f00bc06f8048818b0ed40624189861e018a084c06b1edd036e20f8844814b062406d401b8216042400d804d0149062638e808d0269016e02c808d00b5061e778809d208900ae01f80df005506167c7869f1e2104a60ab81288297052c86240a3878e028a0c0c17300622e820bfc413108901c64d6807109ee023a0bcc15900aa0fcc0098029027105d60438990813b0e5c04e406f80de02720b9c599013905be1cf809c82db0e9404e416b896602720b2c4c90a0d058e26483da82bf1324962415d89924a6a009c4e9002505661e6801282af13b400941538882004a099c6a50025048601b8132823b00dc77e40ff806e4ffa073c03717a100d6006803481cb1ae413840cd806e076a05dc0371a2d02e628490750a0d02de01b871a81030204497407f806e0392039c007034501ae1bb809c80af09f413d805680cf0f7c1d883b500264d2c03340438086179410b8eeb0c4a000c2db806b0086007c18585e506d2013c090872d00e613cc13a92f327d62ffc16e807f017205aa03fc1671b6a13ac328844701fd01ae02181eb00060b842db90a50845010e2f2830b009e09d40218427061617941f883ff00e61a9496480130a0e1f92027d2f5016d010e11984271a6e3baa00fc80b003e008c4428505023a00340038003061609d42f2804f00e651740218eeb0de2039c7b2919f0b6e34dc29481bb1dfe2224004404f801a3a1a00fc27500060c2c2f2800710163bac05d806b00fe010c066897725b2086c18e86a7219210a49f58bff27b24bcc20c85b703e6054c00f81ef009e194432d89e4809f42243a0804e82a710e4260920e80d7004c03585070852517496492d525824b943f240bb9dd6001c18590c9000602ec0b281bc802b1b2400a414d82fe13c496f40cd92ee4b6400185790a2a0334148880b11fe055c0a9814c82af008c04e823929a105360668013076a01c48628505029a10dc18087c5272e1afca68831b23d1054e27a8a850239053686290570199005600a94b480cb0054032414b802a4162013c015004d030e00a80c281f7005407d40c5802a03120a3c0150339050e00a822e827b00540f6413b802a053201ac015006904de00a82e4826b)) (q (ReplayFast.packedGroup 6 0xdf478f8139115e033c201801900a90016001802d0072047c05b842f0bce10b405981151ad600441c181ad03521a1410a8ee9002e0a342a880050115006e0018007006e0044016818f023e006c4d7842d1d2610541c1801f008a008a00fc003135e10b420980b31d260044a4b81a7016a007c0a080170205006e001802d000e063c08f801b085a16d474980b3225201d200dc003000e063c81891fb005a047c01b8011004a18c400d838328261bcc0114025800644a405581b68037000c003818f206247ec01694350236045408f80370d2e18c4312838300fe00ec08e801b0afe08fc05f8151049a048401282b1059a4bec08990b50e1601bc9898f191e9649ec0ad4025800e063c1c1857f006e003400881ab002e1bcc04c8015004a06bc0bd80df14d50096003818f133600dc00a402382d2005687f90fd013a3c62009c6750cee07ea006c003002a00340094015801a10bc01b8027002200341b480070522008c00a8ae915ee13eca1a91c2802b000c4d78027002200341b480070522008c01684a5004a001c1488023002a000c0188037000e0a44006802d094a10cc50e87630092176492e87ab0f3e471482e83e30a22189446e4027801a001c00880cb15990036001800d000e009c01c9306804b2bf45918b2710b60092006c003000e0a4401389af0052081401684a5001a00bc740890717ce1d8c0998435143900be0018205004600b42528007002a49743d587db007a28c427d802e807b0814018889c805f000c01684a5000e28c45148677031500360038291005208140118055041e0fe401b800d238500a600382910022001c40e4027800e49ca012c4fb0315008e8188002803300640804021890e020200fc003034e35ac379401b806e3d6c87d81c7232900661a8809d00bd00563648b06802700e4217401180a2000a006c4f709f22c1a005c17b17f1000e94c800b00420054001801f001a456c4bb80110d120c1496c857900621fb407380c68023016c0058015001a00844bb801325b2108c1d88159002210dc03187ec8027005400f8021001600348ad803d0af225dc01b803100cd003600685790042005400f80310099003600585ab0bc2005400f9315000601cc14980d30042298c7a8851d02aa01746d6818d20f650ac01486510c1240240068071041e010a008c0150006052a006c1570025002e0208021001a006c00a800b0022006401b935b0bc250f4014800325460e3409b9435076e049c03880268033002c0088021287a05840068053065236b46f680150036395400c8c3500c1006600a801b00160084194801125ea36b400192a3071a4d2409b845d0222008c035873701c2006434640238222008400a8003028e006660b82c88017003400a80030032002c9a040198036003400a80030bc203dc1c68011026e52640a5806b00424aac3f6817700463f32008c015001a004411e8025002a00bc093801903d63ac2017c015000650d2012c0150006003400d820f00e2178400880f7071a08f409b80251ea200dc013c015000647347fc806b0279009600a800d0036178400880f7047a386c0b1809f005d0046010801b001a009c00a92a30a8e048c008802512ee18940bf8622804b004400a8003001a006c01385470246083c03880212546150409b940d0762016471291710862129426787c50ea21ed401f80250c4a3a52012c00d003617842a08251002a000c01092a3071a0ca409b81610c4a2aa401291e500ae028a01fc0150006535c084803e80c700540018071099e1f143a8805780ae02ea02cc0db108a50740764011802a0034013854702460084951801102c64d6c017404380464b647f180c5201d00be96c80150006083c0388023028a0c22013c021004e0ca401740278042003400d80150bc2009c02183671f56148c5aa921f036d00be00d800d002a00842f0802700860d9c0f28dad032a4d54014802f25b6296a017c01b001a00542f0802703ca00bc9ec4029860601f40148156805f00540f285e1289a00bc0ab8116805f4b6400a8003005d010e00a81e50bc240bca2680032616444c189812301a6028496c802f82c601c41079205018a464a013c173026d006600c8128803716e4006842f01ba0052006d2990ffa00dc0068021002a007c09b85790a2600f429b87df0eae1f543e7818f0b6e009c2f185d925b2006c09d8a7d0151006e00a8003025e062400d85f700d6157a013c137002a000c8fd80912232009c0359385021500360068021002a007c2db87fd01f50086010801480474aac95c808d0611005600392990086020c0c7802f2532010c0038083065217840118303002a01f402c807701262a9404281370b56298c36e934d285501661818097012602141498136805f020c0039299008641fc0118171005e1d349558991091e4ae401b807b281a0164075807902b22cfca0b830880b34a6400380430046020c0b8802f20fe2644247803700f6038c2f0851f04a204dc1018dbd25724aac3a692a300b21b24047809500c61a2c03c81070592475c05780a700da249c6b9803480f74aac96c942900f640da041c0070fda4a64021808302ee4aaa041c037000e26442479029010600dc883811b0232440c0b68f1881074a6402180372556001c4c8848f20524aec7e582a50ea604fc2c380830c6204641c14083806e) (q (ReplayFast.packedGroup 5 0x400280070012003c5bc40098006001c0028001007200249cf40078006004c0038037002240c4005800d005a129410181fb0012012c84f90be8027000c0028007001600b49149261023e046c01d400f800640c401c833e80131b3c0018007000200e400880090eaa1eb472f929c8013000c0028007000200e401b800b00120c0c1dc800f000640c4005800d005a129472f84330f4a1ec400a8bb1174e004c27d8064802b00dc8d480148013003499f90bf168d001600184930009001e0048001000e336c00080090d9e001e0018039000d00561018a088013000c000803900220024006400f8016004465d800d010a2dc2004c0df2539001e1bf80168003000c01b9031001600340088001000e44a405e800f003205cc0c081fb140632cc4658d14800f000c00080372062002c006802d094a001c00885b50012007c007801506924f0415990ff11ea40a400d806b14060dec659401580060024005903103ba0052007c003001a00dc8188007002205dc42b804706ba003c41f80c9092628ea007c00d000e004400e4009801616d40088007031e4954a638729009e475407c80210069000601b800b001a001c008803102f600642da800f0002063ca63830b009e09d47ae8285232e06ec0044001800600dc006817b001e40c400090fc801f000c818800b005a0814007811f069200568fd8014803f002c034400f80060044025800b000e063c18582850012001424986c9001d00660018007017a063c883400b8006003400889af1ad6210c2c3801f006e002c02589fd1a320814186400b800640c4001801f0032210c2c38d6b135e008c01b800d0016339410282fa8017000c01b800d111a20fc0e9817b0016124c5d14023800600444d7929c804318b4364800d0022026c025401f800a000c6b5800d000e004400f817b004218b401180df2635008e008835a8043007c00886cf0096000c006817b092635ac5ca8003006e00340bd8d6b005a1294003827b20aa26c40438857005631da00fc6cf0006124c6b5800d005a1294008801f2062012c5ca8cd7281227da00fc01f006e00349c18003003e003401684a500220084025401f8006210c2c38d6b001a00b425280110d9e012c06f903113ee27a4102936924b9006e001800d002240c40194019800626bc3648017801a004466280df14250016001802d006e001418580bd12fe047c05b8017135e179413a8eeb01e6049407282dd058a0c844c18115042a402c2e792d10705005e001922f085a10bc20a841317ce0fe402a815f003100160018037005a001c008801b007235ac917842d085e3a4c08f80b3082a104c2f380051b5a) (ReplayFast.packedGroup 0 0x32062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34833 : (runProg 6 (evenMask 217) (s34833,get4 s34833 0) p34833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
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
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h92 h96 h100 h104 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u79 := (R u96 (R u80 (R u76 Z790 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z796 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z803 76) 80) 96)
  have u32 := (R u96 Z1606 96)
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
  have good : Claims4 f s34833 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3837,Z7002,(R u1 Z5 1)⟩,⟨Z1073,(R (R (R Z5041 u78 78) u112 112) u127 127),Z7831,Z1073⟩,⟨Z1968,Z5578,Z1968,Z1968⟩,⟨Z2850,Z6350,Z2850,Z2850⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4299,Z7235,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1248 57),Z5287,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,(R (R Z5737 u112 112) u127 127),Z2207,Z2207⟩,⟨(R u121 Z3046 121),(R Z6548 u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z519,Z4554,(R Z7525 u92 92),Z519⟩,⟨Z1499,Z5386,Z1499,Z1499⟩,⟨Z2427,(R Z5827 u127 127),Z2427,Z2427⟩,⟨Z3412,Z6758,Z3412,Z3412⟩⟩,⟨⟨Z897,Z4711,(R Z7644 u92 92),Z897⟩,⟨Z1791,Z5478,Z1791,Z1791⟩,⟨Z2663,Z6008,Z2663,Z2663⟩,⟨Z3645,Z6865,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4066 u78 78),Z7047,(R u65 Z27 65)⟩,⟨Z1113,Z5199,Z1113,Z1113⟩,⟨(R u71 Z2021 71),(R Z5667 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u104 Z2907 104),Z6404,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4343 u112 112),Z7317,(R u7 Z304 7)⟩,⟨(R Z1312 u58 58),(R Z5309 u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2240,(R Z5760 u127 127),Z2240,Z2240⟩,⟨(R (R Z3123 u92 92) u128 128),Z6602,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z4596 u112 112),Z7566,(R (R u76 Z596 76) u92 92)⟩,⟨(R (R Z1605 u79 79) u127 127),(R (R Z5402 u112 112) u127 127),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u121 Z2541 121),(R Z5844 u112 112),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3454,Z6802,Z3454,Z3454⟩⟩,⟨⟨Z943,(R Z4931 u78 78),(R Z7695 u92 92),Z943⟩,⟨Z1833,Z5494,Z1833,Z1833⟩,⟨(R u20 Z2681 20),Z6066,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3677,Z6892,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4119 u78 78) u127 127),(R Z7128 u92 92),(R u1 Z43 1)⟩,⟨(R u7 Z1139 7),Z5219,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2121 121),(R (R Z5689 u100 100) u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6452,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),Z4400,(R Z7358 u92 92),(R u1 Z392 1)⟩,⟨Z1379,(R Z5333 u112 112),Z1379,Z1379⟩,⟨(R u76 Z2272 76),(R Z5785 u127 127),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u64 Z3221 64),Z6664,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4648 u127 127),(R Z7588 u92 92),(R Z651 u79 79)⟩,⟨(R u65 Z1701 65),(R Z5424 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2590,(R Z5862 u127 127),Z2590,Z2590⟩,⟨Z3527,Z6820,Z3527,Z3527⟩⟩,⟨⟨(R u20 Z979 20),(R Z4962 u78 78),(R Z7744 u92 92),(R u20 Z979 20)⟩,⟨Z1897,(R (R Z5531 u100 100) u127 127),Z1897,Z1897⟩,⟨(R (R Z2740 u54 54) u61 61),Z6138,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3733,(R Z6922 u92 92),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4248,(R Z7178 u92 92),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1175 71),Z5262,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2169,(R Z5705 u100 100),Z2169,Z2169⟩,⟨(R u121 Z2964 121),Z6500,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4499 u100 100),Z7498,(R Z461 u12 12)⟩,⟨Z1461,Z5367,Z1461,Z1461⟩,⟨Z2339,(R (R Z5801 u112 112) u127 127),Z2339,Z2339⟩,⟨Z3333,(R Z6721 u92 92),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4670 u112 112) u127 127),Z7609,(R u65 Z843 65)⟩,⟨Z1755,Z5462,Z1755,Z1755⟩,⟨Z2635,Z5974,Z2635,Z2635⟩,⟨Z3589,(R Z6842 u92 92),Z3589,Z3589⟩⟩,⟨⟨Z1032,(R (R Z5011 u78 78) u127 127),(R Z7767 u92 92),Z1032⟩,⟨Z1931,(R Z5559 u112 112),Z1931,Z1931⟩,⟨(R u126 Z2809 126),Z6222,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3784,Z6978,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,Z7013,(R u1 Z15 1)⟩,⟨Z1077,(R Z5048 u78 78),Z1077,Z1077⟩,⟨(R u7 Z1992 7),(R Z5583 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2857,Z6360,Z2857,Z2857⟩⟩,⟨⟨Z259,Z4306,Z7247,Z259⟩,⟨(R u121 Z1271 121),(R Z5292 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,(R Z5742 u127 127),Z2217,Z2217⟩,⟨(R u121 Z3059 121),(R Z6562 u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z535,(R Z4562 u112 112),(R Z7530 u92 92),Z535⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z5390 u112 112),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R (R (R Z2452 u79 79) u112 112) u127 127),Z5832,(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127)⟩,⟨Z3422,(R Z6769 u92 92),Z3422,Z3422⟩⟩,⟨⟨Z909,(R Z4719 u127 127),(R Z7649 u92 92),Z909⟩,⟨(R Z1813 u100 100),Z5482,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2667,Z6024,Z2667,Z2667⟩,⟨Z3653,Z6872,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4086 u78 78),(R Z7085 u92 92),(R u65 Z31 65)⟩,⟨Z1119,Z5203,Z1119,Z1119⟩,⟨(R (R u104 (R (R Z2078 u72 72) u100 100) 104) u112 112),(R (R Z5671 u100 100) u127 127),(R (R u104 (R (R Z2078 u72 72) u100 100) 104) u112 112),(R (R u104 (R (R Z2078 u72 72) u100 100) 104) u112 112)⟩,⟨(R u104 Z2914 104),(R Z6412 u92 92),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u7 Z317 7),Z4354,Z7325,(R u7 Z317 7)⟩,⟨(R Z1336 u92 92),Z5313,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2244,(R Z5769 u112 112),Z2244,Z2244⟩,⟨(R u126 Z3197 126),Z6620,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z606,Z4614,Z7572,Z606⟩,⟨(R u96 (R u80 Z1646 80) 96),Z5409,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R u121 Z2548 121),(R Z5848 u112 112),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3501,Z6807,Z3501,Z3501⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4940 u78 78) u100 100),Z7714,(R Z966 u84 84)⟩,⟨(R Z1841 u40 40),(R Z5502 u127 127),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u20 Z2686 20),Z6092,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3710,Z6897,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4208 u100 100),(R Z7133 u92 92),(R u65 Z64 65)⟩,⟨(R u7 Z1146 7),(R Z5228 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),(R Z5693 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2952 121),Z6464,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4412,Z7364,(R u65 Z421 65)⟩,⟨(R Z1388 u92 92),(R Z5339 u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2295,(R Z5789 u112 112),Z2295,Z2295⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6692,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4654 u112 112),(R Z7593 u92 92),(R (R Z677 u30 30) u46 46)⟩,⟨Z1712,Z5429,Z1712,Z1712⟩,⟨Z2605,(R Z5867 u127 127),Z2605,Z2605⟩,⟨Z3534,Z6827,Z3534,Z3534⟩⟩,⟨⟨(R u20 Z983 20),(R (R Z4967 u78 78) u100 100),(R Z7748 u92 92),(R u20 Z983 20)⟩,⟨Z1902,(R Z5541 u127 127),Z1902,Z1902⟩,⟨(R Z2745 u61 61),Z6164,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3739,Z6947,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4260,(R Z7205 u92 92),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z1195 20),(R Z5270 u112 112),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2177,Z5712,Z2177,Z2177⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6508,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4508 u100 100),Z7508,(R u76 Z470 76)⟩,⟨Z1476,Z5373,Z1476,Z1476⟩,⟨Z2346,Z5808,Z2346,Z2346⟩,⟨Z3355,Z6734,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z851 65),Z4676,Z7615,(R u65 Z851 65)⟩,⟨(R Z1759 u100 100),(R Z5466 u112 112),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2643,Z5982,Z2643,Z2643⟩,⟨Z3596,(R Z6847 u92 92),Z3596,Z3596⟩⟩,⟨⟨Z1046,(R (R Z5022 u78 78) u112 112),Z7784,Z1046⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5565 u127 127),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z2816 126),Z6240,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3801,Z6986,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,Z7025,(R u65 Z19 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5054 u78 78),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),(R Z5658 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2872 u127 127),Z6370,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z269,(R Z4312 u127 127),(R Z7256 u92 92),Z269⟩,⟨(R u121 Z1279 121),(R Z5296 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,(R Z5751 u127 127),Z2224,Z2224⟩,⟨(R u64 Z3088 64),Z6572,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u76 Z576 76),Z4582,Z7539,(R u76 Z576 76)⟩,⟨Z1566,Z5394,Z1566,Z1566⟩,⟨Z2507,(R Z5836 u127 127),Z2507,Z2507⟩,⟨Z3428,Z6777,Z3428,Z3428⟩⟩,⟨⟨(R Z913 u84 84),(R Z4727 u127 127),Z7682,(R Z913 u84 84)⟩,⟨Z1817,Z5486,Z1817,Z1817⟩,⟨Z2672,Z6034,Z2672,Z2672⟩,⟨Z3661,Z6883,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4095 u78 78) u112 112),Z7101,Z35⟩,⟨Z1125,(R Z5207 u127 127),Z1125,Z1125⟩,⟨Z2083,(R Z5678 u100 100),Z2083,Z2083⟩,⟨(R u104 Z2923 104),Z6422,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4366 u127 127),Z7330,(R u71 Z329 71)⟩,⟨Z1341,Z5319,Z1341,Z1341⟩,⟨Z2250,(R (R Z5773 u112 112) u127 127),Z2250,Z2250⟩,⟨(R u126 Z3205 126),Z6632,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z621,(R Z4623 u112 112),(R Z7578 u92 92),Z621⟩,⟨(R u1 Z1666 1),(R Z5414 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,(R (R Z5852 u112 112) u127 127),Z2560,Z2560⟩,⟨Z3512,Z6811,Z3512,Z3512⟩⟩,⟨⟨(R u20 Z971 20),(R Z4947 u78 78),(R Z7734 u92 92),(R u20 Z971 20)⟩,⟨Z1871,(R Z5507 u127 127),Z1871,Z1871⟩,⟨Z2703,Z6114,Z2703,Z2703⟩,⟨Z3716,Z6904,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4224,Z7137,(R u65 Z68 65)⟩,⟨(R u71 Z1161 71),(R Z5247 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5697 u100 100) u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2956 121),Z6478,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4419 u127 127),Z7393,(R u65 Z428 65)⟩,⟨(R Z1392 u92 92),(R (R Z5356 u100 100) u112 112),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5793,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3317,Z6702,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z722 7),(R Z4660 u112 112),Z7598,(R u7 Z722 7)⟩,⟨Z1729,(R Z5446 u100 100),Z1729,Z1729⟩,⟨Z2611,(R Z5871 u127 127),Z2611,Z2611⟩,⟨Z3566,Z6833,Z3566,Z3566⟩⟩,⟨⟨(R u20 Z987 20),(R Z4976 u78 78),(R Z7753 u92 92),(R u20 Z987 20)⟩,⟨Z1911,Z5547,Z1911,Z1911⟩,⟨Z2767,Z6192,Z2767,Z2767⟩,⟨Z3759,Z6955,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4278,(R Z7217 u92 92),(R Z163 u12 12)⟩,⟨Z1212,(R Z5276 u127 127),Z1212,Z1212⟩,⟨Z2186,(R Z5716 u127 127),Z2186,Z2186⟩,⟨(R u57 Z3021 57),Z6524,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4527 u112 112),Z7515,(R u76 Z482 76)⟩,⟨Z1484,Z5377,Z1484,Z1484⟩,⟨(R u126 Z2391 126),(R Z5815 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3375,(R Z6738 u92 92),Z3375,Z3375⟩⟩,⟨⟨Z864,Z4688,Z7622,Z864⟩,⟨Z1763,Z5470,Z1763,Z1763⟩,⟨Z2648,(R Z5990 u92 92),Z2648,Z2648⟩,⟨Z3611,Z6854,Z3611,Z3611⟩⟩,⟨⟨Z1053,(R (R Z5028 u78 78) u127 127),Z7806,Z1053⟩,⟨(R u104 Z1954 104),(R Z5569 u112 112),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2826,(R Z6256 u92 92),Z2826,Z2826⟩,⟨Z3808,(R Z6993 u92 92),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,Z7041,(R u65 Z23 65)⟩,⟨Z1105,Z5194,Z1105,Z1105⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z5662 u100 100) u127 127),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R Z2876 u127 127),Z6386,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4332,Z7269,(R (R Z294 u72 72) u78 78)⟩,⟨Z1291,Z5301,Z1291,Z1291⟩,⟨Z2236,Z5755,Z2236,Z2236⟩,⟨(R Z3118 u128 128),Z6588,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z4588 u127 127),Z7550,(R u80 (R u76 Z583 76) 80)⟩,⟨Z1579,(R Z5398 u112 112),Z1579,Z1579⟩,⟨(R u57 Z2521 57),(R Z5840 u112 112),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3445,(R Z6796 u92 92),Z3445,Z3445⟩⟩,⟨⟨Z917,(R Z4732 u127 127),(R Z7690 u92 92),Z917⟩,⟨Z1826,(R Z5490 u112 112),Z1826,Z1826⟩,⟨(R u20 Z2676 20),Z6052,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3671,Z6888,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4111 u78 78),Z7114,(R u1 Z39 1)⟩,⟨Z1129,(R Z5215 u112 112),Z1129,Z1129⟩,⟨(R u121 Z2112 121),(R Z5683 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2941 57),Z6440,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4384,(R Z7353 u92 92),(R u7 Z337 7)⟩,⟨Z1353,Z5324,Z1353,Z1353⟩,⟨Z2259,Z5779,Z2259,Z2259⟩,⟨(R u126 Z3209 126),Z6646,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4636,Z7584,(R (R Z646 u78 78) u79 79)⟩,⟨(R u65 Z1694 65),(R Z5419 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2584 u58 58),(R Z5856 u127 127),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3521,Z6816,Z3521,Z3521⟩⟩,⟨⟨(R u20 Z975 20),(R Z4957 u78 78),(R Z7739 u92 92),(R u20 Z975 20)⟩,⟨Z1888,(R Z5524 u100 100),Z1888,Z1888⟩,⟨(R (R Z2717 u84 84) u100 100),Z6128,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3722,Z6914,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z87,Z4236,Z7142,Z87⟩,⟨(R u71 Z1169 71),(R Z5253 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2163,(R (R Z5701 u100 100) u127 127),Z2163,Z2163⟩,⟨(R u121 Z2960 121),Z6488,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z440,(R (R Z4487 u100 100) u112 112),Z7493,Z440⟩,⟨(R u20 Z1403 20),(R (R Z5362 u100 100) u127 127),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2325,(R Z5797 u112 112),Z2325,Z2325⟩,⟨Z3322,Z6712,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z814 1),(R Z4665 u112 112),Z7603,(R u1 Z814 1)⟩,⟨Z1737,(R Z5452 u100 100),Z1737,Z1737⟩,⟨Z2620,Z5960,Z2620,Z2620⟩,⟨Z3572,Z6838,Z3572,Z3572⟩⟩,⟨⟨(R u20 Z992 20),(R (R Z4999 u78 78) u100 100),(R Z7763 u92 92),(R u20 Z992 20)⟩,⟨Z1921,(R Z5552 u112 112),Z1921,Z1921⟩,⟨(R u126 Z2800 126),Z6202,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3778,Z6965,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4291,Z7224,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1235,Z5281,Z1235,Z1235⟩,⟨Z2194,(R Z5733 u112 112),Z2194,Z2194⟩,⟨(R u57 Z3031 57),(R Z6536 u92 92),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4543,Z7520,(R Z514 u12 12)⟩,⟨Z1495,Z5382,Z1495,Z1495⟩,⟨Z2404,(R Z5819 u112 112),Z2404,Z2404⟩,⟨Z3385,Z6751,Z3385,Z3385⟩⟩,⟨⟨(R u20 Z877 20),Z4704,(R Z7633 u92 92),(R u20 Z877 20)⟩,⟨Z1777,(R Z5474 u112 112),Z1777,Z1777⟩,⟨Z2659,Z5998,Z2659,Z2659⟩,⟨Z3633,Z6859,Z3633,Z3633⟩⟩,⟨⟨Z1064,(R (R Z5037 u78 78) u112 112),Z7821,Z1064⟩,⟨(R u104 Z1961 104),Z5574,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2838,Z6272,Z2838,Z2838⟩,⟨Z3825,(R Z6998 u92 92),Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3840,Z7003,(R u1 Z7 1)⟩,⟨Z1074,(R Z5042 u78 78),Z7838,Z1074⟩,⟨Z1975,Z5579,Z1975,Z1975⟩,⟨Z2852,Z6352,Z2852,Z2852⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4300,(R Z7238 u92 92),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1265 121),Z5288,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2210,Z5738,Z2210,Z2210⟩,⟨(R u121 Z3047 121),(R Z6554 u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z522 76),Z4555,(R Z7527 u92 92),(R u76 Z522 76)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5387,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R (R Z2449 u79 79) u112 112),Z5828,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3413,Z6761,Z3413,Z3413⟩⟩,⟨⟨Z899,Z4712,(R Z7645 u92 92),Z899⟩,⟨Z1803,Z5479,Z1803,Z1803⟩,⟨Z2664,Z6016,Z2664,Z2664⟩,⟨Z3647,Z6866,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4068 u78 78),Z7062,(R u65 Z28 65)⟩,⟨Z1114,Z5200,Z1114,Z1114⟩,⟨(R u71 Z2022 71),(R Z5668 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2908,Z6406,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z305 7),(R Z4344 u112 112),(R Z7322 u92 92),(R u7 Z305 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5310,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2241,(R Z5761 u112 112),Z2241,Z2241⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6604,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z599,Z4602,Z7567,Z599⟩,⟨(R u96 Z1634 96),Z5403,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u121 Z2542 121),(R Z5845 u112 112),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3455,Z6803,Z3455,Z3455⟩⟩,⟨⟨Z958,(R Z4933 u78 78),(R Z7696 u92 92),Z958⟩,⟨Z1834,Z5496,Z1834,Z1834⟩,⟨(R u20 Z2682 20),Z6068,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3679,Z6893,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4120 u78 78) u127 127),(R Z7129 u92 92),(R u1 Z44 1)⟩,⟨(R u7 Z1141 7),Z5220,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),(R (R Z5690 u100 100) u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2949 121),(R Z6456 u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4404,(R Z7359 u92 92),(R u1 Z398 1)⟩,⟨Z1381,Z5336,Z1381,Z1381⟩,⟨(R u76 Z2278 76),Z5786,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3231,Z6668,Z3231,Z3231⟩⟩,⟨⟨Z657,(R Z4650 u112 112),(R Z7589 u92 92),Z657⟩,⟨(R u65 Z1703 65),Z5426,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2596,Z5864,Z2596,Z2596⟩,⟨Z3530,Z6821,Z3530,Z3530⟩⟩,⟨⟨(R u20 Z980 20),(R Z4963 u78 78),(R Z7745 u92 92),(R u20 Z980 20)⟩,⟨Z1898,Z5532,Z1898,Z1898⟩,⟨(R (R Z2741 u54 54) u61 61),Z6142,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3735,Z6925,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4251 u127 127),Z7179,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1177,Z5263,Z1177,Z1177⟩,⟨Z2171,(R (R Z5706 u100 100) u127 127),Z2171,Z2171⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6502,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4500 u100 100),Z7499,(R Z462 u12 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5368,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2342,Z5802,Z2342,Z2342⟩,⟨Z3351,Z6725,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4671 u112 112) u127 127),Z7610,(R u65 Z845 65)⟩,⟨Z1756,(R Z5463 u127 127),Z1756,Z1756⟩,⟨Z2637,Z5976,Z2637,Z2637⟩,⟨Z3593,(R Z6844 u92 92),Z3593,Z3593⟩⟩,⟨⟨Z1038,(R (R Z5014 u78 78) u112 112),(R Z7768 u92 92),Z1038⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5561,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z2812 126),Z6224,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3786,Z6979,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3860,Z7016,(R u1 Z16 1)⟩,⟨Z1079,(R (R Z5050 u78 78) u127 127),Z1079,Z1079⟩,⟨(R u7 Z1993 7),Z5584,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2858,(R Z6362 u92 92),Z2858,Z2858⟩⟩,⟨⟨Z263,Z4308,(R Z7251 u92 92),Z263⟩,⟨(R u121 Z1274 121),(R Z5293 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2220,Z5748,Z2220,Z2220⟩,⟨(R u121 Z3060 121),(R Z6564 u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4564 u112 112),Z7531,(R Z545 u79 79)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5391,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R (R Z2453 u79 79) u127 127),Z5833,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3424,Z6772,Z3424,Z3424⟩⟩,⟨⟨Z910,(R Z4720 u127 127),(R Z7650 u92 92),Z910⟩,⟨(R Z1814 u100 100),Z5483,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2668,Z6028,Z2668,Z2668⟩,⟨Z3654,Z6878,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4087 u78 78),Z7092,(R u65 Z32 65)⟩,⟨Z1121,Z5204,Z1121,Z1121⟩,⟨(R u104 (R (R Z2079 u72 72) u100 100) 104),(R Z5672 u100 100),(R u104 (R (R Z2079 u72 72) u100 100) 104),(R u104 (R (R Z2079 u72 72) u100 100) 104)⟩,⟨(R u104 Z2916 104),Z6416,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨(R u71 Z325 71),Z4356,Z7326,(R u71 Z325 71)⟩,⟨(R Z1337 u92 92),(R Z5315 u100 100),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2245,(R Z5770 u112 112),Z2245,Z2245⟩,⟨(R u126 Z3198 126),Z6622,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z609,Z4616,Z7575,Z609⟩,⟨(R (R u96 (R Z1654 u92 92) 96) u128 128),Z5410,(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R u96 (R Z1654 u92 92) 96) u128 128)⟩,⟨(R u121 Z2550 121),(R (R Z5849 u112 112) u127 127),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3503,(R Z6808 u92 92),Z3503,Z3503⟩⟩,⟨⟨(R Z967 u84 84),(R Z4941 u78 78),Z7727,(R Z967 u84 84)⟩,⟨Z1842,Z5504,Z1842,Z1842⟩,⟨Z2693,Z6094,Z2693,Z2693⟩,⟨Z3712,Z6898,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4211,(R Z7134 u92 92),(R u65 Z65 65)⟩,⟨(R u7 Z1148 7),Z5229,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2131,(R Z5694 u100 100),Z2131,Z2131⟩,⟨(R u121 Z2953 121),Z6466,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4414,Z7366,(R u65 Z422 65)⟩,⟨(R Z1389 u92 92),(R Z5352 u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2310,Z5790,Z2310,Z2310⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6694,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4655 u112 112),(R Z7594 u92 92),(R u7 Z716 7)⟩,⟨Z1723,(R Z5430 u127 127),Z1723,Z1723⟩,⟨Z2607,(R Z5868 u127 127),Z2607,Z2607⟩,⟨Z3550,(R Z6829 u92 92),Z3550,Z3550⟩⟩,⟨⟨(R u20 Z984 20),(R Z4968 u78 78),(R Z7750 u92 92),(R u20 Z984 20)⟩,⟨Z1903,Z5542,Z1903,Z1903⟩,⟨Z2761,Z6172,Z2761,Z2761⟩,⟨Z3741,(R Z6949 u92 92),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4267 u100 100),Z7207,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z1201 20),Z5271,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2180,Z5713,Z2180,Z2180⟩,⟨Z3018,Z6512,Z3018,Z3018⟩⟩,⟨⟨Z476,(R (R Z4510 u100 100) u127 127),Z7510,Z476⟩,⟨Z1478,Z5374,Z1478,Z1478⟩,⟨Z2347,(R Z5810 u127 127),Z2347,Z2347⟩,⟨Z3359,Z6735,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z853 65),Z4679,Z7616,(R u65 Z853 65)⟩,⟨(R Z1760 u100 100),Z5467,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2644,Z5984,Z2644,Z2644⟩,⟨Z3606,Z6848,Z3606,Z3606⟩⟩,⟨⟨Z1047,(R Z5023 u78 78),Z7795,Z1047⟩,⟨(R u104 Z1951 104),(R Z5566 u112 112),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 Z2818 126),Z6244,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3803,Z6988,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,Z7026,(R u65 Z20 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5055 u78 78) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5659 u100 100),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R Z2873 u127 127),Z6374,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z270,Z4313,Z7259,Z270⟩,⟨(R u121 Z1280 121),(R (R Z5297 u112 112) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2228,(R Z5752 u127 127),Z2228,Z2228⟩,⟨(R u64 Z3090 64),Z6576,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z4584,Z7543,(R u80 (R u76 Z577 76) 80)⟩,⟨(R Z1574 u32 32),Z5395,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u57 Z2509 57),(R Z5837 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3430,Z6793,Z3430,Z3430⟩⟩,⟨⟨(R Z914 u84 84),(R Z4728 u127 127),Z7685,(R Z914 u84 84)⟩,⟨Z1820,(R Z5487 u127 127),Z1820,Z1820⟩,⟨(R u20 Z2673 20),Z6040,(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3663,Z6884,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4096 u78 78) u112 112),Z7104,(R u1 Z36 1)⟩,⟨Z1126,(R Z5210 u100 100),Z1126,Z1126⟩,⟨(R u57 Z2086 57),(R (R Z5679 u100 100) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2926 u128 128),Z6424,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4368 u127 127),(R Z7333 u92 92),(R u71 Z332 71)⟩,⟨Z1346,(R Z5320 u112 112),Z1346,Z1346⟩,⟨Z2253,Z5774,Z2253,Z2253⟩,⟨(R u126 Z3206 126),Z6638,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z623,(R Z4624 u112 112),Z7580,Z623⟩,⟨(R u1 Z1672 1),Z5415,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2576,Z5853,Z2576,Z2576⟩,⟨Z3515,Z6812,Z3515,Z3515⟩⟩,⟨⟨(R u20 Z972 20),(R Z4950 u78 78),(R Z7735 u92 92),(R u20 Z972 20)⟩,⟨Z1876,(R Z5508 u127 127),Z1876,Z1876⟩,⟨(R Z2714 u84 84),Z6118,(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3718,Z6905,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4228 u112 112),Z7138,(R u65 Z69 65)⟩,⟨(R u71 Z1163 71),(R Z5248 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5698 u100 100),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2957 121),Z6480,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4420 u127 127),Z7490,(R u65 Z430 65)⟩,⟨Z1393,(R Z5357 u100 100),Z1393,Z1393⟩,⟨(R (R Z2320 u46 46) u61 61),Z5794,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3319,Z6704,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z723 7),(R Z4662 u112 112),Z7599,(R u7 Z723 7)⟩,⟨Z1734,(R (R Z5447 u100 100) u112 112),Z1734,Z1734⟩,⟨Z2612,(R Z5872 u127 127),Z2612,Z2612⟩,⟨Z3568,Z6835,Z3568,Z3568⟩⟩,⟨⟨(R u20 Z988 20),(R Z4977 u78 78),(R Z7755 u92 92),(R u20 Z988 20)⟩,⟨Z1914,Z5548,Z1914,Z1914⟩,⟨Z2769,(R Z6194 u92 92),Z2769,Z2769⟩,⟨Z3763,Z6957,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z4279,Z7218,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u96 Z1217 96),(R Z5278 u112 112),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2187,Z5723,Z2187,Z2187⟩,⟨(R u57 Z3022 57),Z6526,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z486,Z4531,Z7516,Z486⟩,⟨Z1485,Z5378,Z1485,Z1485⟩,⟨(R (R Z2396 u78 78) u112 112),(R Z5816 u127 127),(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,⟨Z3378,Z6741,Z3378,Z3378⟩⟩,⟨⟨(R u20 Z866 20),(R Z4691 u127 127),Z7627,(R u20 Z866 20)⟩,⟨(R Z1764 u100 100),Z5471,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2649,(R Z5992 u92 92),Z2649,Z2649⟩,⟨Z3613,Z6855,Z3613,Z3613⟩⟩,⟨⟨Z1054,(R (R Z5029 u78 78) u112 112),Z7813,Z1054⟩,⟨Z1955,(R Z5570 u112 112),Z1955,Z1955⟩,⟨Z2827,Z6260,Z2827,Z2827⟩,⟨Z3809,(R Z6994 u92 92),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4056 u78 78),Z7042,(R u65 Z24 65)⟩,⟨Z1107,(R Z5196 u100 100),Z1107,Z1107⟩,⟨(R u71 Z2016 71),(R Z5663 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2877 u127 127),Z6392,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4334,Z7275,(R (R Z295 u72 72) u78 78)⟩,⟨Z1302,(R Z5302 u127 127),Z1302,Z1302⟩,⟨Z2237,Z5756,Z2237,Z2237⟩,⟨(R (R Z3119 u92 92) u128 128),Z6592,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4590,Z7561,(R u80 (R u76 Z585 76) 80)⟩,⟨(R u96 Z1580 96),(R Z5399 u112 112),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u57 Z2522 57),(R Z5841 u112 112),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3446,Z6798,Z3446,Z3446⟩⟩,⟨⟨(R u20 Z918 20),(R Z4921 u78 78),(R Z7691 u92 92),(R u20 Z918 20)⟩,⟨Z1827,(R Z5491 u112 112),Z1827,Z1827⟩,⟨Z2678,Z6056,Z2678,Z2678⟩,⟨Z3672,Z6889,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4114 u78 78),(R Z7118 u92 92),(R u1 Z40 1)⟩,⟨(R u7 Z1132 7),Z5216,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),(R (R Z5686 u100 100) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2945 57),Z6442,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4388,(R Z7354 u92 92),(R u7 Z340 7)⟩,⟨Z1358,Z5325,Z1358,Z1358⟩,⟨(R Z2264 u12 12),Z5780,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6648,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4644,Z7585,(R (R Z647 u78 78) u79 79)⟩,⟨(R u65 Z1695 65),Z5421,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5859 u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3522,Z6817,Z3522,Z3522⟩⟩,⟨⟨(R u20 Z976 20),(R (R Z4959 u78 78) u112 112),(R Z7740 u92 92),(R u20 Z976 20)⟩,⟨Z1893,(R (R Z5525 u100 100) u112 112),Z1893,Z1893⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z6130 u92 92),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3725,Z6918,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z88,Z4239,Z7167,Z88⟩,⟨(R u71 Z1171 71),(R Z5256 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2164,(R Z5702 u100 100),Z2164,Z2164⟩,⟨(R u121 Z2961 121),Z6492,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z446,(R (R Z4488 u100 100) u112 112),Z7494,Z446⟩,⟨(R u20 Z1409 20),Z5363,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2330,(R Z5798 u112 112),Z2330,Z2330⟩,⟨Z3323,Z6713,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z817 1),(R Z4666 u112 112),Z7604,(R u1 Z817 1)⟩,⟨Z1743,(R (R Z5453 u100 100) u127 127),Z1743,Z1743⟩,⟨Z2623,Z5962,Z2623,Z2623⟩,⟨Z3574,(R Z6839 u92 92),Z3574,Z3574⟩⟩,⟨⟨(R u20 Z994 20),(R (R Z5000 u78 78) u100 100),(R Z7764 u92 92),(R u20 Z994 20)⟩,⟨Z1922,Z5553,Z1922,Z1922⟩,⟨(R u126 Z2803 126),Z6206,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3780,Z6968,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4292,Z7226,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1239 57),Z5283,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,(R Z5734 u112 112),Z2196,Z2196⟩,⟨(R u57 Z3032 57),(R Z6538 u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4544,(R Z7522 u92 92),(R Z515 u12 12)⟩,⟨Z1496,(R Z5383 u112 112),Z1496,Z1496⟩,⟨Z2407,(R Z5820 u112 112),Z2407,Z2407⟩,⟨Z3386,Z6753,Z3386,Z3386⟩⟩,⟨⟨(R u20 Z879 20),(R Z4706 u127 127),Z7639,(R u20 Z879 20)⟩,⟨Z1787,Z5475,Z1787,Z1787⟩,⟨Z2660,Z6000,Z2660,Z2660⟩,⟨Z3637,Z6861,Z3637,Z3637⟩⟩,⟨⟨Z1067,(R (R Z5038 u78 78) u112 112),Z7822,Z1067⟩,⟨(R u104 Z1962 104),Z5575,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2839,Z6284,Z2839,Z2839⟩,⟨Z3830,(R Z6999 u92 92),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3854,Z7005,(R u1 Z12 1)⟩,⟨Z1075,(R (R Z5046 u78 78) u127 127),Z7840,Z1075⟩,⟨Z1977,(R Z5580 u127 127),Z1977,Z1977⟩,⟨Z2854,Z6356,Z2854,Z2854⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4303,Z7242,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1268 121),Z5290,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2212,Z5739,Z2212,Z2212⟩,⟨(R u121 Z3048 121),(R Z6558 u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z523 76),Z4556,(R Z7528 u92 92),(R u76 Z523 76)⟩,⟨(R u126 Z1533 126),Z5388,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),Z5829,(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,⟨Z3415,Z6766,Z3415,Z3415⟩⟩,⟨⟨Z907,Z4716,(R Z7646 u92 92),Z907⟩,⟨Z1805,(R Z5480 u127 127),Z1805,Z1805⟩,⟨Z2665,Z6020,Z2665,Z2665⟩,⟨Z3649,Z6867,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4075 u78 78) u100 100),Z7083,(R u65 Z29 65)⟩,⟨Z1115,(R Z5201 u112 112),Z1115,Z1115⟩,⟨(R u71 Z2023 71),(R Z5669 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u104 Z2910 104),Z6408,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R u7 Z306 7),Z4350,Z7323,(R u7 Z306 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5311 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2242,(R Z5767 u127 127),Z2242,Z2242⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6614,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z602,Z4608,(R Z7568 u92 92),Z602⟩,⟨(R u96 (R u80 Z1635 80) 96),Z5406,(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨(R u121 Z2544 121),(R (R Z5846 u112 112) u127 127),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3456,Z6804,Z3456,Z3456⟩⟩,⟨⟨Z961,(R Z4935 u78 78),Z7705,Z961⟩,⟨Z1838,(R Z5498 u127 127),Z1838,Z1838⟩,⟨(R u20 Z2684 20),Z6076,(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨Z3707,Z6894,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4191,(R Z7130 u92 92),(R u65 Z62 65)⟩,⟨(R u7 Z1143 7),(R Z5221 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),(R (R Z5691 u100 100) u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2950 121),Z6460,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4408,Z7362,(R u65 Z415 65)⟩,⟨Z1384,Z5337,Z1384,Z1384⟩,⟨(R u76 Z2284 76),(R Z5787 u127 127),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6672,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4651 u112 112),(R Z7590 u92 92),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z5427,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2599,(R Z5865 u127 127),Z2599,Z2599⟩,⟨Z3531,Z6822,Z3531,Z3531⟩⟩,⟨⟨(R u20 Z981 20),(R Z4964 u78 78),(R Z7746 u92 92),(R u20 Z981 20)⟩,⟨Z1899,(R Z5535 u112 112),Z1899,Z1899⟩,⟨(R (R Z2743 u54 54) u61 61),Z6158,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3737,Z6926,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4252 u127 127),Z7182,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1182,Z5266,Z1182,Z1182⟩,⟨Z2173,(R (R Z5707 u100 100) u127 127),Z2173,Z2173⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6504,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4503 u100 100),(R Z7502 u92 92),(R Z464 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5371,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2344,Z5804,Z2344,Z2344⟩,⟨Z3352,Z6729,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4672 u112 112) u127 127),Z7612,(R u65 Z847 65)⟩,⟨Z1757,Z5464,Z1757,Z1757⟩,⟨Z2638,Z5978,Z2638,Z2638⟩,⟨Z3594,(R Z6845 u92 92),Z3594,Z3594⟩⟩,⟨⟨Z1041,(R (R Z5020 u78 78) u127 127),Z7779,Z1041⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5562,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z2813 126),Z6226,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3787,Z6980,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,Z7020,(R u1 Z17 1)⟩,⟨Z1082,(R Z5052 u78 78),Z1082,Z1082⟩,⟨(R u7 Z1995 7),(R Z5585 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2863,(R Z6364 u92 92),Z2863,Z2863⟩⟩,⟨⟨Z267,(R Z4310 u127 127),(R Z7254 u92 92),Z267⟩,⟨(R u121 Z1276 121),(R Z5294 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2222,(R Z5749 u127 127),Z2222,Z2222⟩,⟨(R Z3069 u127 127),(R Z6566 u92 92),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z4570,Z7532,(R u80 (R u76 Z573 76) 80)⟩,⟨(R u126 Z1544 126),Z5392,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u64 Z2460 64),(R Z5834 u127 127),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3425,Z6773,Z3425,Z3425⟩⟩,⟨⟨(R Z911 u84 84),Z4723,Z7656,(R Z911 u84 84)⟩,⟨(R Z1815 u100 100),Z5484,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2669,Z6030,Z2669,Z2669⟩,⟨Z3656,Z6879,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4088 u78 78),(R Z7097 u92 92),(R u65 Z33 65)⟩,⟨Z1123,Z5205,Z1123,Z1123⟩,⟨(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u112 112),(R (R Z5673 u100 100) u112 112),(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u112 112),(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u112 112)⟩,⟨Z2917,Z6418,Z2917,Z2917⟩⟩,⟨⟨(R u71 Z326 71),Z4360,Z7328,(R u71 Z326 71)⟩,⟨Z1339,Z5317,Z1339,Z1339⟩,⟨Z2247,(R Z5771 u112 112),Z2247,Z2247⟩,⟨(R u126 Z3199 126),Z6624,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z615,(R Z4618 u127 127),Z7576,Z615⟩,⟨Z1659,(R Z5411 u127 127),Z1659,Z1659⟩,⟨(R u121 Z2551 121),(R Z5850 u112 112),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3505,Z6809,Z3505,Z3505⟩⟩,⟨⟨(R Z968 u84 84),(R Z4942 u78 78),Z7728,(R Z968 u84 84)⟩,⟨(R Z1843 u40 40),(R Z5505 u127 127),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2694,Z6100,Z2694,Z2694⟩,⟨Z3713,Z6899,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4216,(R Z7135 u92 92),(R u65 Z66 65)⟩,⟨(R u7 Z1149 7),Z5233,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,(R Z5695 u100 100),Z2136,Z2136⟩,⟨(R u121 Z2954 121),Z6468,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4416,Z7367,(R u65 Z424 65)⟩,⟨(R Z1390 u92 92),(R Z5353 u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2313,Z5791,Z2313,Z2313⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6696,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4656 u112 112),(R Z7595 u92 92),(R u7 Z719 7)⟩,⟨Z1724,(R Z5443 u100 100),Z1724,Z1724⟩,⟨Z2608,Z5869,Z2608,Z2608⟩,⟨Z3563,Z6831,Z3563,Z3563⟩⟩,⟨⟨(R u20 Z985 20),(R (R Z4972 u78 78) u112 112),(R Z7751 u92 92),(R u20 Z985 20)⟩,⟨Z1905,Z5543,Z1905,Z1905⟩,⟨Z2764,Z6180,Z2764,Z2764⟩,⟨Z3754,Z6952,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z141,Z4271,Z7209,Z141⟩,⟨(R Z1206 u32 32),Z5273,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2183,Z5714,Z2183,Z2183⟩,⟨(R u57 Z3019 57),Z6518,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z4511 u100 100) u127 127),(R Z7512 u92 92),(R u76 Z480 76)⟩,⟨Z1479,(R Z5375 u112 112),Z1479,Z1479⟩,⟨(R u126 Z2380 126),Z5812,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3372,Z6736,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z854 65),Z4683,Z7620,(R u65 Z854 65)⟩,⟨(R Z1761 u100 100),Z5468,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2645,Z5986,Z2645,Z2645⟩,⟨Z3608,Z6849,Z3608,Z3608⟩⟩,⟨⟨Z1049,(R Z5026 u78 78),Z7799,Z1049⟩,⟨(R u104 Z1952 104),(R Z5567 u112 112),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2821,Z6248,Z2821,Z2821⟩,⟨Z3805,Z6990,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,Z7032,(R u65 Z21 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5056 u78 78) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5660 u100 100),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2874,Z6376,Z2874,Z2874⟩⟩,⟨⟨Z271,Z4314,Z7262,Z271⟩,⟨Z1282,Z5298,Z1282,Z1282⟩,⟨Z2233,Z5753,Z2233,Z2233⟩,⟨(R Z3095 u58 58),Z6580,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z4586 u127 127),Z7544,(R u80 (R u76 Z579 76) 80)⟩,⟨(R Z1577 u32 32),(R Z5396 u127 127),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u57 Z2512 57),(R Z5838 u112 112),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3441,Z6794,Z3441,Z3441⟩⟩,⟨⟨Z915,(R Z4730 u127 127),(R Z7688 u92 92),Z915⟩,⟨Z1821,(R Z5488 u112 112),Z1821,Z1821⟩,⟨Z2674,Z6048,Z2674,Z2674⟩,⟨Z3665,Z6885,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4099 u78 78),Z7107,(R u1 Z37 1)⟩,⟨Z1127,Z5212,Z1127,Z1127⟩,⟨(R u57 Z2089 57),(R (R Z5680 u100 100) u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2939 57),Z6428,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),(R Z4374 u100 100),Z7346,(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨Z1347,Z5321,Z1347,Z1347⟩,⟨Z2254,Z5777,Z2254,Z2254⟩,⟨(R u126 Z3207 126),Z6642,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z625,Z4630,Z7581,Z625⟩,⟨(R u65 Z1689 65),(R Z5416 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z5854,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3517,Z6814,Z3517,Z3517⟩⟩,⟨⟨(R u20 Z973 20),(R (R Z4951 u78 78) u127 127),(R Z7737 u92 92),(R u20 Z973 20)⟩,⟨Z1879,(R Z5522 u100 100),Z1879,Z1879⟩,⟨(R (R Z2715 u84 84) u100 100),Z6124,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3719,(R Z6907 u92 92),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4231,Z7139,(R u65 Z70 65)⟩,⟨(R u71 Z1165 71),(R (R Z5251 u100 100) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5699 u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2958 121),Z6484,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4478 u100 100),(R Z7491 u92 92),(R u65 Z431 65)⟩,⟨(R u20 Z1396 20),(R Z5358 u100 100),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R Z2321 u61 61),(R Z5795 u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3320,Z6708,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z725 7),(R Z4663 u112 112),Z7601,(R u7 Z725 7)⟩,⟨Z1735,(R Z5448 u100 100),Z1735,Z1735⟩,⟨Z2613,Z5956,Z2613,Z2613⟩,⟨Z3569,Z6836,Z3569,Z3569⟩⟩,⟨⟨(R u20 Z989 20),(R (R Z4978 u78 78) u127 127),(R Z7756 u92 92),(R u20 Z989 20)⟩,⟨Z1919,Z5549,Z1919,Z1919⟩,⟨Z2770,(R Z6196 u92 92),Z2770,Z2770⟩,⟨Z3775,Z6959,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z194,Z4280,Z7221,Z194⟩,⟨(R u96 Z1223 96),Z5279,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2188,(R Z5731 u127 127),Z2188,Z2188⟩,⟨(R u57 Z3029 57),Z6528,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z491 u78 78),Z4536,Z7518,(R Z491 u78 78)⟩,⟨Z1487,Z5380,Z1487,Z1487⟩,⟨Z2401,(R Z5817 u112 112),Z2401,Z2401⟩,⟨Z3382,Z6742,Z3382,Z3382⟩⟩,⟨⟨(R u20 Z868 20),Z4696,Z7628,(R u20 Z868 20)⟩,⟨Z1765,(R Z5472 u127 127),Z1765,Z1765⟩,⟨Z2655,Z5994,Z2655,Z2655⟩,⟨Z3620,Z6856,Z3620,Z3620⟩⟩,⟨⟨Z1058,(R (R Z5035 u78 78) u127 127),Z7815,Z1058⟩,⟨Z1957,(R (R Z5571 u112 112) u127 127),Z1957,Z1957⟩,⟨Z2830,Z6264,Z2830,Z2830⟩,⟨Z3823,(R Z6995 u92 92),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4062 u78 78),(R Z7043 u92 92),(R u65 Z25 65)⟩,⟨Z1108,Z5197,Z1108,Z1108⟩,⟨(R u71 Z2018 71),(R (R Z5665 u100 100) u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2878,Z6394,Z2878,Z2878⟩⟩,⟨⟨(R Z296 u72 72),Z4340,(R Z7310 u92 92),(R Z296 u72 72)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5304,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2238,Z5757,Z2238,Z2238⟩,⟨(R (R Z3120 u92 92) u128 128),Z6596,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4594 u112 112),Z7562,(R u76 Z587 76)⟩,⟨(R u96 Z1581 96),(R Z5400 u112 112),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 Z2535 121),(R (R Z5842 u112 112) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3447,Z6799,Z3447,Z3447⟩⟩,⟨⟨(R u20 Z919 20),(R (R Z4925 u78 78) u100 100),(R Z7693 u92 92),(R u20 Z919 20)⟩,⟨Z1828,(R Z5492 u112 112),Z1828,Z1828⟩,⟨(R u20 Z2679 20),Z6060,(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z3674,Z6890,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4116 u78 78),Z7122,(R u1 Z41 1)⟩,⟨(R u7 Z1135 7),Z5217,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),(R (R Z5687 u100 100) u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2946 57),Z6444,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z387,Z4392,(R Z7355 u92 92),Z387⟩,⟨Z1363,(R Z5326 u127 127),Z1363,Z1363⟩,⟨(R Z2266 u12 12),(R Z5782 u127 127),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u64 Z3219 64),Z6652,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4646 u127 127),Z7586,(R (R Z649 u78 78) u79 79)⟩,⟨(R u65 Z1698 65),Z5422,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z5860,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3524,Z6818,Z3524,Z3524⟩⟩,⟨⟨(R u20 Z977 20),(R Z4960 u78 78),(R Z7741 u92 92),(R u20 Z977 20)⟩,⟨Z1894,(R Z5528 u100 100),Z1894,Z1894⟩,⟨Z2719,(R Z6132 u92 92),Z2719,Z2719⟩,⟨Z3729,Z6919,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4240,Z7175,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5257 u100 100) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2166,(R Z5703 u100 100),Z2166,Z2166⟩,⟨(R u121 Z2962 121),(R Z6494 u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z457,(R Z4494 u100 100),Z7495,Z457⟩,⟨(R (R Z1417 u12 12) u32 32),Z5364,(R (R Z1417 u12 12) u32 32),(R (R Z1417 u12 12) u32 32)⟩,⟨Z2334,(R Z5799 u112 112),Z2334,Z2334⟩,⟨Z3324,Z6714,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z823 1),(R Z4667 u112 112),Z7605,(R u1 Z823 1)⟩,⟨Z1744,(R Z5457 u112 112),Z1744,Z1744⟩,⟨Z2632,Z5964,Z2632,Z2632⟩,⟨Z3575,(R Z6840 u92 92),Z3575,Z3575⟩⟩,⟨⟨(R u20 Z996 20),(R (R (R Z5001 u78 78) u100 100) u127 127),(R Z7765 u92 92),(R u20 Z996 20)⟩,⟨Z1923,Z5557,Z1923,Z1923⟩,⟨(R u126 Z2806 126),Z6212,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3782,(R Z6972 u92 92),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4294,Z7227,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5284 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,(R Z5735 u112 112),Z2198,Z2198⟩,⟨(R u57 Z3033 57),(R Z6542 u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z517 u12 12),Z4548,(R Z7523 u92 92),(R Z517 u12 12)⟩,⟨Z1497,Z5384,Z1497,Z1497⟩,⟨Z2413,(R Z5821 u112 112),Z2413,Z2413⟩,⟨Z3388,(R Z6754 u92 92),Z3388,Z3388⟩⟩,⟨⟨Z882,(R Z4707 u127 127),Z7641,Z882⟩,⟨Z1788,Z5476,Z1788,Z1788⟩,⟨Z2661,Z6002,Z2661,Z2661⟩,⟨Z3642,Z6862,Z3642,Z3642⟩⟩,⟨⟨Z1070,(R (R Z5039 u78 78) u112 112),Z7828,Z1070⟩,⟨(R u104 Z1963 104),(R Z5576 u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2840,Z6288,Z2840,Z2840⟩,⟨Z3833,(R Z7000 u92 92),Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3858,Z7006,(R u1 Z13 1)⟩,⟨Z1076,(R Z5047 u78 78),Z7849,Z1076⟩,⟨(R u7 Z1990 7),Z5582,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2855,Z6358,Z2855,Z2855⟩⟩,⟨⟨Z247,Z4304,Z7245,Z247⟩,⟨(R u121 Z1270 121),(R Z5291 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2215,Z5741,Z2215,Z2215⟩,⟨(R u121 Z3058 121),(R Z6560 u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z529 76),Z4560,(R Z7529 u92 92),(R u76 Z529 76)⟩,⟨(R u126 Z1535 126),(R Z5389 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2451 u79 79) u112 112) u127 127),(R Z5831 u127 127),(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R (R Z2451 u79 79) u112 112) u127 127)⟩,⟨Z3417,Z6768,Z3417,Z3417⟩⟩,⟨⟨Z908,(R Z4718 u127 127),(R Z7648 u92 92),Z908⟩,⟨Z1808,(R Z5481 u112 112),Z1808,Z1808⟩,⟨Z2666,Z6022,Z2666,Z2666⟩,⟨Z3651,Z6868,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4084 u78 78),Z7084,(R u65 Z30 65)⟩,⟨Z1116,Z5202,Z1116,Z1116⟩,⟨(R u104 Z2059 104),(R Z5670 u100 100),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z2911,(R Z6410 u92 92),Z2911,Z2911⟩⟩,⟨⟨(R u7 Z315 7),Z4352,Z7324,(R u7 Z315 7)⟩,⟨Z1322,(R Z5312 u127 127),Z1322,Z1322⟩,⟨Z2243,(R Z5768 u112 112),Z2243,Z2243⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6618,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z605,Z4610,Z7569,Z605⟩,⟨(R u96 (R u80 Z1640 80) 96),(R Z5407 u127 127),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u121 Z2547 121),(R Z5847 u112 112),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3458,Z6806,Z3458,Z3458⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4936 u78 78) u127 127),Z7708,(R Z964 u84 84)⟩,⟨(R Z1839 u40 40),Z5500,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u20 Z2685 20),Z6080,(R u20 Z2685 20),(R u20 Z2685 20)⟩,⟨Z3708,Z6895,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4200,(R Z7131 u92 92),(R u65 Z63 65)⟩,⟨(R u7 Z1145 7),Z5225,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),(R (R (R Z5692 u100 100) u112 112) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2951 121),Z6462,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4411,Z7363,(R u65 Z418 65)⟩,⟨Z1386,Z5338,Z1386,Z1386⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z5788 u127 127),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6690,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4652 u112 112),(R Z7591 u92 92),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1706,Z5428,Z1706,Z1706⟩,⟨Z2602,Z5866,Z2602,Z2602⟩,⟨Z3533,Z6823,Z3533,Z3533⟩⟩,⟨⟨(R u20 Z982 20),(R (R Z4965 u78 78) u127 127),(R Z7747 u92 92),(R u20 Z982 20)⟩,⟨Z1900,Z5540,Z1900,Z1900⟩,⟨(R (R Z2744 u54 54) u61 61),Z6162,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3738,Z6931,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4256,Z7185,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z1194 20),(R Z5267 u127 127),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2175,(R Z5710 u112 112),Z2175,Z2175⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6506,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4504 u100 100),Z7506,(R u76 Z469 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5372 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2345,(R Z5806 u127 127),Z2345,Z2345⟩,⟨Z3353,Z6731,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z849 65),Z4674,Z7614,(R u65 Z849 65)⟩,⟨Z1758,Z5465,Z1758,Z1758⟩,⟨Z2640,Z5980,Z2640,Z2640⟩,⟨Z3595,(R Z6846 u92 92),Z3595,Z3595⟩⟩,⟨⟨Z1044,(R Z5021 u78 78),Z7780,Z1044⟩,⟨(R (R Z1949 u46 46) u54 54),Z5564,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2815 126),Z6232,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3789,(R Z6982 u92 92),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,Z7024,(R u1 Z18 1)⟩,⟨Z1088,(R (R Z5053 u78 78) u127 127),Z1088,Z1088⟩,⟨(R u7 Z1996 7),(R Z5586 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2864,Z6368,Z2864,Z2864⟩⟩,⟨⟨Z268,(R Z4311 u127 127),(R Z7255 u92 92),Z268⟩,⟨(R u121 Z1277 121),(R Z5295 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2223,Z5750,Z2223,Z2223⟩,⟨Z3071,(R Z6568 u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z574 76),Z4579,Z7533,(R u76 Z574 76)⟩,⟨Z1553,Z5393,Z1553,Z1553⟩,⟨(R (R (R Z2476 u16 16) u40 40) u46 46),Z5835,(R (R (R Z2476 u16 16) u40 40) u46 46),(R (R (R Z2476 u16 16) u40 40) u46 46)⟩,⟨Z3427,Z6775,Z3427,Z3427⟩⟩,⟨⟨(R Z912 u84 84),Z4724,Z7665,(R Z912 u84 84)⟩,⟨(R Z1816 u100 100),Z5485,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u20 Z2670 20),Z6032,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3658,Z6881,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4092 u78 78),Z7100,(R u65 Z34 65)⟩,⟨Z1124,Z5206,Z1124,Z1124⟩,⟨(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u112 112),(R Z5676 u100 100),(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u112 112),(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u112 112)⟩,⟨(R u104 Z2920 104),Z6420,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u71 Z328 71),Z4364,Z7329,(R u71 Z328 71)⟩,⟨(R Z1340 u92 92),Z5318,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2248,(R Z5772 u112 112),Z2248,Z2248⟩,⟨(R u126 Z3204 126),Z6628,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z620,(R Z4620 u127 127),Z7577,Z620⟩,⟨(R u1 Z1663 1),Z5413,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2556,(R (R Z5851 u112 112) u127 127),Z2556,Z2556⟩,⟨Z3509,Z6810,Z3509,Z3509⟩⟩,⟨⟨Z969,(R Z4946 u78 78),(R Z7733 u92 92),Z969⟩,⟨(R Z1844 u40 40),Z5506,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2697,Z6108,Z2697,Z2697⟩,⟨Z3715,Z6900,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4221,(R Z7136 u92 92),(R u65 Z67 65)⟩,⟨(R u71 Z1158 71),(R Z5234 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2151,(R Z5696 u100 100),Z2151,Z2151⟩,⟨(R u121 Z2955 121),Z6472,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4418 u127 127),Z7377,(R u65 Z427 65)⟩,⟨(R Z1391 u92 92),(R Z5354 u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5792,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6698,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4659 u112 112),(R Z7596 u92 92),(R u7 Z720 7)⟩,⟨Z1726,(R Z5444 u100 100),Z1726,Z1726⟩,⟨Z2610,(R Z5870 u127 127),Z2610,Z2610⟩,⟨Z3564,Z6832,Z3564,Z3564⟩⟩,⟨⟨(R u20 Z986 20),(R Z4975 u78 78),(R Z7752 u92 92),(R u20 Z986 20)⟩,⟨Z1909,(R Z5544 u112 112),Z1909,Z1909⟩,⟨Z2766,Z6188,Z2766,Z2766⟩,⟨Z3756,Z6953,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4275,Z7212,(R u20 Z160 20)⟩,⟨(R u96 Z1210 96),Z5275,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2185,Z5715,Z2185,Z2185⟩,⟨(R u57 Z3020 57),Z6520,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4519,Z7514,(R u76 Z481 76)⟩,⟨Z1481,Z5376,Z1481,Z1481⟩,⟨(R u126 Z2382 126),(R Z5813 u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3373,Z6737,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z856 65),Z4684,Z7621,(R u65 Z856 65)⟩,⟨(R Z1762 u100 100),Z5469,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2646,Z5988,Z2646,Z2646⟩,⟨Z3610,Z6850,Z3610,Z3610⟩⟩,⟨⟨Z1051,(R Z5027 u78 78),Z7801,Z1051⟩,⟨(R u104 Z1953 104),(R Z5568 u112 112),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2825,Z6252,Z2825,Z2825⟩,⟨Z3806,(R Z6992 u92 92),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,Z7040,(R u65 Z22 65)⟩,⟨Z1103,Z5193,Z1103,Z1103⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5661 u100 100),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R Z2875 u127 127),Z6380,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z292,Z4316,Z7264,Z292⟩,⟨Z1288,Z5300,Z1288,Z1288⟩,⟨Z2234,(R Z5754 u112 112),Z2234,Z2234⟩,⟨Z3105,Z6586,Z3105,Z3105⟩⟩,⟨⟨(R u76 Z581 76),(R Z4587 u127 127),Z7548,(R u76 Z581 76)⟩,⟨(R Z1578 u32 32),(R Z5397 u112 112),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u57 Z2518 57),(R Z5839 u112 112),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3443,Z6795,Z3443,Z3443⟩⟩,⟨⟨(R Z916 u84 84),(R Z4731 u127 127),(R Z7689 u92 92),(R Z916 u84 84)⟩,⟨Z1822,(R Z5489 u112 112),Z1822,Z1822⟩,⟨(R u20 Z2675 20),Z6050,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3668,Z6887,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4108 u78 78),(R Z7108 u92 92),(R u1 Z38 1)⟩,⟨Z1128,Z5213,Z1128,Z1128⟩,⟨(R u57 Z2095 57),(R Z5682 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2940 57),Z6434,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4380,Z7350,(R u7 Z335 7)⟩,⟨Z1349,Z5322,Z1349,Z1349⟩,⟨Z2256,(R Z5778 u127 127),Z2256,Z2256⟩,⟨(R u126 Z3208 126),Z6644,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z644,Z4632,Z7582,Z644⟩,⟨(R u65 Z1692 65),(R Z5417 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z5855,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3519,Z6815,Z3519,Z3519⟩⟩,⟨⟨(R u20 Z974 20),(R (R Z4954 u78 78) u100 100),(R Z7738 u92 92),(R u20 Z974 20)⟩,⟨Z1885,(R Z5523 u100 100),Z1885,Z1885⟩,⟨(R (R Z2716 u84 84) u100 100),Z6126,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3721,Z6911,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4232,Z7141,(R u65 Z71 65)⟩,⟨(R u71 Z1167 71),(R Z5252 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5700 u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2959 121),Z6486,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z436,(R (R Z4486 u100 100) u112 112),Z7492,Z436⟩,⟨Z1398,(R Z5361 u100 100),Z1398,Z1398⟩,⟨Z2323,(R Z5796 u112 112),Z2323,Z2323⟩,⟨Z3321,Z6710,Z3321,Z3321⟩⟩,⟨⟨Z811,(R Z4664 u112 112),Z7602,Z811⟩,⟨Z1736,(R Z5449 u100 100),Z1736,Z1736⟩,⟨Z2619,Z5958,Z2619,Z2619⟩,⟨Z3570,Z6837,Z3570,Z3570⟩⟩,⟨⟨(R u20 Z990 20),(R (R (R Z4995 u78 78) u100 100) u112 112),(R Z7757 u92 92),(R u20 Z990 20)⟩,⟨Z1920,(R Z5550 u127 127),Z1920,Z1920⟩,⟨Z2771,Z6200,Z2771,Z2771⟩,⟨Z3776,(R Z6961 u92 92),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4286 u112 112),Z7223,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1231 u72 72) u84 84),Z5280,(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨Z2189,(R Z5732 u112 112),Z2189,Z2189⟩,⟨(R u57 Z3030 57),Z6532,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z493,Z4539,Z7519,Z493⟩,⟨Z1490,(R Z5381 u127 127),Z1490,Z1490⟩,⟨Z2402,(R Z5818 u112 112),Z2402,Z2402⟩,⟨Z3384,Z6745,Z3384,Z3384⟩⟩,⟨⟨(R u20 Z875 20),Z4700,Z7630,(R u20 Z875 20)⟩,⟨Z1773,Z5473,Z1773,Z1773⟩,⟨Z2658,Z5996,Z2658,Z2658⟩,⟨Z3632,Z6857,Z3632,Z3632⟩⟩,⟨⟨Z1060,(R (R Z5036 u78 78) u112 112),Z7817,Z1060⟩,⟨Z1959,Z5572,Z1959,Z1959⟩,⟨Z2836,Z6268,Z2836,Z2836⟩,⟨Z3824,(R Z6997 u92 92),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4064 u78 78),Z7044,(R u65 Z26 65)⟩,⟨Z1110,Z5198,Z1110,Z1110⟩,⟨(R u71 Z2019 71),(R Z5666 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u64 Z2887 64),Z6400,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4342 u112 112),Z7314,(R (R Z297 u72 72) u78 78)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5306 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2239,Z5759,Z2239,Z2239⟩,⟨(R Z3121 u92 92),Z6600,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z4595 u112 112),Z7564,(R u80 (R u76 Z590 76) 80)⟩,⟨(R u96 Z1584 96),(R Z5401 u112 112),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u121 Z2538 121),(R Z5843 u112 112),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3451,Z6800,Z3451,Z3451⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z4930 u78 78) u112 112),(R Z7694 u92 92),(R u20 Z926 20)⟩,⟨Z1832,(R (R Z5493 u112 112) u127 127),Z1832,Z1832⟩,⟨Z2680,(R Z6064 u92 92),Z2680,Z2680⟩,⟨Z3675,(R Z6891 u92 92),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4118 u78 78) u127 127),Z7127,(R u1 Z42 1)⟩,⟨(R u7 Z1137 7),Z5218,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),(R (R Z5688 u100 100) u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2947 57),Z6448,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4396 u112 112),(R Z7356 u92 92),(R u1 Z389 1)⟩,⟨Z1378,Z5331,Z1378,Z1378⟩,⟨Z2271,Z5784,Z2271,Z2271⟩,⟨(R u64 Z3220 64),Z6658,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4647 u127 127),Z7587,(R Z650 u78 78)⟩,⟨(R u65 Z1700 65),Z5423,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2589,(R Z5861 u127 127),Z2589,Z2589⟩,⟨Z3525,(R Z6819 u92 92),Z3525,Z3525⟩⟩,⟨⟨(R u20 Z978 20),(R Z4961 u78 78),(R Z7742 u92 92),(R u20 Z978 20)⟩,⟨Z1895,(R Z5530 u100 100),Z1895,Z1895⟩,⟨Z2735,Z6134,Z2735,Z2735⟩,⟨Z3732,Z6920,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4243,Z7177,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5261 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2167,(R (R Z5704 u100 100) u127 127),Z2167,Z2167⟩,⟨(R u121 Z2963 121),(R Z6496 u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z459,(R Z4496 u100 100),Z7497,Z459⟩,⟨Z1447,(R Z5366 u112 112),Z1447,Z1447⟩,⟨Z2336,(R Z5800 u112 112),Z2336,Z2336⟩,⟨Z3326,Z6718,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z840 65),(R Z4668 u112 112),Z7606,(R u65 Z840 65)⟩,⟨Z1746,Z5460,Z1746,Z1746⟩,⟨Z2634,Z5968,Z2634,Z2634⟩,⟨Z3581,(R Z6841 u92 92),Z3581,Z3581⟩⟩,⟨⟨Z1023,(R (R Z5005 u78 78) u112 112),(R Z7766 u92 92),Z1023⟩,⟨Z1924,(R Z5558 u127 127),Z1924,Z1924⟩,⟨(R u126 Z2807 126),Z6218,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3783,Z6976,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4296,Z7229,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1244 57),(R Z5285 u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2204,(R Z5736 u112 112),Z2204,Z2204⟩,⟨(R u57 Z3034 57),(R Z6544 u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4551 u127 127),(R Z7524 u92 92),(R Z518 u12 12)⟩,⟨Z1498,Z5385,Z1498,Z1498⟩,⟨Z2425,(R (R Z5822 u112 112) u127 127),Z2425,Z2425⟩,⟨Z3390,Z6755,Z3390,Z3390⟩⟩,⟨⟨Z895,(R Z4708 u127 127),(R Z7643 u92 92),Z895⟩,⟨Z1789,Z5477,Z1789,Z1789⟩,⟨Z2662,Z6004,Z2662,Z2662⟩,⟨Z3644,Z6863,Z3644,Z3644⟩⟩,⟨⟨Z1072,(R (R Z5040 u78 78) u112 112),Z7830,Z1072⟩,⟨(R u104 Z1965 104),Z5577,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2848,Z6292,Z2848,Z2848⟩,⟨Z3835,Z7001,Z3835,Z3835⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34833 ok34833)
