import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s34401 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 900822189384204346) (lf 548869) (lf 548869)) (node (lf 130304007577765) (lf 1117010367546572854) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388921869) (lf 138003205652568) (lf 44535388921869) (lf 44535388921869)) (node (lf 679987) (lf 7231952432688632627242) (lf 679987) (lf 679987))) (node (node (lf 24740152582149) (lf 119852807454744) (lf 24740152582149) (lf 24740152582149)) (node (lf 9002857885867424759972) (lf 136355549610056) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 8781397851398063046664) (lf 1728595) (lf 1728595)) (lf 3318163)) (node (node (lf 10330573028832560988168) (lf 1035945568885194776) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564861) (lf 1130525561388253192) (lf 1564861) (lf 1564861)) (node (lf 16711885015) (lf 7231862344203410636812) (lf 16711885015) (lf 16711885015)) (lf 3522875)) (node (node (lf 127005875364007) (lf 8412697176895033917484) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023044291) (lf 1130522264866586662) (lf 127008023044291) (lf 127008023044291)) (node (lf 1099008066820260036) (lf 7010528444612839030810) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3359091))) (node (node (node (lf 1597579) (lf 963880280748900424) (lf 1597579) (lf 1597579)) (node (lf 4228243499) (lf 1117002671233499194) (lf 4228243499) (lf 4228243499)) (node (lf 121509793800333) (lf 8190984947447971807240) (lf 121509793800333) (lf 121509793800333)) (node (lf 1728691) (lf 8781505964177399201848) (lf 1728691) (lf 1728691))) (node (node (lf 1433735) (lf 131952938418200) (lf 1433735) (lf 1433735)) (node (lf 105015642841255) (lf 1080990368634028116) (lf 105015642841255) (lf 105015642841255)) (node (lf 8043744303020015894674) (lf 7010591485112017682440) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3244303)) (node (node (lf 981886983751221386) (lf 98963160465436) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15235326147) (lf 1130525561656688652) (lf 15235326147) (lf 15235326147)) (node (lf 120410684874907) (lf 7969786150348663422988) (lf 120410684874907) (lf 120410684874907)) (lf 3342667)) (node (node (lf 3825606693) (lf 1116994974249336884) (lf 3825606693) (lf 3825606693)) (node (lf 48933166964745) (lf 1130504673351368752) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143297191) (lf 765702103586127908) (lf 131407143297191) (lf 131407143297191)) (lf 109960223064088))) (node (node (node (lf 11074117765) (lf 136353670062164) (lf 11074117765) (lf 11074117765)) (node (lf 1369121227842879504) (lf 1080990366889197626) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6375989319) (lf 8781325793804024987656) (lf 6375989319) (lf 6375989319)) (node (lf 16577781975) (lf 8191327247407931654200) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403111059) (lf 918834384642424856) (lf 10403111059) (lf 10403111059)) (node (lf 16711622839) (lf 131955757498454) (lf 16711622839) (lf 16711622839)) (node (lf 52232775720983) (lf 8191237149027105013768) (lf 52232775720983) (lf 52232775720983)) (lf 3440925)) (node (node (lf 11476967587) (lf 126450951569436) (lf 11476967587) (lf 11476967587)) (node (lf 112713432342723) (lf 1130493676758532122) (lf 112713432342723) (lf 112713432342723)) (node (lf 14967070935) (lf 6789140491931134230550) (lf 14967070935) (lf 14967070935)) (lf 3473751)) (node (node (lf 58827831877675) (lf 1117010367412355124) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311039013063) (lf 1130534360702631992) (lf 119311039013063) (lf 119311039013063)) (node (lf 1630361895557480490) (lf 7010528451209908797478) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 819749699509993516))) (node (node (node (lf 79791760533807327459983364) (lf 131956831477862) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12282388643) (lf 8486466154184659615816) (lf 12282388643) (lf 12282388643)) (node (lf 1513254010252525640) (lf 7453223270889304653832) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 2007229) (lf 909835983359918150) (lf 2007229) (lf 2007229))) (node (node (lf 47832447000599) (lf 131953878056984) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548475) (lf 1130480481410842632) (lf 1548475) (lf 1548475)) (node (lf 8191327264458147414166) (lf 972852293282758664) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3309873)) (node (node (lf 125906229436579) (lf 837764095804915756) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412634141899923931268) (lf 1130504672546062372) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7181475939) (lf 7674728322658879438870) (lf 7181475939) (lf 7181475939)) (lf 3457381)) (node (node (lf 1417261) (lf 837769593363054646) (lf 1417261) (lf 1417261)) (node (lf 58829979639883) (lf 1130514570432561222) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080995317645164718) (lf 7969849215037097885734) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 131953476067380)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981886982677020730) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6936768500368374268044) (lf 1117012566569861174) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1495237412451287052) (lf 138004682096744) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007267) (lf 8781478934883053535274) (lf 2007267) (lf 2007267))) (node (node (lf 42334217805837) (lf 16106356760) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339772698647) (lf 1117012568046256204) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107619411) (lf 7231889363602151653384) (lf 6107619411) (lf 6107619411)) (lf 3383707)) (node (node (lf 32437539397651) (lf 1026940568519524376) (lf 32437539397651) (lf 32437539397651)) (node (lf 12685090993) (lf 1130488178260787212) (lf 12685090993) (lf 12685090993)) (node (lf 136903762026697) (lf 6494001588452941152268) (lf 136903762026697) (lf 136903762026697)) (lf 3178821)) (node (node (lf 1035927981531652230) (lf 1026915280154820652) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8486466154191170060422) (lf 1130500274902138922) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1099008066820014244) (lf 828747000811290650) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3252619))) (node (node (node (lf 7158066364012550996100) (lf 1035937874786959432) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449600047) (lf 1117004870256787514) (lf 7449600047) (lf 7449600047)) (node (lf 8707800064226900869260) (lf 6051207670890045292552) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007253) (lf 882806689014251576) (lf 2007253) (lf 2007253))) (node (node (lf 1140957193) (lf 900818886352863256) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 136355549708372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 186922681647172) (lf 7674674271766769500168) (lf 186922681647172) (lf 186922681647172)) (lf 3162391)) (node (node (lf 156132597514252) (lf 963880277192015900) (lf 156132597514252) (lf 156132597514252)) (node (lf 14161633475) (lf 1130493676490096662) (lf 14161633475) (lf 14161633475)) (node (lf 9224362949183415074970) (lf 7453313345080875483148) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3178833)) (node (node (lf 7046897701) (lf 1080973873811882036) (lf 7046897701) (lf 7046897701)) (node (lf 44535120437257) (lf 1130512369932877872) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071983720075411622) (lf 7969786163542802956324) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 16107233304))) (node (node (node (lf 13221798021) (lf 136353804279894) (lf 13221798021) (lf 13221798021)) (node (lf 16174686381) (lf 136355549495354) (lf 16174686381) (lf 16174686381)) (node (lf 14027448519) (lf 6493947543058389352456) (lf 14027448519) (lf 14027448519)) (node (lf 136905775325369) (lf 909831585313407038) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14295670931) (lf 1026920777309929496) (lf 14295670931) (lf 14295670931)) (node (lf 34638576050203) (lf 1035947768177016922) (lf 34638576050203) (lf 34638576050203)) (node (lf 103367511432038939215151126) (lf 7674737322161552801800) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227943)) (node (node (lf 12013854883) (lf 16644964380) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311491) (lf 1130504671874973722) (lf 125907840311491) (lf 125907840311491)) (node (lf 14967087321) (lf 8781397859094644441110) (lf 14967087321) (lf 14967087321)) (lf 3342681)) (node (node (lf 90068884478223274941366282) (lf 1026919678201331764) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455598217) (lf 1130517868430622782) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676941) (lf 7305703377987562766374) (lf 15906676941) (lf 15906676941)) (lf 1026915282369413164))) (node (node (node (lf 109960357789828) (lf 16107266154) (lf 109960357789828) (lf 109960357789828)) (node (lf 1482805) (lf 8412697192288196706376) (lf 1482805) (lf 1482805)) (node (lf 1513254010252492816) (lf 8781388844198808289288) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1126034063100707004) (lf 936857581124190278) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 84023517546408279781031942) (lf 963880277192015896) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1548461) (lf 1130494775062216712) (lf 1548461) (lf 1548461)) (node (lf 9076798001593970114710) (lf 6124994649384040972300) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3473717)) (node (node (lf 125906229436549) (lf 8412616112101741101100) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 1130517866685792292) (lf 1630279) (lf 1630279)) (node (lf 15369789603) (lf 1071939182069088278) (lf 15369789603) (lf 15369789603)) (lf 3408231)) (node (node (lf 26941055082509) (lf 1080973873946099766) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291233317385855918090) (lf 138001997692998) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132507192107217) (lf 7453376409769309945894) (lf 132507192107217) (lf 132507192107217)) (lf 900819990092513334)))) (node (node (node (node (lf 1335429) (lf 102263910383674) (lf 1335429) (lf 1335429)) (node (lf 8707709974640019669132) (lf 136351656525878) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082829) (lf 6124949611188743929864) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023651) (lf 8781478938181588418608) (lf 2023651) (lf 2023651))) (node (node (lf 112711552835717) (lf 900814488306286616) (lf 112711552835717) (lf 112711552835717)) (node (lf 93696104730989123407855654) (lf 136355549642828) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14698586323) (lf 8191120055436793167880) (lf 14698586323) (lf 14698586323)) (lf 3260681)) (node (node (lf 85231410240267290920763402) (lf 136354743484440) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466222612656) (lf 1130500272888872972) (lf 104466222612656) (lf 104466222612656)) (node (lf 52232909840411) (lf 747674510937079820) (lf 52232909840411) (lf 52232909840411)) (lf 3260743)) (node (node (lf 2617548809) (lf 136350985437228) (lf 2617548809) (lf 2617548809)) (node (lf 44535120453701) (lf 1130511270018580522) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273252903) (lf 6789149506826970382372) (lf 57731273252903) (lf 57731273252903)) (lf 3416479))) (node (node (node (lf 4630585349) (lf 136352864755784) (lf 4630585349) (lf 4630585349)) (node (lf 16040468655) (lf 1080981570796044346) (lf 16040468655) (lf 16040468655)) (node (lf 1695823) (lf 7010438362724686807048) (lf 1695823) (lf 1695823)) (node (lf 974935) (lf 891813888269008952) (lf 974935) (lf 974935))) (node (node (lf 5435957257) (lf 981883680853491736) (lf 5435957257) (lf 5435957257)) (node (lf 9076653868811560468630) (lf 1080983771698380886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832804051) (lf 7231979435594699227144) (lf 14832804051) (lf 14832804051)) (lf 3326231)) (node (node (lf 6375596059) (lf 136352864206876) (lf 6375596059) (lf 6375596059)) (node (lf 55531042021443) (lf 1130504671606538262) (lf 55531042021443) (lf 55531042021443)) (node (lf 14832853197) (lf 891789699013197836) (lf 14832853197) (lf 14832853197)) (lf 3375445)) (node (node (lf 7046832137) (lf 8043735278220454035508) (lf 7046832137) (lf 7046832137)) (node (lf 57730333810761) (lf 1130525564072607792) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731273498697) (lf 828752498369429540) (lf 57731273498697) (lf 57731273498697)) (lf 100059182235659))) (node (node (node (lf 581639) (lf 136354072715354) (lf 581639) (lf 581639)) (node (lf 3959857203) (lf 1117004871196311624) (lf 3959857203) (lf 3959857203)) (node (lf 14966972619) (lf 7453178234893030866952) (lf 14966972619) (lf 14966972619)) (node (lf 1121531563521802424) (lf 7969885260326791331908) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14228553874) (lf 136351656099864) (lf 14228553874) (lf 14228553874)) (node (lf 105015911276715) (lf 136354072445018) (lf 105015911276715) (lf 105015911276715)) (node (lf 135804250415303) (lf 8781541966586139164680) (lf 135804250415303) (lf 135804250415303)) (lf 3457321)) (node (node (lf 8338730055520019054755) (lf 1116991675177533484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377215173) (lf 1130514567479771162) (lf 125908377215173) (lf 125908377215173)) (node (lf 1827033) (lf 7969822184643240591382) (lf 1827033) (lf 1827033)) (lf 3490139)) (node (node (lf 102816082665643) (lf 131953475797044) (lf 102816082665643) (lf 102816082665643)) (node (lf 7969930299079227113608) (lf 1130534361105285182) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1957999) (lf 7231952430489609371686) (lf 1957999) (lf 1957999)) (lf 136350985707564))) (node (node (node (lf 221195) (lf 16644964487) (lf 221195) (lf 221195)) (node (lf 169328347856932) (lf 8486529204579442917448) (lf 169328347856932) (lf 169328347856932)) (node (lf 14027448521) (lf 7010510420318724866056) (lf 14027448521) (lf 14027448521)) (node (lf 7449862207) (lf 1071965570348154950) (lf 7449862207) (lf 7449862207))) (node (node (lf 963870385950048390) (lf 109958276907032) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4228341807) (lf 1130504670667014152) (lf 4228341807) (lf 4228341807)) (node (lf 48934106505241) (lf 7231799293808627335180) (lf 48934106505241) (lf 48934106505241)) (lf 3408183)) (node (node (lf 1026919682161262724) (lf 8412634126500250615852) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217821735768226848774) (lf 1130500274633703462) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1876069) (lf 6494001596149522546714) (lf 1876069) (lf 1876069)) (lf 3391851)) (node (node (lf 1351106279510409228) (lf 8043735279319965663286) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 120410282221763) (lf 1130525565817438282) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507124990160) (lf 8781559997477323096102) (lf 132507124990160) (lf 132507124990160)) (lf 981884783653765174)))) (node (node (node (node (lf 1335431) (lf 918844284475113544) (lf 1335431) (lf 1335431)) (node (lf 3288719399) (lf 8412616119798322495546) (lf 3288719399) (lf 3288719399)) (node (lf 121509793849485) (lf 7010393326728413020168) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056403) (lf 972874283515314224) (lf 2056403) (lf 2056403))) (node (node (lf 112161729912970) (lf 981879282806915096) (lf 112161729912970) (lf 112161729912970)) (node (lf 101717107957911) (lf 1117010369559838804) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134467) (lf 7305703361494888349704) (lf 14430134467) (lf 14430134467)) (lf 3244301)) (node (node (lf 120409073868947) (lf 16643866648) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033746499) (lf 1103492968776024076) (lf 5033746499) (lf 5033746499)) (node (lf 122610379350219) (lf 7453250294686092181516) (lf 122610379350219) (lf 122610379350219)) (lf 3195211)) (node (node (lf 7046832167) (lf 8043600170231632674868) (lf 7046832167) (lf 7046832167)) (node (lf 48933703852103) (lf 1130522265135022122) (lf 48933703852103) (lf 48933703852103)) (node (lf 108203214755541699262988326) (lf 747687705076613156) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 1879244811))) (node (node (node (lf 1122437) (lf 136353133158476) (lf 1122437) (lf 1122437)) (node (lf 12819226791) (lf 1080983769819332666) (lf 12819226791) (lf 12819226791)) (node (lf 7449747535) (lf 7674521149379438624776) (lf 7449747535) (lf 7449747535)) (node (lf 7986667575) (lf 909828286778523704) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237139) (lf 131953475354648) (lf 1237139) (lf 1237139)) (node (lf 3825655833) (lf 1117018066275565654) (lf 3825655833) (lf 3825655833)) (node (lf 14832804037) (lf 7305793433487435923464) (lf 14832804037) (lf 14832804037)) (lf 3195163)) (node (node (lf 1335331) (lf 136353803845660) (lf 1335331) (lf 1335331)) (node (lf 55531042086981) (lf 1130517865746268182) (lf 55531042086981) (lf 55531042086981)) (node (lf 1826911) (lf 8191048005539336503318) (lf 1826911) (lf 1826911)) (lf 3490133)) (node (node (lf 10920940896786177097736) (lf 8412679166894570913844) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 99135754527523827993837576) (lf 1130512370469748792) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 61030076604459) (lf 909817291662245924) (lf 61030076604459) (lf 61030076604459)) (lf 9329000476))) (node (node (node (lf 1630343) (lf 136354743771236) (lf 1630343) (lf 1630343)) (node (lf 12550840499) (lf 1080980472223924296) (lf 12550840499) (lf 12550840499)) (node (lf 16040845519) (lf 6272631650169745866760) (lf 16040845519) (lf 16040845519)) (node (lf 2056429) (lf 8191291225207982391364) (lf 2056429) (lf 2056429))) (node (node (lf 1237015) (lf 981886979388424216) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029082) (lf 136355549839460) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 135804653068487) (lf 7969930263337716285448) (lf 135804653068487) (lf 135804653068487)) (lf 3375405)) (node (node (lf 6778429477) (lf 7379535393577343860780) (lf 6778429477) (lf 6778429477)) (node (lf 125907840311429) (lf 1130534358689366042) (lf 125907840311429) (lf 125907840311429)) (node (lf 1810641) (lf 7969849206241004863510) (lf 1810641) (lf 1810641)) (lf 3514795)) (node (node (lf 783720904639398026) (lf 7527109351664846848054) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 972891882211803272) (lf 1103500669115629636) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 132507192058063) (lf 7969822193439333613606) (lf 132507192058063) (lf 132507192058063)) (lf 963869282075574283))) (node (node (node (lf 1269899) (lf 109955994845208) (lf 1269899) (lf 1269899)) (node (lf 103916265447589) (lf 1080990367828721736) (lf 103916265447589) (lf 103916265447589)) (node (lf 132505178579145) (lf 7674593206973476683784) (lf 132505178579145) (lf 132505178579145)) (node (lf 3195139) (lf 999913473465630800) (lf 3195139) (lf 3195139))) (node (node (lf 48929945346057) (lf 136353132675096) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819292335) (lf 1130514566271811592) (lf 12819292335) (lf 12819292335)) (node (lf 14564384981) (lf 6125012663782550487052) (lf 14564384981) (lf 14564384981)) (lf 3391803)) (node (node (lf 6912663591) (lf 8412679162496524402732) (lf 6912663591) (lf 6912663591)) (node (lf 118211393167559) (lf 1130511269750145062) (lf 118211393167559) (lf 118211393167559)) (node (lf 1603336999258325028) (lf 7674593216869081333786) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539307)) (node (node (lf 95119232770189) (lf 8412679167994082541622) (lf 95119232770189) (lf 95119232770189)) (node (lf 981896882577490058) (lf 1130525566220091472) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132506990543024) (lf 6789194546121779052586) (lf 132506990543024) (lf 132506990543024)) (lf 131953610252342))))) (node (node (node (node (node (lf 286739) (lf 918836587893719098) (lf 286739) (lf 286739)) (node (lf 130304007577741) (lf 8412697182392592056374) (lf 130304007577741) (lf 130304007577741)) (node (lf 42336231399437) (lf 1130534362850115672) (lf 42336231399437) (lf 42336231399437)) (node (lf 1666396739890462770) (lf 7453313361573549899818) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 24740957921293) (lf 125351036682264) (lf 24740957921293) (lf 24740957921293)) (node (lf 1499191) (lf 1117009269511323724) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 6494019600652427411464) (lf 5839167571) (lf 5839167571)) (lf 3350935)) (node (node (lf 1261056277933662216) (lf 117654858416152) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 12819308721) (lf 137997836943368) (lf 12819308721) (lf 12819308721)) (node (lf 136903762043081) (lf 7453223273088327909388) (lf 136903762043081) (lf 136903762043081)) (lf 3277119)) (node (node (lf 819750800901554310) (lf 8486484153190006341676) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127008023109831) (lf 1130525563401519142) (lf 127008023109831) (lf 127008023109831)) (node (lf 1099008066820260004) (lf 8191120065332397817882) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3424627))) (node (node (node (lf 1335443) (lf 981894678989979720) (lf 1335443) (lf 1335443)) (node (lf 7449468971) (lf 8043699252721969889338) (lf 7449468971) (lf 7449468971)) (node (lf 130305886822541) (lf 630578721601978376) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224480056518695862450) (lf 7453367412465659838520) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695879) (lf 136350984929304) (lf 1695879) (lf 1695879)) (node (lf 105015642742935) (lf 1117019165652992084) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 7231952413996934955016) (lf 1744981) (lf 1744981)) (lf 3260687)) (node (node (lf 981886983751221386) (lf 136351521865756) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13624729795) (lf 137998105378828) (lf 13624729795) (lf 13624729795)) (node (lf 9224371956933029675210) (lf 792710507210866700) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3375437)) (node (node (lf 3288637449) (lf 7896107282434980642868) (lf 3288637449) (lf 3288637449)) (node (lf 57729259986953) (lf 1130507971886301232) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805189808295) (lf 6789194542823244169252) (lf 135805189808295) (lf 135805189808295)) (lf 116553869885451))) (node (node (node (lf 13221601413) (lf 1035945571368353878) (lf 13221601413) (lf 13221601413)) (node (lf 11879702701) (lf 1117019163908161594) (lf 11879702701) (lf 11879702701)) (node (lf 7449731143) (lf 6051225685288554807304) (lf 7449731143) (lf 7449731143)) (node (lf 16577781943) (lf 972878681561825336) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 954863182198259736) (lf 14161207443) (lf 14161207443)) (node (lf 16711622837) (lf 136353804009558) (lf 16711622837) (lf 16711622837)) (node (lf 48934106488855) (lf 882780300735184904) (lf 48934106488855) (lf 48934106488855)) (lf 3473693)) (node (node (lf 12013838499) (lf 131956831207452) (lf 12013838499) (lf 12013838499)) (node (lf 117111478853827) (lf 1130494776270176282) (lf 117111478853827) (lf 117111478853827)) (node (lf 14967070927) (lf 6494001593950499291158) (lf 14967070927) (lf 14967070927)) (lf 3178841)) (node (node (lf 58827831894059) (lf 981883681927544884) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912455614601) (lf 1130511271360757822) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175177957) (lf 765703203097755686) (lf 16175177957) (lf 16175177957)) (lf 837764092583575559))) (node (node (node (lf 9195012228) (lf 131956831510630) (lf 9195012228) (lf 9195012228)) (node (lf 12282388627) (lf 963880278534307912) (lf 12282388627) (lf 12282388627)) (node (lf 12396576851988690042896) (lf 7969732104954111623176) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1941725) (lf 8781560015069509140550) (lf 1941725) (lf 1941725))) (node (node (lf 84022336846697872777953286) (lf 136351924568088) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685107381) (lf 1130485978969063432) (lf 12685107381) (lf 12685107381)) (node (lf 9076798002144061571222) (lf 999873891047030792) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3375413)) (node (node (lf 99517413499013) (lf 1080966176693501996) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670170696942895236) (lf 1130507971080994852) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7181492323) (lf 7969885235038023893014) (lf 7181492323) (lf 7181492323)) (lf 3506533)) (node (node (lf 26941055131685) (lf 1116994974383554614) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829979607107) (lf 1130517868967493702) (lf 58829979607107) (lf 58829979607107)) (node (lf 131957436039342) (lf 8781505954281794551846) (lf 131957436039342) (lf 131957436039342)) (lf 136351522578484)))) (node (node (node (node (lf 1106053) (lf 1035930177937129530) (lf 1106053) (lf 1106053)) (node (lf 8707709976289488486564) (lf 1117018064128081974) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1495239061920055308) (lf 5534653800828964536328) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2007251) (lf 855777394668585002) (lf 2007251) (lf 2007251))) (node (node (lf 80999653353768227677749252) (lf 16643227672) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638307680295) (lf 1117018065604477004) (lf 34638307680295) (lf 34638307680295)) (node (lf 6107586627) (lf 7305676339897124077576) (lf 6107586627) (lf 6107586627)) (lf 3178761)) (node (node (lf 50029725442067) (lf 131956025802776) (lf 50029725442067) (lf 50029725442067)) (node (lf 1548473) (lf 1130493675819008012) (lf 1548473) (lf 1548473)) (node (lf 16711885001) (lf 6789149493632830849036) (lf 16711885001) (lf 16711885001)) (lf 3162439)) (node (node (lf 8486322024707295297670) (lf 1080989266438029356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466157489772093574) (lf 1103483075184492586) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1892455) (lf 8191210137324945391642) (lf 1892455) (lf 1892455)) (lf 3449251))) (node (node (node (lf 1089541) (lf 131954818211912) (lf 1089541) (lf 1089541)) (node (lf 11879702699) (lf 1117009268303364154) (lf 11879702699) (lf 11879702699)) (node (lf 8707854109071898132620) (lf 6124994647185017716744) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007221) (lf 8781532985775163473976) (lf 2007221) (lf 2007221))) (node (node (lf 3288473613) (lf 918833285130780696) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925142) (lf 8412697199984778100822) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 186922882998340) (lf 7969822176946659196936) (lf 186922882998340) (lf 186922882998340)) (lf 3227927)) (node (node (lf 19059154956) (lf 1026930672914726940) (lf 19059154956) (lf 19059154956)) (node (lf 15235375299) (lf 1130494776001740822) (lf 15235375299) (lf 15235375299)) (node (lf 9224371956382669815962) (lf 7674674273965792755724) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211601)) (node (node (lf 7046733833) (lf 1117002670830846004) (lf 7046733833) (lf 7046733833)) (node (lf 57730333745221) (lf 1130514568956166192) (lf 57730333745221) (lf 57730333745221)) (node (lf 1108012517094375590) (lf 8191147092427720228900) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 16644104216))) (node (node (node (lf 73735) (lf 1035947770123173978) (lf 73735) (lf 73735)) (node (lf 131953275027628) (lf 7896125307828606435400) (lf 131953275027628) (lf 131953275027628)) (node (lf 14966989007) (lf 6789095448238279049224) (lf 14966989007) (lf 14966989007)) (node (lf 136905708437720) (lf 972881980096708670) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14295670917) (lf 1035927976698888216) (lf 14295670917) (lf 14295670917)) (node (lf 1414164371814629418) (lf 1080990369036681306) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 119311441748167) (lf 7969885227341442498568) (lf 119311441748167) (lf 119311441748167)) (lf 3260711)) (node (node (lf 15235080355) (lf 7896017206044386557996) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182403) (lf 1130507970409906202) (lf 125908377182403) (lf 125908377182403)) (node (lf 14967087313) (lf 6494019608349008805910) (lf 14967087313) (lf 14967087313)) (lf 3359067)) (node (node (lf 90068884532267570048622602) (lf 1117018063993864244) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 119310502109321) (lf 1130522266477199422) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676909) (lf 7969786164642314584102) (lf 15906676909) (lf 15906676909)) (lf 1035922481624170540))) (node (node (node (lf 13422895236) (lf 16644104298) (lf 13422895236) (lf 13422895236)) (node (lf 1387139475112869924) (lf 8486484168583169130568) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1513254010118275088) (lf 6272640657369000624136) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 909407) (lf 8191327255104513048646) (lf 909407) (lf 909407))) (node (node (lf 118209782145171) (lf 981894675969933336) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058221) (lf 1130496974085505032) (lf 12685058221) (lf 12685058221)) (node (lf 1777753) (lf 6272568601973985820684) (lf 1777753) (lf 1777753)) (lf 3506485)) (node (node (lf 810742502000967812) (lf 8486403088396713525292) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 56630687899719) (lf 1130525563267301412) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007363) (lf 6125057707475405668378) (lf 15504007363) (lf 15504007363)) (lf 3424615)) (node (node (lf 1351106279510458404) (lf 1117002670965063734) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 99740291233317385788735498) (lf 1130534361642156102) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192107185) (lf 7969885243834116915238) (lf 132507192107185) (lf 132507192107185)) (lf 918834388870463542)))) (node (node (node (node (lf 1597573) (lf 131953878720570) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488437388) (lf 136355549462582) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793849541) (lf 6272523563778688778248) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023635) (lf 7305793455477668479024) (lf 2023635) (lf 2023635))) (node (node (lf 94567463469188) (lf 918828887084204056) (lf 94567463469188) (lf 94567463469188)) (node (lf 93696104730989123407855638) (lf 8043744303011894837332) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295916739) (lf 765686710423339016) (lf 14295916739) (lf 14295916739)) (lf 3326217)) (node (node (lf 85232590831888008332066826) (lf 131956831207448) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 1130504670935449612) (lf 1597507) (lf 1597507)) (node (lf 1558297154224275530) (lf 8781397853597086302220) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3293511)) (node (node (lf 7046750245) (lf 136355549380652) (lf 7046750245) (lf 7046750245)) (node (lf 48933166964805) (lf 1130512369530224682) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029808136231) (lf 7305658340891777351716) (lf 61029808136231) (lf 61029808136231)) (lf 3359103))) (node (node (node (lf 2483134469) (lf 981896878281670732) (lf 2483134469) (lf 2483134469)) (node (lf 11745452199) (lf 1117010367815008314) (lf 11745452199) (lf 11745452199)) (node (lf 5436465227) (lf 7231799291609604079624) (lf 5436465227) (lf 5436465227)) (node (lf 974903) (lf 8781541992974418231352) (lf 974903) (lf 974903))) (node (node (lf 5436219409) (lf 1026919677798285336) (lf 5436219409) (lf 5436219409)) (node (lf 1515577) (lf 1117012568717344854) (lf 1515577) (lf 1515577)) (node (lf 14295916741) (lf 7453340364479616499720) (lf 14295916741) (lf 14295916741)) (lf 3424537)) (node (node (lf 4228112407) (lf 136353132675100) (lf 4228112407) (lf 4228112407)) (node (lf 46734412161093) (lf 1130507970141470742) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810645) (lf 6125012669280108625942) (lf 1810645) (lf 1810645)) (lf 3391829)) (node (node (lf 7046897673) (lf 954862084163272756) (lf 7046897673) (lf 7046897673)) (node (lf 48933703852041) (lf 138000521297968) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274597) (lf 8781478931584518651940) (lf 7047274597) (lf 7047274597)) (lf 100064886702108))) (node (node (node (lf 1122439) (lf 1035953267949748324) (lf 1122439) (lf 1122439)) (node (lf 3959873587) (lf 7896161336625625464904) (lf 3959873587) (lf 3959873587)) (node (lf 16040714443) (lf 7674539163777948139528) (lf 16040714443) (lf 16040714443)) (node (lf 136905573990584) (lf 8191246189211708604484) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 116560313335940) (lf 900822184887795736) (lf 116560313335940) (lf 116560313335940)) (node (lf 105015911276699) (lf 136355549757530) (lf 105015911276699) (lf 105015911276699)) (node (lf 122609976631495) (lf 7674755336560062316552) (lf 122609976631495) (lf 122609976631495)) (lf 3195179)) (node (node (lf 1351717) (lf 7896026213243641315372) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 1130517866014703642) (lf 117111478853765) (lf 117111478853765)) (node (lf 1827025) (lf 8191183113528157863958) (lf 1827025) (lf 1827025)) (lf 3539291)) (node (node (lf 102815948431523) (lf 136351522308148) (lf 102815948431523) (lf 102815948431523)) (node (lf 936859236700815496) (lf 1130512371275055172) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449960551) (lf 7305739406784581795878) (lf 7449960551) (lf 7449960551)) (lf 819754097288069172))) (node (node (node (lf 352267) (lf 16644964363) (lf 352267) (lf 352267)) (node (lf 169328549208100) (lf 1026930673317609544) (lf 169328549208100) (lf 169328549208100)) (node (lf 132505178595529) (lf 7231871349203642138632) (lf 132505178595529) (lf 132505178595529)) (node (lf 1720439936224313406) (lf 999910174930747466) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 117659959222406) (lf 131954817695768) (lf 117659959222406) (lf 117659959222406)) (node (lf 11732412989545260630046) (lf 1130507969201946632) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 48933972287513) (lf 7453160222693544607756) (lf 48933972287513) (lf 48933972287513)) (lf 3424567)) (node (node (lf 8412526040113556504708) (lf 1117004869317263404) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768159698950) (lf 1103483074916057126) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1603338648727339076) (lf 6789149501329412243482) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3441003)) (node (node (lf 97318390292645) (lf 1080980471015964726) (lf 97318390292645) (lf 97318390292645)) (node (lf 8043708269824413548682) (lf 138002266128458) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507124990128) (lf 7969930279830390702118) (lf 132507124990128) (lf 132507124990128)) (lf 1026920779927552054)))) (node (node (node (node (lf 1597575) (lf 963880277192015879) (lf 1597575) (lf 1597575)) (node (lf 4228259887) (lf 8486403096093294919738) (lf 4228259887) (lf 4228259887)) (node (lf 130306155323589) (lf 7231754255613330292744) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056371) (lf 1071953475720249392) (lf 2056371) (lf 2056371))) (node (node (lf 81605370723245044590002182) (lf 1026915279751708696) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015777091751) (lf 1080983771564163156) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134419) (lf 7969786148149640167432) (lf 14430134419) (lf 14430134419)) (lf 3326221)) (node (node (lf 102264984453258) (lf 16644964376) (lf 102264984453258) (lf 102264984453258)) (node (lf 13356277955) (lf 1130514566540247052) (lf 13356277955) (lf 13356277955)) (node (lf 122610245066955) (lf 7674611223571009454092) (lf 122610245066955) (lf 122610245066955)) (lf 3244363)) (node (node (lf 3825524745) (lf 819754095341912116) (lf 3825524745) (lf 3825524745)) (node (lf 57729796874311) (lf 1130525563669954602) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407143526599) (lf 8781397866791225835556) (lf 131407143526599) (lf 131407143526599)) (lf 98965106622488))) (node (node (node (lf 11074084997) (lf 136353133191244) (lf 11074084997) (lf 11074084997)) (node (lf 16040452263) (lf 1117012566838296634) (lf 16040452263) (lf 16040452263)) (node (lf 5302214727) (lf 7969669054559328321544) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 7969930289725995352120) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269907) (lf 136351521865752) (lf 1269907) (lf 1269907)) (node (lf 3825639449) (lf 1035945569153761366) (lf 3825639449) (lf 3825639449)) (node (lf 9003002018649834406084) (lf 7453367386077380771848) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3277083)) (node (node (lf 2885984291) (lf 119853881704476) (lf 2885984291) (lf 2885984291)) (node (lf 55531042021381) (lf 1130525562327777302) (lf 55531042021381) (lf 55531042021381)) (node (lf 6376087639) (lf 6125057705276382412822) (lf 6376087639) (lf 6376087639)) (lf 3539285)) (node (node (lf 10920940896786848202760) (lf 8486466143189543338036) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 114912455614661) (lf 1130514569493037112) (lf 114912455614661) (lf 114912455614661)) (node (lf 1630363545429098570) (lf 972867686445547556) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 16643227659))) (node (node (node (lf 1122313) (lf 136354743484427) (lf 1122313) (lf 1122313)) (node (lf 12148170915) (lf 1117009269242888264) (lf 12148170915) (lf 12148170915)) (node (lf 8781650092566125297862) (lf 6493992579054663139336) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056413) (lf 936856481612562500) (lf 2056413) (lf 2056413))) (node (node (lf 17044108140563) (lf 1026922976333217816) (lf 17044108140563) (lf 17044108140563)) (node (lf 9224227824150619963546) (lf 136354877751398) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122609976533143) (lf 8191291192222633558024) (lf 122609976533143) (lf 122609976533143)) (lf 3440941)) (node (node (lf 55528894341157) (lf 7527109346167288709164) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182341) (lf 1130494776941264932) (lf 125908377182341) (lf 125908377182341)) (node (lf 1777873) (lf 8191210135125922136086) (lf 1777873) (lf 1777873)) (lf 3375461)) (node (node (lf 837765199746654346) (lf 7896044233139708969014) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1663051) (lf 1130522266879852612) (lf 1663051) (lf 1663051)) (node (lf 132507192058031) (lf 8191183122324250886182) (lf 132507192058031) (lf 132507192058031)) (lf 98965107064884))) (node (node (node (lf 1400971) (lf 112155286536216) (lf 1400971) (lf 1400971)) (node (lf 12685090997) (lf 1117019164847685704) (lf 12685090997) (lf 12685090997)) (node (lf 16174948557) (lf 7969741112153366380552) (lf 16174948557) (lf 16174948557)) (node (lf 3227907) (lf 999917871512141912) (lf 3227907) (lf 3227907))) (node (node (lf 48932092846103) (lf 981901273039798296) (lf 48932092846103) (lf 48932092846103)) (node (lf 105015911309487) (lf 1130517864806744072) (lf 105015911309487) (lf 105015911309487)) (node (lf 119311441764553) (lf 6272586616372495335436) (lf 119311441764553) (lf 119311441764553)) (lf 3440955)) (node (node (lf 88859811120685952352403462) (lf 8486466138791496826924) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127007486189767) (lf 1130512369261789222) (lf 127007486189767) (lf 127007486189767)) (node (lf 1603338648727093284) (lf 8191102050933888303130) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3285391)) (node (node (lf 130303739125925) (lf 8486466144289054965814) (lf 130303739125925) (lf 130303739125925)) (node (lf 981897982089117834) (lf 138002668781648) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974947) (lf 7969786166841337839658) (lf 974947) (lf 974947)) (lf 131953610285110))))) (node (node (node (node (node (lf 548883) (lf 963872584167505978) (lf 548883) (lf 548883)) (node (lf 103915460010125) (lf 981884781439172662) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 138003608305758) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023669) (lf 7674674290458467172394) (lf 2023669) (lf 2023669))) (node (node (lf 42333143965709) (lf 126450682527768) (lf 42333143965709) (lf 42333143965709)) (node (lf 34638441930791) (lf 8486466156383682871372) (lf 34638441930791) (lf 34638441930791)) (node (lf 6107603027) (lf 6789167505832317108232) (lf 6107603027) (lf 6107603027)) (lf 3514795)) (node (node (lf 1269787) (lf 131955757334552) (lf 1269787) (lf 1269787)) (node (lf 1564857) (lf 1130534357481406472) (lf 1564857) (lf 1564857)) (node (lf 14564368585) (lf 7969732107153134878732) (lf 14564368585) (lf 14564368585)) (lf 3350935)) (node (node (lf 1035923583015338118) (lf 1117012565898772524) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7896134315035445444742) (lf 137999850209318) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1099004218327990436) (lf 7969822186842263846938) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3506547))) (node (node (node (lf 1597587) (lf 1026930675263766600) (lf 1597587) (lf 1597587)) (node (lf 4228243495) (lf 8486421110491804434490) (lf 4228243495) (lf 4228243495)) (node (lf 8707854109071898132676) (lf 8781280757807751200776) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2040053) (lf 7674728341350577111096) (lf 2040053) (lf 2040053))) (node (node (lf 1695919) (lf 819754091852234776) (lf 1695919) (lf 1695919)) (node (lf 135801968320663) (lf 131955623280724) (lf 135801968320663) (lf 135801968320663)) (node (lf 1531272257522516036) (lf 7305739390291907379208) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3293455)) (node (node (lf 19059154970) (lf 136351656099868) (lf 19059154970) (lf 19059154970)) (node (lf 14161600707) (lf 1130534357749841932) (lf 14161600707) (lf 14161600707)) (node (lf 9224371956933029675162) (lf 8781442889593360089100) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3457357)) (node (node (lf 7046832165) (lf 8412616116499787612212) (lf 7046832165) (lf 7046832165)) (node (lf 48933703852101) (lf 1130511270421233712) (lf 48933703852101) (lf 48933703852101)) (node (lf 1108016365720846534) (lf 7305703376888051138596) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 126453166161944))) (node (node (node (lf 1351813) (lf 117657073172566) (lf 1351813) (lf 1351813)) (node (lf 132503030849709) (lf 131953878450234) (lf 132503030849709) (lf 132503030849709)) (node (lf 7449862223) (lf 6125012661583527231496) (lf 7449862223) (lf 7449862223)) (node (lf 16577650871) (lf 999900279326097464) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 963870381587218456) (lf 12013756563) (lf 12013756563)) (node (lf 136351858475188) (lf 136355549724758) (lf 136351858475188) (lf 136351858475188)) (node (lf 52232641372183) (lf 8781532959386884407304) (lf 52232641372183) (lf 52232641372183)) (lf 3490077)) (node (node (lf 15235063971) (lf 136354877718556) (lf 15235063971) (lf 15235063971)) (node (lf 125907571876035) (lf 1130496975293464602) (lf 125907571876035) (lf 125907571876035)) (node (lf 14967038159) (lf 6789149499130388987926) (lf 14967038159) (lf 14967038159)) (lf 3227993)) (node (node (lf 58827831861283) (lf 1080983769416679476) (lf 58827831861283) (lf 58827831861283)) (node (lf 119310502125705) (lf 1130512370872401982) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175177933) (lf 6789194543922755797030) (lf 16175177933) (lf 16175177933)) (lf 837764098019508268))) (node (node (node (lf 109960357789828) (lf 136354877988966) (lf 109960357789828) (lf 109960357789828)) (node (lf 12550824099) (lf 1080981571735568456) (lf 12550824099) (lf 12550824099)) (node (lf 12396576851988690042896) (lf 8191093033839028895752) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1941693) (lf 7969930297422576746566) (lf 1941693) (lf 1941693))) (node (node (lf 84023517438318590189256710) (lf 918844280247222296) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685107373) (lf 1130488177992351752) (lf 12685107373) (lf 12685107373)) (node (lf 9076770979996205891734) (lf 1071931485487693832) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3391797)) (node (node (lf 125906229502117) (lf 1116994973712465964) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 1130512369127571492) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504023779) (lf 7674755344256643710998) (lf 15504023779) (lf 15504023779)) (lf 3539301)) (node (node (lf 26941055131661) (lf 7896107283534492270646) (lf 26941055131661) (lf 26941055131661)) (node (lf 99739700883462732043010058) (lf 1130522267014070342) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080995317645164718) (lf 7674728331454972461094) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 837769590141796359)))) (node (node (node (node (lf 1138821) (lf 1035930178205564986) (lf 1138821) (lf 1138821)) (node (lf 8707655931444491223180) (lf 1117019163639726134) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082885) (lf 5682227753418909384712) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007219) (lf 999892582744703018) (lf 2007219) (lf 2007219))) (node (node (lf 81000833945388945089052676) (lf 810742494416699416) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638307581975) (lf 1117019165116121164) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107586579) (lf 7453250292487068925960) (lf 6107586579) (lf 6107586579)) (lf 3211529)) (node (node (lf 50031738724379) (lf 136354072313880) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548465) (lf 1130494775330652172) (lf 1548465) (lf 1548465)) (node (lf 1117012018962530504) (lf 7010510422517748121612) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3211591)) (node (node (lf 3288653861) (lf 1117018063456993324) (lf 3288653861) (lf 3288653861)) (node (lf 8486466157489704943750) (lf 1130504672948715562) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61029942616135) (lf 6272640672762163413028) (lf 61029942616135) (lf 61029942616135)) (lf 3187075))) (node (node (node (lf 872488965) (lf 131954818244680) (lf 872488965) (lf 872488965)) (node (lf 11879702695) (lf 8043744288718243676218) (lf 11879702695) (lf 11879702695)) (node (lf 8707854107422429315212) (lf 6272568599774962565128) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023543) (lf 7674737348549831868472) (lf 2023543) (lf 2023543))) (node (node (lf 5435957261) (lf 954862082686615576) (lf 5435957261) (lf 5435957261)) (node (lf 9076626847213796245654) (lf 8486484176279750525014) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368595) (lf 828737105206640648) (lf 14564368595) (lf 14564368595)) (lf 3277079)) (node (node (lf 2080595991) (lf 109958276907036) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 1130496975025029142) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1810651) (lf 828739304229896204) (lf 1810651) (lf 1810651)) (lf 3244369)) (node (node (lf 3825606665) (lf 918833287144243252) (lf 3825606665) (lf 3825606665)) (node (lf 48933166948361) (lf 1130517867491098672) (lf 48933166948361) (lf 48933166948361)) (node (lf 1108016365720617126) (lf 792723701350400036) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 16644136984))) (node (node (node (lf 188423) (lf 1035947770391609434) (lf 188423) (lf 188423)) (node (lf 1466419) (lf 8412634141893413404744) (lf 1466419) (lf 1466419)) (node (lf 16040730831) (lf 7010456377123196321800) (lf 16040730831) (lf 16040730831)) (node (lf 136905708437688) (lf 1071961172301643838) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12080791684) (lf 100062672109592) (lf 12080791684) (lf 12080791684)) (node (lf 1414164371814629402) (lf 1117019166055645274) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610110881991) (lf 8191246156226359771144) (lf 122610110881991) (lf 122610110881991)) (lf 3309863)) (node (node (lf 12013887651) (lf 8412526040109193527340) (lf 12013887651) (lf 12013887651)) (node (lf 117111747322053) (lf 1130511268944838682) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827037) (lf 7010528442413815775254) (lf 1827037) (lf 1827037)) (lf 3440987)) (node (node (lf 90068884532267569981440010) (lf 1035926877456089140) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119311039013001) (lf 1130525565012131902) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906480301) (lf 792724800862027814) (lf 15906480301) (lf 15906480301)) (lf 94567328989228))) (node (node (node (lf 1138699) (lf 16643866635) (lf 1138699) (lf 1138699)) (node (lf 169328549208114) (lf 981894677043822664) (lf 169328549208114) (lf 169328549208114)) (node (lf 14027448525) (lf 6494001586253917896712) (lf 14027448525) (lf 14027448525)) (node (lf 909375) (lf 972886378143219782) (lf 909375) (lf 909375))) (node (node (lf 100065692762246) (lf 1026930672914726936) (lf 100065692762246) (lf 100065692762246)) (node (lf 1564735) (lf 1130500272620437512) (lf 1564735) (lf 1564735)) (node (lf 48934106603593) (lf 6493929530858903093260) (lf 48934106603593) (lf 48934106603593)) (lf 3522869)) (node (node (lf 1026919682631049378) (lf 1117002670293975084) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 98530627489893313900199942) (lf 1130534359360454692) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007331) (lf 738675008263716890) (lf 15504007331) (lf 15504007331)) (lf 3457383)) (node (node (lf 1351106279510458380) (lf 918834386655871030) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 113813212455107) (lf 1130517869235929162) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507191877809) (lf 891803992664358950) (lf 132507191877809) (lf 132507191877809)) (lf 954863182198259723)))) (node (node (node (node (lf 1138823) (lf 136351925198906) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 7896107285733515526202) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 6493884492663606050824) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023603) (lf 7969876242132420296752) (lf 2023603) (lf 2023603))) (node (node (lf 112159649513604) (lf 954857684640038936) (lf 112159649513604) (lf 112159649513604)) (node (lf 93696104703966975552176150) (lf 8486466160781729382484) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14295916691) (lf 6789194527430081380360) (lf 14295916691) (lf 14295916691)) (lf 3178765)) (node (node (lf 85232590957989897477251082) (lf 136354877718552) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4765294659) (lf 1130507969470382092) (lf 4765294659) (lf 4765294659)) (node (lf 1558297154224275482) (lf 6789167508031340363788) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3342663)) (node (node (lf 3825606695) (lf 7379517383576880857140) (lf 3825606695) (lf 3825606695)) (node (lf 57729259987013) (lf 1130514568553513002) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214782563847118798918) (lf 7453232293481722200100) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3383707))) (node (node (node (lf 4630618117) (lf 1035940073810214988) (lf 4630618117) (lf 4630618117)) (node (lf 12819226795) (lf 8486484160886587736122) (lf 12819226795) (lf 12819226795)) (node (lf 5436465223) (lf 7305586267904576503816) (lf 5436465223) (lf 5436465223)) (node (lf 7986798679) (lf 7674755362948341383224) (lf 7986798679) (lf 7986798679))) (node (node (lf 1204243) (lf 1035926877187244056) (lf 1204243) (lf 1204243)) (node (lf 3825655861) (lf 8486529212276024311894) (lf 3825655861) (lf 3825655861)) (node (lf 14832836821) (lf 8191210127429340741640) (lf 14832836821) (lf 14832836821)) (lf 3490073)) (node (node (lf 6375596055) (lf 136353669611548) (lf 6375596055) (lf 6375596055)) (node (lf 55530505183301) (lf 1130512368188047382) (lf 55530505183301) (lf 55530505183301)) (node (lf 1810637) (lf 6789095455934860443670) (lf 1810637) (lf 1810637)) (lf 3424597)) (node (node (lf 10920724719606016802824) (lf 1117009267900710964) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 57729796874249) (lf 1130534360165761072) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274569) (lf 7453367401470543560740) (lf 7047274569) (lf 7047274569)) (lf 116553869918219))) (node (node (node (lf 1237127) (lf 131956697260132) (lf 1237127) (lf 1237127)) (node (lf 3959840787) (lf 8412670170690432434248) (lf 3959840787) (lf 3959840787)) (node (lf 14966972615) (lf 8191047997842755108872) (lf 14966972615) (lf 14966972615)) (node (lf 2056411) (lf 891820485338775620) (lf 2056411) (lf 2056411))) (node (node (lf 116560313335940) (lf 954865381221548056) (lf 116560313335940) (lf 116560313335940)) (node (lf 105015911211163) (lf 1117019166726733924) (lf 105015911211163) (lf 105015911211163)) (node (lf 122609976631447) (lf 8191264170624869285896) (lf 122609976631447) (lf 122609976631447)) (lf 3260715)) (node (node (lf 3557138469) (lf 8412535047308448284716) (lf 3557138469) (lf 3557138469)) (node (lf 125907571875973) (lf 1130525562596212762) (lf 125907571875973) (lf 125907571875973)) (node (lf 14832836817) (lf 828744801788035094) (lf 14832836817) (lf 14832836817)) (lf 3277151)) (node (node (lf 102816082649251) (lf 136355549446196) (lf 102816082649251) (lf 102816082649251)) (node (lf 972888033719779464) (lf 1130514570298343492) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7449960527) (lf 7453313359374526644262) (lf 7449960527) (lf 7449960527)) (lf 900818890580885556))) (node (node (node (lf 614411) (lf 16644964491) (lf 614411) (lf 614411)) (node (lf 12416622771) (lf 1080989268317077576) (lf 12416622771) (lf 12416622771)) (node (lf 16174948559) (lf 7305658325498614562824) (lf 16174948559) (lf 16174948559)) (node (lf 3162371) (lf 1071967769371410506) (lf 3162371) (lf 3162371))) (node (node (lf 963870385950048390) (lf 136352864206872) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819325111) (lf 1130511267736879112) (lf 12819325111) (lf 12819325111)) (node (lf 12691760790363645214744) (lf 7674521151578461880332) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3522871)) (node (node (lf 1026919682631049348) (lf 8412670155297269645356) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 118210990497987) (lf 1130504672680280102) (lf 118210990497987) (lf 118210990497987)) (node (lf 1603338648727339044) (lf 7231871359099246788634) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3457387)) (node (node (lf 97318390292621) (lf 1117009268034928694) (lf 97318390292621) (lf 97318390292621)) (node (lf 927853687049044106) (lf 1130534361910591562) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1085498367919390896) (lf 972868785957175334) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 1035927979182309430)))) (node (node (node (node (lf 1204363) (lf 963880280480464968) (lf 1204363) (lf 1204363)) (node (lf 7449485359) (lf 900822187169611834) (lf 7449485359) (lf 7449485359)) (node (lf 114912724033677) (lf 7453115184498247565320) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859795) (lf 7969849224932702535736) (lf 1859795) (lf 1859795))) (node (node (lf 1433739) (lf 1035922479140667416) (lf 1433739) (lf 1433739)) (node (lf 105015777091735) (lf 1117012568583127124) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698569923) (lf 792708308187611144) (lf 14698569923) (lf 14698569923)) (lf 3162383)) (node (node (lf 119857170497674) (lf 1026915279751708700) (lf 119857170497674) (lf 119857170497674)) (node (lf 13624713411) (lf 1130517865075179532) (lf 13624713411) (lf 13624713411)) (node (lf 122610245066907) (lf 7969759128750899150860) (lf 122610245066907) (lf 122610245066907)) (lf 3260747)) (node (node (lf 7046897703) (lf 1116992775226048564) (lf 7046897703) (lf 7046897703)) (node (lf 44535120453641) (lf 138000118644778) (lf 44535120453641) (lf 44535120453641)) (node (lf 127008828350631) (lf 7453250307880231714852) (lf 127008828350631) (lf 127008828350631)) (lf 100064618266648))) (node (node (node (lf 13221568645) (lf 116557561544788) (lf 13221568645) (lf 13221568645)) (node (lf 16040583343) (lf 1117018064396517434) (lf 16040583343) (lf 16040583343)) (node (lf 6375989323) (lf 8191029983444245594120) (lf 6375989323) (lf 6375989323)) (node (lf 16712130775) (lf 936849884542795832) (lf 16712130775) (lf 16712130775))) (node (node (lf 1466515) (lf 837769590141796376) (lf 1466515) (lf 1466515)) (node (lf 12416639157) (lf 1080990368768245846) (lf 12416639157) (lf 12416639157)) (node (lf 1761367) (lf 7674728314962298044424) (lf 1761367) (lf 1761367)) (lf 3375389)) (node (node (lf 2886000675) (lf 136354072313884) (lf 2886000675) (lf 2886000675)) (node (lf 97926090784102505085681668) (lf 137998776467478) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6376087631) (lf 6272631657866327261206) (lf 6376087631) (lf 6376087631)) (lf 3359063)) (node (node (lf 1400875) (lf 963869283418030132) (lf 1400875) (lf 1400875)) (node (lf 119310502125765) (lf 1130525564609478712) (lf 119310502125765) (lf 119310502125765)) (node (lf 1630363545429098538) (lf 1071946878650482724) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 16644136988))) (node (node (node (lf 1677860873) (lf 136354743804004) (lf 1677860873) (lf 1677860873)) (node (lf 12148170899) (lf 8043744296414825070664) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 6789140484234552836104) (lf 1712209) (lf 1712209)) (node (lf 2056381) (lf 8191327254005001420868) (lf 2056381) (lf 2056381))) (node (node (lf 30238247673875) (lf 1035930175722176536) (lf 30238247673875) (lf 30238247673875)) (node (lf 9224218816401005428890) (lf 136355549855846) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 135804116066455) (lf 936823496263729160) (lf 135804116066455) (lf 135804116066455)) (lf 3457325)) (node (node (lf 99517413499043) (lf 8043618180232095678508) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670172896167502018) (lf 1130496975964553252) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 122060556402896) (lf 8781505945485701529622) (lf 122060556402896) (lf 122060556402896)) (lf 3391845)) (node (node (lf 837764100167843978) (lf 8043618185729653817398) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 50032947060803) (lf 1130525565414785092) (lf 50032947060803) (lf 50032947060803)) (node (lf 131957436235982) (lf 828753597881057318) (lf 131957436235982) (lf 131957436235982)) (lf 98965375500340))) (node (node (node (lf 1663115) (lf 116553869918232) (lf 1663115) (lf 1663115)) (node (lf 12416622757) (lf 131954817974344) (lf 12416622757) (lf 12416622757)) (node (lf 16174948553) (lf 8191102041038283653128) (lf 16174948553) (lf 16174948553)) (node (lf 3252619) (lf 1071975465952804952) (lf 3252619) (lf 3252619))) (node (node (lf 48932092846089) (lf 131955623100440) (lf 48932092846089) (lf 48932092846089)) (node (lf 105015844192430) (lf 1103500665089097736) (lf 105015844192430) (lf 105015844192430)) (node (lf 136903762043093) (lf 6125057699778824273932) (lf 136903762043093) (lf 136903762043093)) (lf 3473723)) (node (node (lf 127005338427555) (lf 1080981569856520236) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023060679) (lf 1130514568285077542) (lf 127008023060679) (lf 127008023060679)) (node (lf 125909316706469) (lf 8781397861293667696666) (lf 125909316706469) (lf 125909316706469)) (lf 3309935)) (node (node (lf 130303739125901) (lf 963870382929657910) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 1130534362313244752) (lf 1679437) (lf 1679437)) (node (lf 811091) (lf 792726999885283370) (lf 811091) (lf 811091)) (lf 136351656763446))))) (node (node (node (node (node (lf 548899) (lf 981886982408585274) (lf 548899) (lf 548899)) (node (lf 130303739076749) (lf 1080983769550897206) (lf 130303739076749) (lf 130303739076749)) (node (lf 1495239061920104516) (lf 1130534363252768862) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2056437) (lf 828755796904312874) (lf 2056437) (lf 2056437))) (node (node (lf 42333143932933) (lf 7113768984) (lf 42333143932933) (lf 42333143932933)) (node (lf 34638441930775) (lf 1117010369022967884) (lf 34638441930775) (lf 34638441930775)) (node (lf 5704933395) (lf 7010528434717234380808) (lf 5704933395) (lf 5704933395)) (lf 3547567)) (node (node (lf 32437673631771) (lf 136353803845656) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564849) (lf 1130485979237498892) (lf 1564849) (lf 1564849)) (node (lf 16711885013) (lf 738667311682322444) (lf 16711885013) (lf 16711885013)) (lf 3547567)) (node (node (lf 1035927981061849222) (lf 8486529189186280128556) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486430125394151096454) (lf 1130534359494672422) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074083391570215076) (lf 8191183115727181119514) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3539315))) (node (node (node (lf 1597603) (lf 1035937874518523976) (lf 1597603) (lf 1597603)) (node (lf 7449468967) (lf 918836585679126586) (lf 7449468967) (lf 7449468967)) (node (lf 8117504253868195217548) (lf 5682272789415183171592) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007269) (lf 7969876246530466807864) (lf 2007269) (lf 2007269))) (node (node (lf 113261375733894) (lf 837768490630152216) (lf 113261375733894) (lf 113261375733894)) (node (lf 7010591510958326464662) (lf 136353669791828) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 186922882998354) (lf 7453313342881852227592) (lf 186922882998354) (lf 186922882998354)) (lf 3326223)) (node (node (lf 156132597514252) (lf 136351924568092) (lf 156132597514252) (lf 156132597514252)) (node (lf 15235342531) (lf 1130488178931875862) (lf 15235342531) (lf 15235342531)) (node (lf 9224371956933029609626) (lf 7231952416195958210572) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490125)) (node (node (lf 3825508361) (lf 900818888634728500) (lf 3825508361) (lf 3825508361)) (node (lf 57729796874309) (lf 1103490772168654896) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108016365720846502) (lf 7453277329477995986980) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 9329000472))) (node (node (node (lf 1613957) (lf 136353804247126) (lf 1613957) (lf 1613957)) (node (lf 16174686383) (lf 136351924961338) (lf 16174686383) (lf 16174686383)) (node (lf 14027448523) (lf 6272586614173472079880) (lf 14027448523) (lf 14027448523)) (node (lf 1117028512710705334) (lf 1071957873766760504) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14161240211) (lf 981884780365135896) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 1117018066544001114) (lf 1531963) (lf 1531963)) (node (lf 103367511432038939215151174) (lf 7453376393276635529224) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3522845)) (node (node (lf 11476983971) (lf 16643866652) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289283) (lf 1130500273828397082) (lf 117111747289283) (lf 117111747289283)) (node (lf 122610177982670) (lf 7969741119849947774998) (lf 122610177982670) (lf 122610177982670)) (lf 3277145)) (node (node (lf 90067113590792198824411146) (lf 1117012566435643444) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311039013061) (lf 1130514569895690302) (lf 119311039013061) (lf 119311039013061)) (node (lf 16175177901) (lf 7010555472807673069606) (lf 16175177901) (lf 16175177901)) (lf 1026915282100977708))) (node (node (node (lf 109960357789828) (lf 136354878021734) (lf 109960357789828) (lf 109960357789828)) (node (lf 12550824083) (lf 1117010368754532424) (lf 12550824083) (lf 12550824083)) (node (lf 1513254010252525584) (lf 738665112659066888) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 1810621) (lf 8191291226307494019142) (lf 1810621) (lf 1810621))) (node (node (lf 84023517546408279848181766) (lf 954873077803057176) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1548469) (lf 1130493675550572552) (lf 1548469) (lf 1548469)) (node (lf 9076798002144061472918) (lf 6051207673089068548108) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3424565)) (node (node (lf 125905692565637) (lf 7896107278036934131756) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172896167501956) (lf 1130514568150859812) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15369789635) (lf 972859989864153110) (lf 15369789635) (lf 15369789635)) (lf 3359079)) (node (node (lf 24741897609229) (lf 8412616117599299239990) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291179273090748661770) (lf 1130525565549002822) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407076245678) (lf 7969876236634862157862) (lf 131407076245678) (lf 131407076245678)) (lf 837769595577647158)))) (node (node (node (node (lf 1204357) (lf 102263641948218) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486540) (lf 131953610014774) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323595) (lf 6051162634893771505672) (lf 130306155323595) (lf 130306155323595)) (node (lf 2056439) (lf 828759095439196208) (lf 2056439) (lf 2056439))) (node (node (lf 81000834017446539126980612) (lf 837764092583575576) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 65425170161703) (lf 136353132920908) (lf 65425170161703) (lf 65425170161703)) (node (lf 14430150867) (lf 7969759126551875895304) (lf 14430150867) (lf 14430150867)) (lf 3227913)) (node (node (lf 50031738740763) (lf 131956696973336) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515697) (lf 1130496974353940492) (lf 1515697) (lf 1515697)) (node (lf 1794139) (lf 7231871351402665394188) (lf 1794139) (lf 1794139)) (lf 3227975)) (node (node (lf 3825524773) (lf 1117019162968637484) (lf 3825524773) (lf 3825524773)) (node (lf 1646665) (lf 1130507971483648042) (lf 1646665) (lf 1646665)) (node (lf 61029942616103) (lf 6494001601647080685604) (lf 61029942616103) (lf 61029942616103)) (lf 3219847))) (node (node (node (lf 2483101701) (lf 136352864723016) (lf 2483101701) (lf 2483101701)) (node (lf 12819243183) (lf 963872581952913466) (lf 12819243183) (lf 12819243183)) (node (lf 8707854109071898083468) (lf 6493929528659879837704) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974951) (lf 7969885253729721565240) (lf 974951) (lf 974951))) (node (node (lf 3288473609) (lf 963869282075574296) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651826838) (lf 981902373625217110) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510330785989) (lf 8781478916191355863048) (lf 121510330785989) (lf 121510330785989)) (lf 3293463)) (node (node (lf 4228112411) (lf 131954817695772) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 1130500273559961622) (lf 1613893) (lf 1613893)) (node (lf 14832853205) (lf 882782499758440460) (lf 14832853205) (lf 14832853205)) (lf 3342673)) (node (node (lf 7046897713) (lf 1117004869854134324) (lf 7046897713) (lf 7046897713)) (node (lf 57729259970569) (lf 1130522265537675312) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870067985174806694) (lf 8781442902787499622436) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 98959536390155))) (node (node (node (lf 319495) (lf 119856096428122) (lf 319495) (lf 319495)) (node (lf 3691421747) (lf 918844282260521032) (lf 3691421747) (lf 3691421747)) (node (lf 13893198023) (lf 7231817306008113594376) (lf 13893198023) (lf 13893198023)) (node (lf 1121531563521802424) (lf 7674737355146901635140) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14228275332) (lf 131953609588760) (lf 14228275332) (lf 14228275332)) (node (lf 1414162721943142426) (lf 131956025933914) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610110881943) (lf 891787499989942280) (lf 122610110881943) (lf 122610110881943)) (lf 3408169)) (node (node (lf 15235113123) (lf 810742498040643628) (lf 15235113123) (lf 15235113123)) (node (lf 125907840344261) (lf 1130512368456482842) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967054545) (lf 7453313350578433622038) (lf 14967054545) (lf 14967054545)) (lf 3473755)) (node (node (lf 96218878664867) (lf 1117019163505508404) (lf 96218878664867) (lf 96218878664867)) (node (lf 972891882211819716) (lf 138001460822078) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1080994217999302828) (lf 7010591501604692099110) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 136350985674796))) (node (node (node (lf 106507) (lf 16644137066) (lf 106507) (lf 106507)) (node (lf 1387139475112869924) (lf 1117012567777820744) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 132505178595533) (lf 6789149491433807593480) (lf 132505178595533) (lf 132505178595533)) (node (lf 778303) (lf 999907975907491910) (lf 778303) (lf 778303))) (node (node (lf 117657878806662) (lf 1035937872303685656) (lf 117657878806662) (lf 117657878806662)) (node (lf 4228341815) (lf 1103483072902791176) (lf 4228341815) (lf 4228341815)) (node (lf 48934106603545) (lf 6789077436038792790028) (lf 48934106603545) (lf 48934106603545)) (lf 3359031)) (node (node (lf 1026915284114751620) (lf 8043699245025388494892) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217785703672605851654) (lf 1130496976098770982) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1035953273856082082) (lf 6272640667264605274138) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3359083)) (node (node (lf 1351104630041640972) (lf 1117004869988352054) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 120410416455883) (lf 1130522267282505802) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507057660081) (lf 909818391173873702) (lf 132507057660081) (lf 132507057660081)) (lf 963870385144250422)))) (node (node (node (node (lf 1204359) (lf 136351925231674) (lf 1204359) (lf 1204359)) (node (lf 3288719403) (lf 8043681238323460374586) (lf 3288719403) (lf 3288719403)) (node (lf 112713566560397) (lf 6789032397843495747592) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056419) (lf 7969885249331675054128) (lf 2056419) (lf 2056419))) (node (node (lf 918828891447050372) (lf 963864884028997656) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101717107957927) (lf 1080981572540874836) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698602707) (lf 7010555456314998652936) (lf 14698602707) (lf 14698602707)) (lf 3195149)) (node (node (lf 85232590957989897410068490) (lf 16106995736) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 1130512367516958732) (lf 5033730115) (lf 5033730115)) (node (lf 1558295504352788506) (lf 7010528436916257636364) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3457353)) (node (node (lf 3288653833) (lf 7896026217641687826484) (lf 3288653833) (lf 3288653833)) (node (lf 40136939708425) (lf 1130517867088445482) (lf 40136939708425) (lf 40136939708425)) (node (lf 108203214782563847118798886) (lf 7969741127546529169444) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3441023))) (node (node (node (lf 9463472261) (lf 131955086680140) (lf 9463472261) (lf 9463472261)) (node (lf 16040452267) (lf 981886980462428218) (lf 16040452267) (lf 16040452267)) (node (lf 6376005711) (lf 7453160220494521352200) (lf 6376005711) (lf 6376005711)) (node (lf 7986798647) (lf 7969903268128231079992) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 98963160465432) (lf 1812127763) (lf 1812127763)) (node (lf 31339772813337) (lf 1080989269256601686) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564368581) (lf 8781505937789120135176) (lf 14564368581) (lf 14564368581)) (lf 3522841)) (node (node (lf 6375858207) (lf 1035945568885194780) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 1130514567211335702) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832804045) (lf 7010456384819777716246) (lf 14832804045) (lf 14832804045)) (lf 3473749)) (node (node (lf 10920940896786848202788) (lf 8043744285419708792884) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 57730333745161) (lf 1130507972423172152) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047258185) (lf 891802893152731172) (lf 7047258185) (lf 7047258185)) (lf 117653515763723))) (node (node (node (lf 1368199) (lf 131956697292900) (lf 1368199) (lf 1368199)) (node (lf 12282405043) (lf 954873079279550536) (lf 12282405043) (lf 12282405043)) (node (lf 16040714439) (lf 6125057697579801018376) (lf 16040714439) (lf 16040714439)) (node (lf 2056379) (lf 7969930296323065118788) (lf 2056379) (lf 2056379))) (node (node (lf 14228553860) (lf 963872580610506776) (lf 14228553860) (lf 14228553860)) (node (lf 9224227824150620029098) (lf 136354743533668) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 118211661586583) (lf 909801898499457032) (lf 118211661586583) (lf 118211661586583)) (lf 3309867)) (node (node (lf 6778363941) (lf 1116992774689177644) (lf 6778363941) (lf 6778363941)) (node (lf 125908377247941) (lf 137999044902938) (lf 125908377247941) (lf 125908377247941)) (node (lf 1810649) (lf 8781478923887937257494) (lf 1810649) (lf 1810649)) (lf 3318163)) (node (node (lf 6862972516324592599178) (lf 7379535399074901999670) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 972891882211819656) (lf 1130517868833275972) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 13503516619794991923246) (lf 7674674288259443916838) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 954862082686615563))) (node (node (node (lf 1155211) (lf 98959536390168) (lf 1155211) (lf 1155211)) (node (lf 12148170917) (lf 1117018065336041544) (lf 12148170917) (lf 12148170917)) (node (lf 14027432137) (lf 7453232278088559411208) (lf 14027432137) (lf 14027432137)) (node (lf 3187075) (lf 972891875701358672) (lf 3187075) (lf 3187075))) (node (node (lf 31337759301641) (lf 954875276826345496) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819325103) (lf 1130512367248523272) (lf 12819325103) (lf 12819325103)) (node (lf 1549287205854838808) (lf 675616916899020812) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3359035)) (node (node (lf 1368103) (lf 1117009267363840044) (lf 1368103) (lf 1368103)) (node (lf 127007083520195) (lf 1130507971215212582) (lf 127007083520195) (lf 127007083520195)) (node (lf 13134550210374361710628) (lf 7453232287984164061210) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3506539)) (node (node (lf 130304007577771) (lf 8043744286519220420662) (lf 130304007577771) (lf 130304007577771)) (node (lf 981897982156300426) (lf 1130522267685158992) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 132507124760752) (lf 1071947978162110502) (lf 132507124760752) (lf 132507124760752)) (lf 100064887128118)))) (node (node (node (node (lf 1335435) (lf 963880277192015883) (lf 1335435) (lf 1335435)) (node (lf 3154468903) (lf 1080973874214535226) (lf 3154468903) (lf 3154468903)) (node (lf 121510062301325) (lf 7674476113383164837896) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859763) (lf 855785091249979448) (lf 1859763) (lf 1859763))) (node (node (lf 1695883) (lf 94565113888792) (lf 1695883) (lf 1695883)) (node (lf 101717107859607) (lf 1117018066141347924) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698569875) (lf 8781442887394336833544) (lf 14698569875) (lf 14698569875)) (lf 3211535)) (node (node (lf 119859250946186) (lf 136350984929308) (lf 119859250946186) (lf 119859250946186)) (node (lf 14161584323) (lf 1130522263121756172) (lf 14161584323) (lf 14161584323)) (node (lf 122610245001371) (lf 765688909446594572) (lf 122610245001371) (lf 122610245001371)) (lf 3293515)) (node (node (lf 7046750217) (lf 837768493851426868) (lf 7046750217) (lf 7046750217)) (node (lf 57730333745223) (lf 1130534359763107882) (lf 57730333745223) (lf 57730333745223)) (node (lf 135805726941383) (lf 7969759141945038684196) (lf 135805726941383) (lf 135805726941383)) (lf 102263909990424))) (node (node (node (lf 1155205) (lf 131955623551060) (lf 1155205) (lf 1155205)) (node (lf 1450033) (lf 1035930175990972474) (lf 1450033) (lf 1450033)) (node (lf 7449731147) (lf 675614717875765256) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 8781587028970692018232) (lf 16712130743) (lf 16712130743))) (node (node (lf 1728659) (lf 900819985864507416) (lf 1728659) (lf 1728659)) (node (lf 136901614297269) (lf 1117019165787209814) (lf 136901614297269) (lf 136901614297269)) (node (lf 52232775721031) (lf 7969876220142187741192) (lf 52232775721031) (lf 52232775721031)) (lf 3391773)) (node (node (lf 11208532131) (lf 136354743484444) (lf 11208532131) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 1130534358420930582) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12913148743045081579550) (lf 6493992586751244533782) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3408215)) (node (node (lf 58826892337187) (lf 1080981570393391156) (lf 58826892337187) (lf 58826892337187)) (node (lf 110514274869385) (lf 138001058168888) (lf 110514274869385) (lf 110514274869385)) (node (lf 1630363545428901930) (lf 6789167522324991524902) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 810742499986800684))) (node (node (node (lf 4899151881) (lf 126453166194790) (lf 4899151881) (lf 4899151881)) (node (lf 12550856883) (lf 8412679177889687191624) (lf 12550856883) (lf 12550856883)) (node (lf 44535523156041) (lf 7305649318299359805448) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007277) (lf 972885278631592004) (lf 2007277) (lf 2007277))) (node (node (lf 30238650343447) (lf 102261695397912) (lf 30238650343447) (lf 30238650343447)) (node (lf 9224227823600260169882) (lf 16644964458) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076798002144061571270) (lf 8191327221019652587528) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3522861)) (node (node (lf 125905692565667) (lf 8412553061706957799468) (lf 125905692565667) (lf 125905692565667)) (node (lf 7822338331541218279556) (lf 1130500274499485732) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6913040483) (lf 7453367393773962166294) (lf 6913040483) (lf 6913040483)) (lf 3424613)) (node (node (lf 837765199679471754) (lf 8486340043499488362550) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 58829979623499) (lf 1130534361507938372) (lf 58829979623499) (lf 58829979623499)) (node (lf 131957436235950) (lf 8781478932684030279718) (lf 131957436235950) (lf 131957436235950)) (lf 131953476034612))) (node (node (node (lf 1155085) (lf 117653515763736) (lf 1155085) (lf 1155085)) (node (lf 12685058213) (lf 136352864485448) (lf 12685058213) (lf 12685058213)) (node (lf 1080978823360118984) (lf 747672311913824264) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 3260675) (lf 1071978764487688286) (lf 3260675) (lf 3260675))) (node (node (lf 1261056277933662230) (lf 136353669611544) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 12819341489) (lf 1130522262853320712) (lf 12819341489) (lf 12819341489)) (node (lf 14564384969) (lf 6789140486433576091660) (lf 14564384969) (lf 14564384969)) (lf 3506491)) (node (node (lf 127005875298467) (lf 1117010366875484204) (lf 127005875298467) (lf 127005875298467)) (node (lf 127007486173379) (lf 1130517866820010022) (lf 127007486173379) (lf 127007486173379)) (node (lf 130307497435301) (lf 6789167515727921758234) (lf 130307497435301) (lf 130307497435301)) (lf 3482023)) (node (node (lf 97318390243469) (lf 1080981570527608886) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921925) (lf 1130525566756962392) (lf 44535388921925) (lf 44535388921925)) (node (lf 811059) (lf 7010591503803715354666) (lf 811059) (lf 811059)) (lf 136351656796214))))))
set_option maxRecDepth 524288 in
private def p34401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10475f4f5580d23d4e1838f4e9ea31e3c35c4f4f8cba196432b820f042601ec11a8f4a9e9b084c7a5c14103bd01a679c8b9f060e2ed403481e5164a01dc0f18f498ca62db2757c3fd0caa3bb420b841117d62f7c5fe8051086a0c541c88f45180e11442a384bd1d5d3d1e3c6870a9e8b10d402881310cef026c34e86770e52118a7a1c78f0d3d3d0632b86551e7f01e408f4f1f8c36183c02a8057055a3c7a3dfc0b901d9194e020809280d3195c7a08069057a3c7c79f82fc80d33d041818bb500d2194c32b816d16da05640c687bf170e3cfc14d82fc9e8301a45e08f4102da2db40d48c089e832f04034865d0c36181c140804502de04fc5c3819b1d7e2c1279fc239045e2e1c5da8197031a2c145b68f3d8076018a79dc7950f013ce632b8f1780f63c5a79bc41107ed3cd62a98bfc9d9f01f47674f338d021b32798c03700c51dc63c887709e5f0a740764f2d8cae19547964f17846a076a0bac553180d05b60b6801102e901a60348f1f1e2d3cb606081229e5700fc0494f298caa110421e8f2797d63bb45fa4f1f8cae028417e4f179e3e08e41178b87176a065c78b8b049e3f01a432b82fc9e2f3c5c03143cb80ae08e41e4c13f030501a632c86170c0e3c7c1e48b0500a63c5c03483cb0b010f261e4860f0c0e3024326829b033e2e1a792c057047204fc0c24f178cb2185c303803b007a161a1e4c6170c0e19642c18581009230243078f1712da3c941e485b5160a263c0d985a705362f02792c96d18122ff41da8eb116093c5e3e88655130a26441a783451e2d3c7e32c86170c1e181c6018f1f0b0616043258c09009225b41d883b717fa0f245824f238026009c0b54f21807a0f2278fc6590caa185c30786070b02192c1a78345132226143e88f1792e60fe41ef8bf49e0f196c30c860706a212ea4c3c6570caa01e4091498188aa151a4aac4550ab9194e4c689550ca619544c086190c1e181c29c853b12f21404327829d09c5194e3298c0692ab195c17e895504722e1c7838179130d3c1e30b860f0b4d1bd6314834d0a6e12ea343c6870de9257e4af86f69e0718a427e864e9df705240a5862299431894284864a9317043409246e58f221b92263c63506d6131a4bac63f0c4a0b0432749719daa00a2377c7950ddd257e3ca86e2923b121425347c981c20a4a3c1c7830c051e4e37882928ca71e4c32987c90176046a3e3c6c10e6b1e2c39a47938f263c1c2a9898b0f8e1f242a18efa8f27194c3e480bb02391d2e3a587950d791ad6312864c8d13328464282c918951a1634286b48ca7263431286531e0625e2329c98b0f261f1c3e486531302150c78485530bed194e29c8489123a194c4af810d0a2a1d2c34486bd0249194e3c984bd0a1e1f2417086530a8e029478946538912143c25e898d0c4a262c3e387c90a72151c23a8f170ca63ad476584eb0a0e25a44b889749e3b01140b74f17860617da4c4c47b0be11d463a887590dfd25c62e2897113120ccc1ef84a50a263c563988f018f2a1d2a77dcf090bed2536312864a8f273c0477d895f1316263422c85d10f8e1f2429c80a7047a08c42ed8311130e0b0c317879312993c0677d895f131a0b9c4a686610ba214e478a89790c7a140432782c11e021e4a78ac2e7129a174429c863113163c544c387931d6613ac283850b12ea25a4241836b1e2e3c6e2638f198e621cf63ca873c8f2709441608f1912aa1b8c17786890f2619ca78cc2b304d93c5e2758507094e25d278ac63b0cca1984325864d0a9e0c242fc4f138cae0b6416d826503b13bee78986570f920b8416c82db04ca3bea789c4590f8e1f247884f0788b21f1c3e48f071e2308f40534f0f9dfe188a786c26d1e171b04373c78b0dcd3c1e4c687c70f923c1a784c247014d3c1e31282e10cae11642a8864b014e185411b82d69e0b122428a4f038c7a14043254f018c66255277fc023004a15ba77ec14f1df708dc0ec4ef981c2132233ac23303b11236242848d067a0024384878d0ce93bde31385810cc612ea77ac4ed1de7120c2524ef1801e00941af4eef85b23b9403d8141046a0762753c3231d4d3bb603e844f06460fea775c0b901993ba67748cd90736332a774cee119ba0e7c6644ee7819a008c0b842dd8cae0b9416e4ee58cae0b72771c2e90cd13b861d88399199d3b7e02c83870c820e1276ec7111db71dec3564ed985c609641404ed7813e028c0144ed58286051431144e18c82138402c844f070d3b4e02c844f07093b4603e8b011d9f11441fd4ecd84fa0332765c5f10bf23b261188ec788b2029a762c53508553b0e308861d09c5194631d86509d8310cc2334ebf80a6018a75ec0530796019275dc5531d413ae605c80ce9d6f14d42174eb58a16194a759c6250ca53ac602980669d5f0db4756c4630e163aae3c687289d5308c42f24ea780fa113c1f944e789ce184c2704ea58ab219a2751c54b0cd13a8657c851116013a7e2a686689d3b138c27086411d353a6603e831d1d313a6e224805907760c6c1c343c980a60f240324e99881a111c1f94e9788920f0c1c24e958932126c310860b05023a4e0b4816100513a4611b81da9d1f0f7c2df475d8f221d72746c6190c161734745c5350cd1145e1ef85169d1311c40534e87818e0472742c61d0c2616ac2d2823b03053a0e249849500513a060a382330315) (ReplayFast.packedGroup 6 0x406e2dc8bf09f5719547d5501984522e7a80bc39706dd3ca62c58184888b11147945015833e2f3a809cba3051a2cba7a1c00901363d0c33c46a58d4a071c36bc7570dad3d2e32b8b5f171201ec7a550118462179a806d00d16b13ffe0a08ffea01f1c3c1b6500d85922e7a805c7050e2907d603b865703ea076a804cf8f0135401e04d8eab88d23aac34e5005846217c2801cb8905922e8a800c07b1fc53ffe32b807b03e607727fec045027e05aa7fdc05501d93fe634786989fef0b240e343c980ae0f227fac073038d3fce2ec86170c1e19642d284490be13fc67a08fde9fdf197432c8657042608447f6c22b03bd3f8e32b8fe28df31e4437c4fdf9fbe3f647ee8ae51fda0c0c7f44fed901e186c3078fed061e0aaa7f6cfe5101e0a7c7f44feb8e0a1a6a7f4cb4903662d5a7f3c07703fe194a7f2cb43033e2d5a7f1c1470466077a7f0cb43032e2d1a7edcb3b0ce22cfa7e7c22d030506de0db8fc18dd21b463bf86d0901f195432b8f3f101e3f045178b271f9e3f6c7efcae51fbb014c7bd4fdb81ee2d241878fd9968e06c45ab4fcf85de2332517c0550f7d203e32b880f145e3f3c3df8b269faf17b42f14fcf8cae204408fc655023d0f2611683c8945f195c4f088df01c228bc4088655023e3f0432b89e1051a0a1c06c880f0c1e18645a48b43061e3f3c11d81890b423efc2744fc19faa0c1432b830705fa08e47a08fc1168d3f567a08b4a8e671e443994fd384a209b27e8c25105993f3e5ac86590cae19c45aa85530bea29127e6c47b0be93f2e128826a9f932f1c21f8bd0824302ec0904fc784a60bbc1664fc5968a16e45a84fbd847e3ef40718fc5047e3ef407183051f8d3ef61828fbd1f8a3f1e5ba818d032e2d847e18af09f8b06540d081ad16b62ba47e1c03b1d7d3f065a1819516913a867508ae49f7b195c11e82fd060a08fc32c82a31f7a177c2f3844d0bf13ef62d0823f1f7e3ef430c860f09d2181c3268655130a14ec4bf4fbf8cb2154c22c8fb69f7b2ef40d78c049f7711340534f69842e08645b746e1809a2e6c5c986e1026a3da27d5c441087a3eaa7dcc657053a0bf27dbc5f90bc53cbe02a8f2e9ef33de42f34fa184fa05aa5aecb5d1f422c3a7dac655172a3bb45c94fb38caa0fdc7d183fd005a02327d8c13d0b2605ea7d7c18d032e2b9a5aec1e903ca2d72347c7890d1d3eb632a8af91dda2bda7d5cb7d1dda2dea7d4c439088a2dfc2a98b829f4f013404d8f7701d11bde3ca86f69edf02bc0558f6f1e6e2b827d2c4c515753e8e32a807d1dda0fdc58b841117c53e860f18b0a9f3f195c30d860f060a0ab417e4f9d96fa164c5f04f9b8f1e1a5a7ccc65516862d442c98eed169d3e5e5f18f7517f13e5658b8f7516413e4e2ba8f3b8c063cec3ad4f918f1e1b4a7bac4551ee93e3e34e878d0d293e3602180969f1701dc01b80929287195c32a8acb148204344a14f37888e3cda7c4c43f08862f82341c71501361a0c353467d8cfa3e1e350809a9f0b026c1b786a11f071e243874f81809e01445bd4f7f8272077a79bc0770caa3cda7bec319098a0dca7bac6551ec93db601181de9ecf0a241828ba09ecb136c2a34f558caa10fc2218f2d97563bb45d44b2380f23cb2589ceed17cd038e7aa8f4f1e72015c18280e317122e340d68f7b15d51b8605a80b7130e2d12071c0e300d23d541828f4f1e7208e432b82fd05461b8458981af16450906059843904811b863708b3100ae3dd40d08f3d16511b8602b8f67025a3db40d686e08d031a0421c8afa8dc3079403986e1014e003403e87cd0b723d92370c12d009a10c47bd86e108921a027b6c04d0156079411180731eda029c7bcc43104813db603e87cd0b722eea7b3cf671e822d227b3c0571e8206b47b68ae5168200ec7bc40e380d23d54182823900ae195c58882fd05060a8c7b38b2f009a2e8411180730aa62eb405684391e822d1c7b180b701361a8433e86ab01c603ec2a88bae9ecf2cbc5d0822300e62ec42228f671e822d1a7b3c135009a02dc7b386ab0cfa1a8404d80a915da3dee01c80629ecf04d402680e901c6131426080f717522ebc57683c51ec300e47584f558472015c7b0813f1ece3d527bbc6ab0f121a8275dcebb15e206bc5814f5584723d8409f804100ee3d5402b80690cae0bf405382a31e823cac0f08f71030a3ddc7bd8ba10c2e183c2d28bb306f606cc0338aec9ef710c402b86170c1e1694224837b00ce3dd402686809d7706b40d88bbe8dc3013421886550c32183c57b8aeb0d02111c2258ebb15f213a458085b9098a2aba340c21d1ede090604d86a504821a043704f7996922d1c0d6806315c93dde7b180631eea04b45a481ad15c93dd659881ad15c53dce096813116753dc6038807316893dbe05980af15f53d8e5a3812d165d3cae03b8f2a8d531e343544f618472195c17e829b1ec600dc7b04f6d969206845a34f6b80ae018a7b4c4c501d13d9e14d81828d771dec35d4f6580c62be27b1c23900ae195c17e829b00c63d867b08b5f16c206b45734f619ec22bb40d38ba09ec3068c0d08af09eaf082c0494f558cae3d82034c65d0cb2195c0348f5500ee3d5c7ae8239060e082c7b0c14703bd3d7e1dd83609ebb3d5c5b68f55170e06445828f5b806e3afa7acc23905593d5e7aa806903fe2ed47ab8b05060a06b45e04f579eaa)) (q (ReplayFast.packedGroup 6 0x2ef485690b6977b04448568bbd089a04442f185ed215f2ec40d88c04977b04445de90ad846208ec8644bbd82222fe432b8bbd206e2e6c856812f1ee642bc5e650c9976242fe0cb8b82a15b179c2c5811117e242fc5e690c9215a3e36219804b06323e3285fc5e70b1610cc05880710096088404d869f0d421e3c3c486b90da61c3c82390ab215b2f9c80e8b83033e3012855c04b1f1b0e741b74bbd82222fc45fc8657013e115c5f390bf179a0bf45b58b9b177a3dcc7dc90ac977b0e740888bf101622ef4038804b215610cc7c650c997e210cc058807100961c3c3c486a1013642ae10b90aaa17f044422b8be7073a027c21980b1177a01c4025812f16d62e6c1108f8d81361a7434f878d0f1e1ca4369846507fa0f7c1ff840103962f7459081e11f192dae32b8fe316d542e60d88bce822342e4088823b04620854052809d0a2204c40388655217e3bb41fb8f37081a0fec18990c708f617742c590b5218b012c220867d2189431e05780a916214316025870f06de0e5c5bc81971749430e5c490c1832e2dba85fc23b0462426a85cc111047608c410a80a5013a144432a909b1dda0fdc1fe90b9217b2dfc85dc197175942e684890b596f642860cb8ba8a1372eac84cc19716f904462888111089a178c2f690991e8b195485d41118caa3d1485d8f450bc604442888bc7060e19642fc4f4582223d14288813100e2195c218845708a62f845e390a117da0bf483780b1050602dc2628fa7042e426a088c5110caa044422690bb211f11342f185ed2131414e0d88b9ca06f195c03d8f2983be006485241118caa04443e2c07d216904467a282210f8a14440988bbd00e2012c8378bed016e02c421b809b0d3a1a7c350878d0f1e1e2439486b90da61c3c36481111e52179c2c590a917c240745be828d027a05ea794cbed086e02c404f80a308ae2f841ce8f2920a6071a7a2c5110caa3d1481b807d08a6006c1fd47c58a222ef432e86590cae0154847844d0bc617b485290a7172a2eac05380771636083c0f287c4a14f01f405350a580f6029a847c055177a40dc11090a50a2204c4038804b17da02c421b809b0d3a1e34394908f21522f8480e90a6a15310dc0589038a11f01c42888bed016204c4025843701361a843c4870f0d3e1e3c36986b90d3a1e343948055013e115c5f0839d1e52071c8298111016a00141b6908d897a03ba794c04b0272001c09e836f1e522df2829c65b0cb2078482980930132010c212505397da10dc58d808908c540de2888f45213a423c7da4f458cae2e5403d8fe321192ef67a290a9179a0c1c1828bb1035a2ef27a2c10d021e01c402590531e8a117485c8215046208f411b903f171e40dc5d180a9005a0794804808aa17701f48595099975606c45f94f45a0a601c432d86550cb2426403e845307ee0fec1fe831d085e01fc85c8215047a40fc7a29068a173426485bc07d0caa42d622990b387f6006c05350b183c63ef284cd0530a222f1c1838305175606b45dd50538a22195432b82c92132006400a801b0142028c0ef9052a15f3ee417e90ad977a0a8c0cd8b82a1570c1c5d850a98cae0b245cd807b1fc608dc5b5c1df170605040c88b6aa14f2fcc0cf8b7ca14b01f422980a6a147015405350a18cae2f1c11e8fb905fa2eec151819b16f9426e1838baaa133144432b82c92132419c03d8fe3046e077c0a0909d2135427e22480a6a13b195c03d823703be009c32a845307f5426e8458b7ca1330b24288810d021e01c4025865506d21104847845d089a42545ca907f00fa0fdc054802d014e0ff404682152011423e2888655212e01f422983f707fa423c84880a7046e2e5a84bc657172a01ec7f182372119425622686170c1e01ec7f18237212716ac2f3509180e23d16058839d1e89423e10a80a6a11b077c5be8141211706445b350898bc640745d485ed17c5421e5c78b9b210b19c45cf508396423cdc5fc5081964a3cdc5fe503f979a2f2458a8511207d41fe5cd8b0f172e144479b8b94a0fb1314516507b971217b45cb50798cd62f3283bc2c9022d41d65998b3720e7411c82a501b8ce2406a838c6a7013541be59d8511166d41b659f843f166d41968008b93203a4192835d06b0442088c5e2901d17a141ae8008b8f1726407480c50659f6a10fc5cf503ba0324192793c6551e4d2fa62f1901d0bda2fa481d8be2a0d319545e28bcd1dda14445e350679f6a14445cd5065971e088c5e84fdb9ee2419408b80b71fb5419680682c920c719c45cd506187fa0fda82fc3fd08c54176025809b0d461dec38186a10f121c3c1cb831506de0bce2c5818905060bca82dc011030941667f88fc516b1415e58d8b250a2241562dc83eaa033088480c505387f62e52828c221200d413e1b8904d8e161e34825c72908d14126347872ca08f08841648005000e045c1f181cca08b3bb45f85043898a3e9a7c4cf8917d610ec5fa50418d3a026a81fcf37178d40f680f821b171d40ee1da8468a0730e7423450378caa10f42208bc7206b3bb45e25033a066089c1148b76a0672e1c1128bd096272c4c5f850318ce22e3a80bc593202d40be2dc8a3696c32e347ff8b60a05b16e45c7502b8b1e2f3a814c13d059207840e35027832e40960cf8bb29d9b011476650238b16179a810cb9f1ffe2db280fc221042e2e8a80ec5a10bcd) (q (ReplayFast.packedGroup 6 0x42847ba84cd032e039e0259013175e2cbc07c80e6a1c7154c5f150e180f6195c0ef80191616428286fc229025e0f7684d80710096026c35087890e1e195418c83dd16e242ec0528547097a0db41d0839d21bb2e042a78b7ea17701ec32b81df02823abe0d18b5a87bb0c64025809b0d421e2438786550b263e341b984bd0a8e112c85d408b80f601c4025809b0222195c1158fff03ea076c0ef81e1003204e40458b0b07ba2f82585c455014d0f7634f878f0cf21a743c6869500e2012c5b28b17005e0f72045c0710096026c34f878f0cf21a743c68695161600bc0c88b7d161a0c640454b0b8d3e1e3c33c869d0f1a1a54038804b16ce2c2c18c802d01173abc04550db845201c4097804b01361a843c4870f0caa2e545b790dd17263dd422a90db1659437602586550632164c1b98f8d097a2e5c2258546a1ab04448338b9f00f63f8c5c3902121a9436e2a380b7051a12f47d350d987420e74866cc030a9e2ff2810cb9f00f63f8c5c381912041419e0978071009611648669001047640742f18b932196419c5ce870b0e1e0e8c3c687890e521a84234809b043641ea866c459207e40dc86150cba15e2f845c98433212a2f8a857c369087610d45ca909517d942b610d822516e1420e32a84590a8e12f409780711eea40dc5b78bdd165940de11b9036a0cf195422c8547097a012c84b831906e60db42c583a1073a179c11b9061972e153c5cc503f8caa11642a384bd025e01c430b860f047e08c42f185e70b5601647ba80a700f62e545b7907b165a08942198bdd816e0a347d3467d97ba01c409782c90cf92f7605480b1210519f633e90ae9017196432b845d0bea174c522467d8caa3bb45ee8c0717ce110c111804b01361a743c686a10f121c3c364880b00ae1a7c3c786d30e5208b47a28bf90cfa42ac2c581850272174c0e6467d80fa195433e480b980e088c5f384430096185c3078657170616bc09e859302f6202c1b88283051a12f40798b3a97bb19547768be7072e0e745ee8e9917f13ee62d784678b2628fa0fac22b03e904460888467207e2f347dc90cb17053ee623383071f7140fe08884670cda301a7dcc19717610f76867808b07ba3abe085800888cf044485684671f72419c75780a90162432c81f4eaf88ce04448568fb920ce2f44111807d088a04c4038804b0caa026c34e86a10f1a1e2434a87290e1e43340718ba320d23abc5e49061207d405e0f29016a19b04442228467215a3ee48338bd1045a3d14038813104464334868c3071791433632a8eed210a43160259091813641fe34e878d0e5240e2833c13100e2419c11690dd20ce08b4338907ea0bf417c1fc507f888a0884025809b0d421e24387869d0f1a1ca434a86551dda2fac5da8eaf00fa19548408bfd20c307942239017a0c2433a7dcd0ad02223ee483f9017015e02a4058903f045e436a80bc111215a3ee483f8bd100fa195405283fb063a0c4c10a8eed088a04c4038804b01361a843c4870f202e08bc85a90c50b262dc418281ad16e9405e0888bd1009641a45bb9017178541fe03e8655014a0fec18e8313042a3bb4222813100e2012c83f809b015202c43389080a0ff19c435087890e1e11140258beb17be0e5c29d836c9f7342b483f8fb9015e02a4058903f060e436a7dcc467022241fc5e882230caa42b4776807d088a04c4038804b01361a843c486c9219a42d48688fb921214346222807102622f44111804b01361a743c6872921514336088844500e204c4233907f17a2088c025809b0d421e24364870f0d3a1e343948655215a3bb47a290cd0caa3bb47579084a19b42445f150b3860e2dda848c2230096195c5bf8bc9027a164c17e828302f542161838bc4a0ff04448568467026201c4833c67120cd3d162238f44a0cf419c05480b12101419e11084450096026c34e86a10f1a1e24394870f0caa3bb45f5807d088a3abc5fe8fb9888e42ca757c04b073a01f432a853b17230db433ec46306260ff41fc446782222e44233900121962e3a233cb910cfa119c11a822b12872ddc0cb8ba288cf19f40888b9117a242b4868846720660874113830716e1119e32a807d0cae077c01383f907fa0fec223814103b607843078eed0c2e16bc222813100e2012c32c809b0d3a1e3434a8729219e43340fa85f51286119c5bf859317c52506086894097a301a45e8467d972219548568eed02221114098807100962e7c5b78b8f044e3ee4868867d1d5d3ee65c88b8f045e430a757c6ab0cae0bf414186e103362cb47dc8b8c972342b403e8111088a04c4038804b0cba195432c8eaf014a08541fb83fb07fa009c0098313063a4214800822d20ce2e445c4909100620e5c057907f013601fc34e820f0f1a1a54384808f067e2d742b8816ea10b3abc842822b21b1437605780b121b7431c79b8baca1b3044433890d7970e43560cb8bb4a10b04448424eafa15a04448688eaf21a7400484250d180fa195c05780a9016241fc0ef8019014e111c5d681f516393abe08882ed206642b4222813100e2012c04d869d0f1a1a543388eaea19f00b404750cd961a06445854eaf80fa01c432a8657173e076c0ef81e1004e05041fc8b6d07fa3abc017808f164942b6288811117ea42b45de8bc721970c1c07150ad96fa19c45e3819b032e2eec1818baa977b19c45fa41118222) (ReplayFast.packedGroup 6 0x17c45224a25886201c4085811108b22f44045822300960f7608790908117044422c810b01160f7480080e3171d0f7608884590896196404585f502162f4422884550862185c30785af21860f74087880b0d2f195c52043dd87ba089e10e822716e1022e085808b20024202045c10b022211645e8845108aa112c052809f0c2e183c2d7808b144a1a5c879810b060e2c5234bc65b0cb201fc200842b0d2d289632b8b951f3a076c1248a408d2f195c51385d31449022e085843100e2043c08686970396022c879c1f521030c1c5c7408b8216044422c8bd108a210c4587808b16191a5e085811108b22f442288431172a2df4045c2270115072e0168401011a1a5c3c7872b2025042e088810b015e02a405890eb21c20b2487980770396073446f8fa30aa6073417685390c36183c32b8be317da3e5c8748b7f00b20ac414690ef13c216e45fe41cd889611545f141cb8222042c05480b121e601dc05790eb21c20b2402d86550c2e183c32b8369039a237c7dc81cb210216bc79b83f716fe105c2a8859316f20f4450d48df80ae237a879c5531639072e1b48fb90aa62fb45fe85b9039543ae2a98baca1c3154c86ccb1d03ea2e5a80ecb9f03ea2c927dcc6170c1e43aa0e6c10b0162044433690d483970da430b860f0cae3ee45bf410b822219540e583db1dda114408581cd203a2f5c87190bd8cb2117421c8f27214308ec7db501d80fa1954088845107f63bb400d8b7b203a43bc850501d8caa3bb41ed8f270872438a0e6c10b0222072c2218435039a3ecc11d90b69f6701f432a845107f6006c8778bdb8aa642f25bcc3a1072e2f6a0e6cf350221042e32a8111039611442a384bd00fa0fec18e831307ee0ff47768b79044204bc038804b01361a74350878d0f121a54394870f0d5607345e9803102162e045eb8ba917de3e8c0f2808e97df0ea42314bd780fa19541fd801b11bf08b4053410b839601f432a811108a20fec18e8eed07ee0ff41898547097a2de41108071025e012c04d869d0f1a1ca435087890e1e07345e980310d3e1e3c33c8695027a2f740048b350216133c7d98be50766118a0e6c04b20260db41d0839717b6153c5eb41cb96f20b24097811100e2012c32a81cb0862151c25e90d911be2f8402c8f75099a2cdc5f780b701f20394356877b0daa07345fb8bf5087243825fbc23b2039073659b843104420bb430d860f0cae2df4158813d051a07343f385d5032e2fd48778baa91bf04445bc81cb21b20b2421983e10caa10c42a385390cae438c266855311be43a407c8bf6a1e311ec2fc50ef8c2e183c11885e7161616aa86cc43b086a43820e5c66d03962de41108071025e012c04d86a10f121aac34e878d0e52044432a905b0a8e12f460190e5170243645ee8be11eea2cda872c23b17d23efa601c65520b6151c25e804b17d6439426680b701ca03e46014be9845a2fa286cc6550222416c2a384bd16f20884038812f0096026c35087890d561a7c3c786d305922e0409e81cd07be2f7487290d9204d43b62a990e99f2e2ce286cc23121b143965f58f75167d2f76097807117b9436682d804b01361a743c6872905da186c30786571d82423c5f580591eea2c2c1588b3f051a1f9a847c5e30bda067c5fd505b88aa11645f5503987420e745f7854f17d930060259006839719b40888659207230040e58bf508b208ec2f1908f0bf1072e5bc822100e204bc025809b0d421e24387869f0f1e1b4c35c81110caa411c0e580a50476151c25e90d906d9300681c909b16f20884038812f0096026c35087890e1e1a7c3c786d30d721a743c687290592044432a904721ca43542a384bd06da0e8c1d0905b0a9e300282dc55117ed40e65bc822100e204bc025809b0d3a1e3439490e9045a072c5fa908f20722fb20e5c05716f20884038812f0096026c35087890e1e1a7c3c786d30d721a743c687290592044432a8657208e43341ce8f8d20260db42c583fd07be100425e905b1022072c2a381e108b2025c59250e986d2044430b860f21d22fd422c90eb8462424a874cb79044201c4097804b01361a843c4870f0d3e1e3c36986b90d3a1e3439482c90222195482390e521aa43342a38231097a2ff41b6854f21cf0e8460150e5809619541ce901306da0f7c25e81cd0a8e04f422c8b86a19b012c32a90d50a8e12f41b683730742162c2f390cca1ab112c22c8bfca0270e742314b79825e044403886550cae404c03e8eed08a20fec0138b7920c23f8c84e81df045642d422190d6a0c30f6c7da84350aa62e5a5bcc65508a2151c25e807d07f60c7418980271dda0bb4025865720c23f8c84e81df206608ac04d86a10f121c3c86b90b500960db41b983970b262de2830c65508a201f41fd831307b6012c7da90610e1e1e24350809b042a42dc80c5013822243548098439087e43862a98beca0274354114812f022201c4025865501361a74350878d0f121ca438786ab202640045ca90df17263dd422a8b2d0a8e02dc25e84cd01ca03e45cc50dfa0020c6486f9061809619542a384bd06da0e841ce9060a1bf112c81c8b96a0274354114812f0222436c04590df022204bc11480710096026c35087890d56404c5c0c04b0caa2dec7ba84551656151c05b84bd099a039407c8b80a02708a4025809b0d421e2435582ed0caa43840528547097a)))) (q (q (ReplayFast.packedGroup 6 0x1c3c34f878f0d72022c32a865716c20b2408b8a35016a001405b859306da423459f4b6180e204bc025809b0d421e24387902121b6164c7ff8f8d2115087610e8b6b16c240545bb4b6b8caa10dc2198b1296c32dac10e8feb20662f6c7b18071025e012c04d86551dda1a7c3c78719011601c45b08bd303362f0482a8f6697830c3c5e04bd38caa3bb434f878f0e32022c0388bd32041414611590a49fd704bc038804b1f7208c402c90a51fd604bc04580710caa195c1128c01076a2e74814c2c91012029a7f5cb85076a41445b74b6b843a2dac5e68bc508ae3f6e3358bd09f6f41541f28b8f080207d458a4f678ce22fc25e9c67117e22e6c1f281f508022c825b5c21d0096022c5e9843100e204bc819809b17b62dac7b14eab8d3e1e3c36986b9025e01c47939021208e3aaa7b1cb830ce22e1a5b5c6551dda1a7c3c7871916c23aac3388431014a027c045807116d53aae34f878f0e3210c404f808b00e23c9c1f283fd07fe10045ef8b25008602525b5cb6b17e241545cd4b618d3e1e3c35c812f011601c4002811703360644164830f16c12f6e5f3867117d52f4e0978431014a027c038865708a6115c5f08b7b044a026c34e869f0f1a1e3c34a86b90da61c6459e83e50002411c5b2cb9303ea076c58b81e1011d2cf6112809f00e20ff41ff840117a62c5c0fa8043172640a404b4715825e01c48238b9303223ffc5b2421d80e2012c1b48435073a08747dc90330e2a2f3409890068e2b0da410e8fb920660e7421a808b00e204140258655025e026c34f86a10f1e1e2435c870f0d2e12f438a807d07f6006c01280a7045603bc7ed47158d421e24387869f0f1e1c641b48435011601c438a90ab167a3e742c983e5177b41542008b9196de07d45864b3d8d421e2438784350e2a42ac5c38b298b22302238ac319177a2fc234bc36906da0dc4189831921e63e745fa421d873a10d4038804b043a2f345bb81310d2e40cc8034697886a022c038804b08a62f1c18c86971f1a16445e746978e1a1c3c3c787890e321a841f2809b0802087c111cb1503ea2e3a10ec39d086a0da422e8071009604bc10e903308b6026c34e878d0e52088c25e86970146027c32a80ef004a417a34bc071025e012c04d869f0f1e1ae4052809f011604147ed8b6b1ffe131459481911655088e35087890e1e1a743c68729013e0e7421a804b0caa2e4210ec12f014a028c04f843500e2012c32b821d097a088c04d8221044a2e0c5b784c503be2cac01180ee84470e7421a8eaa843b114c09780a5013e0e7421a80710096195c10e809b0442089484b8b6f063207d40ed836d161a078438a84011fd6433a10ec04b0d3e1a843c787890d721c3c085836c822304442c88b83098a2caa088cc05098a2cf2085c12f011601c40028319022e0b2484b408b8222042c04580af01621a9c18390ea811704440458223043a08e47df80e28117022c0888bdb0447022c088810b21a10876088810b0d4e022e111808b02161a5c7b18bd108723d9c0718ba3043a3eda7b3c697045a0c1c085808b04461a5c7b18bd1087241ac7db4f6388ba196411d8bf70bc62f1418385f88d2f088c32a81110116151c25e810b0d2e2f4421c9093060e089c85a8f751ec63d9c096819716553d9e21c80710096026c35087890d56065c5c04f6380e204145b88f63165e02dc7b38fa6a12740cc7dbc223022219540458547097a042c038804b1eef2f147ba84cd16662f2c05b812d01f2026c7bb80e48d2f0444085808b07ba117434b8a258cb2250e11e8fb68d2f042c4a143dd88ba19542a3865b0cb23ee411880591dda2c2c2f3807706fa0c1c58a842b179e2f1c20083b51031088e088810b144a088c1ee869701c61a9a34bc11104763efa1eec223144a022c085811100e2012c1ee8bd1088642cc113870f0f121a8404d810f0aa6183c1b486170b5e19645bf85f50b261a5a405c313063243cc5f643dd84460da4045810b02220f7411e86a78aa62f221eec6170c1e424a111ca250caa04440458547097a042c038804b086a0e741ee9001210a2f440718b8f044611a4396872f0f121c1438786a706e2026c087880aa10b08ec87a43dd873a10d451286550222022c2a384bd021601c4025909b17a2089c1ee880b2109426e1ce804b21ea08f44a14a258222042c51290d0944f0a8c17e4a25a136022c5eb810b144e012c04581110caa151c25e839d086a289287ac4350bce413e2c5904ea137042c088909b21a3154c86850b388860da432a8547097a012c8598313063243cc7ce903906e143ce32a90dd80fa0fea78fcf1f014d42ce22186550a8e12f4025836d06e60e842c990dca137042c1b4808b1f722f4484d85932165426e025808b022219542a384bd02160da47dc8bd1073a4216221904e944b0c64826836c8117042c088845508b2022c5e28a251752038c840c19716f52896085811108aa4214045c10b02221164225808b179228945d680e31483065c5bf4a258216044422590d10117042c088845917a21144225843100e2012c32c8657073a022c1118a250bea29040718bc70b72291408790069483044422c844b0cb228942fa810b17a2022c1118451086201c40258657213616e483f809b021e2912512c10b022211445128a27860e2f1a512ca250216044422c8bd10116112c32c86570b72) (ReplayFast.packedGroup 6 0x72e226866f179103d6000822d00ae022c03886550cae03d4122812f025a0c1c1ee8b33014e151c26d807700fa20245e28b15178e041c0e54245860e03d4000822d00ae022c038804b0caa0914835809b0d3a1a843c687890e521aac4198b3d17862f445e68bc51dda2c2c5e9c84d178d2f0e116900100ae022c32a865716f2151c6018bd716f60b2451b88090b722c2c5f04b7b897a012c5c984db099a2cb45cc80b701f203925bcc6550cae2f9c5cd8c071dda0b248178bf0967b2fdc8728be6906701c402580f5000208b4122906b01361a743c68729167a20cc7ed4b3d81ea2fa400049838d421e24387869f0f1e1c6435c80012002022c038804b0caa19f42a384bd17ae0db422d800520ed19f60458071180e2e6c33e82f317e124ee1ce804b0caa151c25e9084906703d4000822d2002015c04581050caa195c05388090ce24032381c401106503d618380f485e70c6482a40f581ea0bcc09783dd08aa2f12179c0f513060bcc5e28bd108aa41e2179c0012002260c81d80710096026c07a845d0116195432c86571d5619c417982c90be228e2179cb9b08aa2e4a07ac9830002400404586550cae03d409783dd171e2f442288bc70b7228dc083893a81eb000480089832076022c038804b013603d434f878f0e320bcc5e68bd108a22f1c18c8fb685e700048008983207601c4025809b0d461dec38186a10f121c3c34f878f0d7203d411680570116285c1648117000a0bcc8554a17a0022e6c228845b8d421e24387869d0f1a1ca480090df172903d61ce8983013e00041168057011601c4025809b0d421e24387845b17a2285c07a8bb7167a162c0c2813f034e2d8a59ec04b01361a843c4870f00ae42ac0d38313062a2d8c5e1813f009202e40144a178a720da432a860f0c3213a459984c5155e174c1b8445b80e2012c04d869f0f1e1ae422e83690a72116c1ce809f000208b402b808b0caa195c59e82c920ba285c08b867117be02d418e83f9008e0d340674b3da1a6000207ac22d00ae0a7c7e781890046162c07a84bd06e1260e22c845707ba091434bcbc50cde2f9a1eec12f02622f32122c071009641fc04d830f048a08845db822103662f3a122c00120020c3c5c681b31739042e35087890e1e1a7c3c786b91f1a42ac0858bc680030c1c045865500020f745e4869708621b247e4824520691a5e00083dd0d2e1a9c5e6469780020f745e481310d2e1b247ed484d8caa01ec816884e848b2f445bb86550c2e183c32b83690b2616bc425884d159228d4053822b15962e3c12281c113051b261188fd68d2f00041ee8bc916ee01c40258447089211345e38bc520662f4418c859301361a843c4870f06de0e8c5e743dd8002022c32a861b0c1e0f742188697167a1b248718eed1eea0ac48368f351f520a342ea8a048d931954218808b020a195c1b484431f122ff403e83f71e8a3a642a7847704562de48068a168d2f195434b8445180e110c21f904517b51a5e21886551f7208c42f18eed0bda2fe421e8bec87bb04bc000808b00e2012c1ee86c9167a40cc04d86a10f121c3c355869721662e041ee80010d9204bc038804b01162cf4819809b0d421e2438786ab0d2e42cc32a8547097a14e45ee90ec8d2f19542a384bd00962ff4601854f21ce1a5a364c08b0caa185c3078657013e0294225845508b2114486a81cd16fe2fb42d78593159216e486d8acb0492076a1eec00107ba1b247b1800107ba1b24819808b0caa195c5bd83691dda2f4c5f282c9203628da5f2c05917812f4e09780710096026c34f878f0e321b4c35c808b0caa195c8108f27059204f482383e5101204540e383fd0112078404c8b2496f7022c32a86170c1e195c2d78bdb16f6164c4258a3505922f06338905117351b2611885e30bda423c5bf43dd80020f7481986c917b611245decbf90ce22ff2364c6170c1e0da42d78f63025e01c4025809b0d421e2436480a5013e022c32a865716f6164c51a82c905de19c45cd8f7f02f52dee3378c0687bb04bc00080710096114c226845717da2dfc5f18319044a026c35087890e1e08741b783a317f508762c88bfa800308740008b7b086210d421c843307ba3c9a5bdc00116ee0874038804b0caa2dec2a383dd097a40cc7bb839d209a2d825bdc08b00e2115422c8451178a2f445e3859306323e347db8b658e1a1c563c78718800308740458001086210d421c8433167a3c9a000c12f043a022c038804b0caa00042a384bd167a40cc04d869f0d421e3c3c486b90da61c6438786ab16c21c546018b8100b23bb47ba8bdd20ea414486d47158caa151c25e808b167a01c4097804b01361a843c4870f16c21a7c3c787190da61ae434e878d0e522dec5f58bdd166a133c5f283b308c60ff438a8be1162f01f41fb4715811601c438a840120aa2c5c0fa8b9296c3012c1ce8696967b195432b8fb9046201647768b0b207e0b244044001825e087404580710096115422c84512066026c34e869f0f1a1e3c394871900022dec5be8b8706322ef4809400180e204bc025809b0d3e1e3c38c86d30d3a1e3434a845108aa029404f808b0cae2d841ce905b17c22cf41f483e50b7200045b24b6180e204bc025809b0d3e1e3c38c86d30d72183c22c861708aa16bc22880a301162d845f08b3d0e2a0f925b0c071025e012c04d86a10f12)) (q (ReplayFast.packedGroup 6 0x2dc2085c001174604bc038804b01ce2ed4114809b0d421e24387869f0f1e1c6407a8bad144a40045c4810b17be0e8433e854f175d28965da8bad165e112c85940e780022e8c09780f5175a11340739001047642245c4810b07462eca073c0f500022eb42268ba3025e01c402590ad16e2026c34f86a10f1e1e2435c86ab144a2ea4073866f176128960008ba3025e03d45d6808b00e20da484a8b892006042c08b83a1072e02d45d78ba5008e12dc06740f58002022c32a861b0c1e195c22e80f5086210d421c843316d63c9c85e8a25044e2b3c7768f75178e2df45579066959f10d48404aaf85622cdc34bc2c9051a2772113c6551e5903d6000869701ea038c1138a27835a065c1828b74844f000434b80f50397038c11340f588ba000432c86970bea03d404580710096195432b8bb90396400481d8acf025e026c35087890d56289c3388a3916f20b245bd8546944f1a5c0e59001011603d422e80010cb217d45678105155d072e5dc845d0002196434b85f501ea022c32a8a27039604bc0968bd307b9072e0e586e10d2e40cc038804b01361a843c486ab039603d45e18671032e2e045c14bc38d2e2f5c0e54bb988ba000432c86970bea03d40458bb920022f0c567c65517a22f145c78eed159d2f0e800845d0002196434b85f501ea022c0828bc308aa2de43388aafa01a2aba5e1c6550cae2e4c1648a389773072c370808b01ea1a5c22e80010cb217d45138455032e3d8a5b0c6711705289e30b860f16c22faa0e5c45d0002196434b85f501ea022c038804b17462ea45da8a27025e08a403d8fe301362dc435087890d56072c4a1c94301cf19542a384db097a133407341cb800201ec7f18b71037a02940e5469781ea117400086570d2e08f417e8bc317d2086414d8457035a2ee25f4c00117862fa45124bc39752115c512469781ea11740008bc30432116422b869697a73d945994bc381ea2f0c370845d000219642fc8bd301ea2f0c5f485e3046e43025f4c45721012f0e0008ba908ae2fdc113d02716e103d622e80010116185c307865906d203d42fa822701c63d745b0c5af1595089e22e80010cb203d42fa8227073a022c025865516c204bc1ee8bd10a8e2b2c25e904e96c303d45b0900117852f4e1648aae96c31174000865901ea17d41138369011601c402586170c1e40cc2d78b6117d2026a5b0c3690c1e185c2d7845d0cb217d432a86a10f121c3c5b084bd0a8e2cbc5658bd6965f2e8c5da89438ce22ec207ac22708ba000432c89430002117411382190caa03d409783dd0a8e12f484d42198cb2428207ac39d08ba03d40858219100f0b24370c19716ed086600086590bf22aba085c0710096000480f809b0d421e24387869f0f1e1ae40de808b0caa195c8018807022e02d400280b706da423459740f5800203d408590ad04322dda085c0f5044e01c4025809b2182427411b9023021503d600080f51745089e22e80010116195432c822720021b8407185f517a604bc1ee8bd1171e1144567cbc70b722b3a5e9c001044e400437080e3178740ec5e94aaf8116195432b8a38944f195432b900314711b8611380a50cae116437083dd144e3dca370c45308b2089c80080a5073a0da4000808b0096195430786570c322f0c17e8283054613a43708bd3042e2fec55781c314592fee5d884c5165d1b861b48b9b172a2cb418c86e1098a1ac4805836c9787114c052845d000201c4025865917f6407c5e14bfb88a6089c80080a508ba0004038804b0cb22e3c5c4821b1787026c085858b0bf2177a113c36908ba000404586170c1e19645e185f50b5e089c5f4c12f17a22b2e32a8acf0ba62b2a113c0011786089c5e94bdf974619c45da4227a066089c7ae4bd7832e2e1a5e1c00108b22f0c09890c8978700045e181bd17a63da410f8b7097a701c48624bc38cae029404f800100e2430c0ef814117a62f0c10c8eae978702940008bc297a7029404f86572186076c0f084530096026c35087890e1e2f4c7bc858b032e3e345be4bd3814a2f0e5b881cb83223d2a07ac39d000201c402590ad200d00060458655047e000402b9001045a03d421881cb178641948448bd317a2029c2ea884e97a7111404586550cae2de416490e310122c2a5e1c1cb086208b41b4843b10663d143648f8890672f5c5f641cb886210d421c84331e4e2fdc5eb8be081eb03d40e5812f060e43441ee41cb860e072c07a8001045a400402b823f011601c402581cd211241ac04d86a10f121aac5e98bc3142e20ca5e9cbc917a23d145e980a6942f195432b9028906740c45cf41cd839a09144058833130719c45bc4833979211245e2480b848a2ff42248bea88b72e5c2248b92848b113422b8be283970c1c07a8001045a400404580710096072c405903b01361a7c350878f0f121c643878833048a260c33e8bd708b640e418c82f3219909160388001200208b407a81cb1016015c04586550cae40a4122480b847e012c2f185e70d9241ec2c58bc910162fec11083a31f09072e07a8001200201c402581cb167a40ec04d8a171792112c5e64a178d3e1e3c38c80f5167a0004800808b00e2285c33e844b08a243541798bec967b11642268bf8839703d4000822d2002022c038804b039640ec04d869f0f1e1c643378833971e2f245e88f4505e62f1a122c6712041) (q (ReplayFast.packedGroup 6 0x402590ef015e2dac04d869d0f1a1ca41228bf3076a3002122c1cb044e00047f883df1d81039e0e582270446072411080730002012c32a8369086a0e747dc893b015e026c073869d0f1a1ca4854846516aa2fc41fe807907ed089e00080b11e822d4a111c00108b202bc22b84530862027c0e482210396195432b8223044e04845a942278002195432b80e702422d42111c001043b195432b8121169d08665918123166e02d414690428393072c0e4900100023d045a241cd9e8e1a2a0e5c44d0d9107260e68231000207247dc805906d242947da8b97168a2dbc5ce8075086601e411283b5161602bc60041c9839a08c4000809f08a6116422b81c9021605d405782250395073605480b121b1072e03a84310002012c04d86a10f121c3c0738b53167a08745918f7d1671042e00086550cae2d3c0858b928393000432a86571686042c5b741758002195432b8b51172a042e7b6812281cf00047f883df00b902be099813716762c8c5aa405d80ea0e740258676800f012c03a86831f19000600080af0162001c02e90c7175a01dc0e5823d089a0c1478f405d860e001e00080b100ba001c353907917a1022e5bb8bd10caa185c30785af178a164c5644007800e0004057808b218e2e2403b8fe316e2000405790248117000405480b100ba4074870822301164004831408b800202a45c880b121c2017480e808b01ce042c5f28bda8217195430b860f06d2164c2d7884b1781039e0458001015e02a4058805d01ce185c30784490b5e2f6c2c9810b0ce20e8c602410b8caa29ac2398aca81cf195430b860f0cae2eb45e48bfd21b20b243388a3717f216e42e98bed146a3bb422888330b5d017602e844d0d92000405780e7000e2e8a07acf510e19017600080b1015202bc5d68bc921b2001e16480010116195432b805d11b100060008007021603d403480e30392065c7d440f58216001c000805b0cae08f417e80f5216e073414d85531d7605d20e6c55302ea065c7d58b8282eb2eac21e8bb081eb000407a800708622eb410c8a408217001c04586550cae042c1138445039a09141648a370baa05d2122c007044e111407a86551f922f445e68eed0886438a113c10b000e10c4113805717ee08ec85b8245178a10ec5e342458862022c50b4227848a154c33e90bf044d19f60038227032e3eaa1f4c1e512b909160858007086203d4000808b0caa186c3078657179208641648b7f048a2f8c7768bed087a43a47cb828d05622772122c001000e10c410c80f5087611045f68fb317f1089e003843101ea0004113823b211242dc21d8baa844f000407a8bad000e0914113843d0aa62ec2122c00701ea000421d844117563ecc5d8410b800e042c22281cd02ea110c21f85530caa2c4a0e6c007088a03d432a8bfd17f2110c21f90e31dda2fb20e4cf551769042e003810b171e07247da83db087a419c5cd41c9888242bc8308b9a821710c481b40e7a06e2e22003c00101ce001c08580e3144d042e00380e700b6195c11e82fd02160a6c75d410b81ce09140d88b84800f039c07a8001011601c40258655144a042c800903d01361a7c3c786b90da61c6437086ab0cfa07345e88bc51dda2f1c42685b920aa0fa400383fd039207840f28099162907360e6903d144a01c432a8657059228dc4048117000602dc0e381e103ca078c7d1898320ea19c42dc8b791eea2f8233ec6ab0dc203d451280710096039c000810b200240f404d869f0f1e1c6434e878d0d2a022c32a867d17922f441798bc700fa3cdc2239017162919f635586e101ea2894038804b01ce00040859001207a026c35087890e1e1a7c3c787190da61ae404586550cae0b2451b8809022e001400181c703c207940f188071286260c33885d30cfa0dcc25e854693073d2459249438cae195404582c9101201c422584470cfa415c3388f48900f195c32a86590bea28e2355c6e101ea2894038804b01ce00040859001207a026c35087890d56022c32a8b9f171e201c0e689430a8e260a4a1cb9f01162dec4c148078216400407a8b97171e1b845cf8a2500e2012c0738001207a026c34f878f0e32154c338867c8dc303d451280710096039c000810b200240f404d869f0f1e1b4c35c86e1217208ec02b80f5011601c432a86570592202408b8003038e07840f281e31f762c743298b688dc34004829410b81ce1b8440380f5144a01c4025810b2066026c35087890d5609145c38b8116c1201e08580e706d2250c403860f0c2e16bc000808b0caa195c51b8a350ba6435a557c0931649250e07386e101ea042c5128071009640cc04d86a10f121c3c0738245170e2dbc4a190b316c1250e05290ba848b065c073410b81ea289407380010216407c4a1410b81ea2894085824501ce40dc8604a25825e1a9c1ee410b8216000480f80e71287022c038804b0caa195c04d869f0f1e1ae4369819716ee0b2440481170006071c0f081e503c62c343298b5a82170da4073810b212a4302085c0e701ea2902073c00101ce072c07380f500022eb4226823d1766042c844819f16e1042e11e844d0bce195c17e8bb30c2e183c1b485ab053606cc5d040e781ea00045d6808b00e2012c5d1812f01ce2ed4114809b0d3e1a843c787890d721b4c38c86ab02162ea41138943200241cc5c4494388922e8c5da812f1286) (ReplayFast.packedGroup 6 0x1d5c35780e88103186c30782b101c60da40408245051a19b459f40818592195432b87e50fce27744f083e10a2204842dc83e3016e2e1c603905b027a151c25e8bdd01d21ab43bd867f0daa00240e3802b01020784557421980d2017482c860f0c2e195c2d78227178e2ddc5e28bd10b2616e410c808a844f183c02e86170b5e01a482c861b02460ac432b82c9044e2df459b8bf51f3a0a344ef422780d2017482c861b0c1e048c15882c9044e183c30b85af051e2cac143830f16e90a3e32b828d166a2cfc0908466848b19b45c342278c1e185c2d7865713c2277c2dc8b8716522faa034c05d00d22e3a111c037043b01dc04a40698cda2e7a02ec61b0c1e048c15880010cb6196411881cb00d23f7c5a58b5115ca2d0c5938b5300a60a3410e8457014e01dc111805c843b001c3378b5480d3072c118861b0c1e048c158865b0caa196410e822700b20da422b85e7048a2c2c2a38077099a0df42158069178e1a9c5e78b15179610041d8881880d3195432b82c90fce2024408880307be0c3c0344245839608c430d860f0562196c32a8659014e01dc2158245178e41a45e487031629091632a865705921f9c4048811100641bc1ef828d16f9089e30d860f0562195430c800709d2089c1228bc716ee2f145e68b33098a14444fb828b85120c3c5db42458c32183c00384e90396195c164828b20de09145be8be117e20a3426289da8517195432b89dd145a0c3c46c80e116560a1459842458c32183c274865b0cb2195c837851117062f9c14689e113b60f7c26189d917fe10ac21280371d79089e30d860f0562000432a865715d22b8c5798ea10d2d08760e582310c36183c15880010cb6195432c8aeb171e2e545b78b2d00a60a3410e8457014e01dc3fb87f1044710ac1ef87ea843b2cb432a860f0c32001c5c984e91736131428889f68433250451f412380aa186c307830f05521efa085c0010cde2bca035c03d00d5038e0718221043e2dda071c465171d01a65be82851775001e22c8fb88003001c0008069043207240714069800201f432a86570216048c01283fb014a0872000cf41000e01a432b823905fa0a6c0008fe880d300047f88219000e042c10e8235047a047c03490c30b72426210ecb231f3e001a085c10b04330c1c00341c980ae114c11d90a68243086459f411f97562e242dc8bb4822311f42fc40079e82001c0008fd8821700047f040e7a03e40f45c440078002195432b80071e7e2d2a003c0070216039c800822d0242047c03e88de81cf042c00086550cae039c088807d1dda0fec5a7802502450446073800702163d040008b4f023e016482840e7800e40cc08580010096195432b80e70a8e12f408883db00fa0fdc1fd83fd004e0094189831d130e2d345ac8b431f3200c41cb844306e61c2c38687130f1a1e3c3ab87090cf21b3419f833d1fda00047f8856100963dc45a2813d1f6200240cf8191051e0a2c2438f928223042c32a80e70a8e0da4003860f0c32044459181758aa21392073c0071e82039a090c6550cae072208fc00120b1042e0008ff10caa0294085811f20020484405845b0b7205d45f0844917d9048605280a3000e400409086550cae027c0918023030a185c30783690b4904860008ff116a62d647a28fc4823f042c090811e82eb3bb47a28be28243029404f80011fe2195432b844b21aa11445a98bed024616e401181df172d047e003810b014a047c7a28bbc823f001c7a0811180023fc45ac8b4302223f12085c09f000e000432a8657023e042c05781752002406409041758002047c08580af000e40cc0ba410b814a028c04f80011fe2416c5858451021616e45f04175813e195432b8121824202c421880a5013e00047f8804b0caa195c5a78b591dda3f145a88fff03ea076c03a8b411612078404d802f08023e3c047411f800e05d432b809f023d08662dc8b2c82eb02c421880011fe2012c5ac822902ea40047b88fc508a202bc848417580022d647f88b4302ea3f1422880e682eb0004088cfff03222d02073c00116b219c45aa40078446072c11880010caa195c0038245000e039c0e5800100ba237c11880070bc63ee402c8f0880bb196c32a865900f201dc03e8b0908561c0c5a8400781ce072c11380010caa183c32b8619013e10c4229845908ae02bc088800716a62cf45f68b23024601d459c84e9016a131451682f100b904460008457013e0872003c00108b202bc22b84530862027c07381cb044e08c432a860f0cae1864003817516a22fc403982211646048c59b84e9016a1314516805d85de3e9a003c09f0caa195c09081112002000422c80af0862027c0e5822704622d14110805d000e0ff41ff84010b162d3458485df0086092404b41118002116405784530862027c0e582270462195432b811116fa05d45a88bf1044a01cc10c4111800211640578431013e08c432a8657088a2c8c091802303be04441108465844a2dba088c31900ea0e740e582270096001c04d86a10f121c3c088836c888b000422c80af0862072c1138b43044a001c2c88b5681cf039c111c0011fa9039e0e582270462000432a86570446039c122cb53039301e40918017014d039e0e582270446000407381c917ee2d3c03c88de839300040e480791fc9072632a81cb044e088c7dc8eed00b2039c0e4822100e6))))) (q (q (q (ReplayFast.packedGroup 6 0x2d04007802b006e00f40f180ed16122d3459380ab080604cc034405d8166001c000805d15c902ce0598007000207d4579405da002015c32e865900b902ce05981f5000d03b602b829f01d902ce09182c9038e001c800811f000e197418881cb002202ca08fc00115f2196458281210aa617d408f40b3a00202cc03b865d0cb2072c09f8f568397000404d8af70476015c32a860f0cae18640c1829f1f7e2b8c7508b0109d241f2059c00115da2be432e865b0caa196432b820f15c208640f2855312c2257421580b2838f001c80080570cba19640e3822700bb072c02e822d00ae076a113c0010cda2c120fac0391ed5071e00380570002071c0fa8af8838f001c02b8123038e07d6798822d2002015c32e8659039608440edc24b1ed6004400681851fe6029a0e5c0571e79071e16481c7059201dc00086070caa183c32b830f0c9a237c22c8ea11475071e00081cb15f6196c32a86590cae2b8421584011006288c750845911bd048e003900100022bac01c800120023dac575410f827e05ba085c37d09c9038e1cd8f848137115c5fb405d9e620842003c05d000e2d0c5a3800115ca3f0c0c68b40811701ec748405d800e01745bb8ba300022bcc7e1818d16c5020611b85e680cf014c01d806680bb001c02e8b7d1756000404d8af880bb001c02e80810aa604bc03880e30216043c09180531e623f0c029807b0cba196432b808a824701ec000865715d2013c34081e103ba05047d7410ba15a197407186590aa617d432b810b023e3f0c105812316de2d6c16481e312c5048e2a9811f1f86014c09780711e62013c5ae8241031a2da208fc0010cae2bac16485b91489042e32c85530bea195c08f90031489038e0008b0502162ed2040c0070002020457c8b7d1756026e7e1818d16cd0206003805d0102048c071807b0cba196432b809b014204847e1808b8426022c0ee412180020482091c10f00022c14085cfc30215043e03d80010cae2bb47e1810f002200dc7f781dc821f000475f8aec8103017404080e39eb6048a040c00701c60174040908681c700045768b8903ea038a085cb87031a2db204dc07b0cba196432b8f4d03b50176003805d00f608dc32b81df0032004404d80630cae08dc03d81df028200047d78ae8813700040318aec80bb001c856812f00e2000402e8af916fa2e54027813d05923d6c5ca8bab00022be432e865b0caa196432b820f16360794055895d038e1b4c3c7869f013614f45f8855317da10ac21a895b17c2117c2028959077e2f5202ec00700ba154c08781f501023d6c2a9800102162c02040c2c9000e42b409780710cba195432c8657041e086404081e5015625743e189610a220f845c1809b027a1a9210cc0010caa195c75083e915c107d616486550aa6000432e86590cae2bb45d885111f86082c5af895d03ce3cac588410f8aa642b4097800115d62e245b78b9b009e10f42888f5b00022bac0298553173601c458780ab01361a8c3bd87550ab614fc5cc84bd098212fc5968b9301de009474b40658d46026a02ec00700ba01945b782c91eb62dc45b78b7f0cba196c32c8657041e10ac586840103ca256a032c00700ba038c7ad84590caa151c25e85510a72013c856865d0cb6196432b820f085607d41648065175a2c740f2896112ba02ce1ef895a80cb013c0978071086601945888b1f0166026c5ee86a1160e1e240878f9480cb10cc164804f00a604bc0388657015a100404d895b0d3a07940f3878d16be1ca401d8463071e01920fac4590caa151c25e90ad025e01c45c48b0f172e2e6405584330136420c3508b930f12043e18c8399201d038e7ad865d0cb6195432c8657041e10ac07182c90102043c5d68bf903ca14444ae40818cba196410786550cae2c44590851101022572087c6550cae10044ad8a2303ca14445d840e38cba1964107865517122c3c5cd8b970a2210044b780819f862d7202ed0ad025e01c40008ae915f62bac576804f016610cc164813d01361a7c3c786d3038e07840f281e315c22b9c03b8652800f001c000810f15c9001e0038001021e2bca003c071000e195c02e807b0456077c00c81db03c207d47ff812f01c6427c087800101022be2087c10f00b902060008b05087e2ba4027808081c701c409780071f123e0432b805d00f608ac0ef801903b607840fa8fff0432089c05780e2844f112c0534219800e195c02e807b0456077c057812380022c14090c6711601001e32b805d00f608ac0ef8001000e02bc572400780ba048422b865700f608ac0ef8001000e02bc57941218cae01ec1158f28800f01c400381cb00ba01ec115865703b607840fa8fff037a3e0486580e3021f195c03d822b015e077a071c00101022be2057c01901170044031408180022ba457d8ae715c208940198401015a01a6804808e80bb185c307865700ba001c82c812f025a0f745e38b77171e2f445998f750b7216bc5e2808b0b26043c51f400780d22d2c09980af000e2c9a034c12f025a0f7459980079eea001a02ec0e31ee2186c30781230562017482c8069043202045e38b7717a22ccc2dc828b016e04f402783690caa281483484550a8e12f407486ad0ef61b2c815817a8103186c30782b101c6195432b82c901022df459b8bf5009e04f405b828d13c219c42e98bf102f611542a386cd097a) (ReplayFast.packedGroup 6 0xfae21d831906e62d941f54b2f9aee100c6ba4b2d836206546ee4b2b9c4e0ea471d4b2988ae0e2a593c22b03b12c9611581f30282075a0cac195193a066c6e64195835e06540d68c7e96470dd40144b1b80aa2c6a590c5610af12c7e58980a700f23b9258ec63d0a02253258dc05909cd0236016840101192c5602280d2962701ec11a80a696230124014413b8276079c7fa4b0f8ad62c363218622961711541c54aeb889e2baa584c63f057e140a4edc9db02512c1e27c84ff06bd2c1617a825f05ad2c0e6ec82871a8d2c062af857495ff19f43ad4afb8a6619a257cc53309752bde31f86b481af125c29240d181ae003c0684af58c3a1602579c4910de92bc62a183f495db124425d4aeb86460e1a574c5730d8a1dca573c5c30bf10d9e2b4815f0b050d761ae801306cd2b9618e835e95c72534308858295c31ab41354acf8c3e14aa565c44708fd2b2612c8ee4955f19141554a6b85ce19a2522c67f0db129061ab852a947f257c7e947238cfe1c8a51bc3511ded28d62b48028945b1d3439a84a6944f15a42b38028944b12442914a2385ca19a250bc69f0251281612485f493c3094416749df8282076203ac07500e627762b085c093b71a5436149d980ee029a4c1c00f02d525be298852892c70c6c1de838492c3010c10e495d962e437418e8eb692b709f44acc04502e1250e4ac812d128525664ac8d37026a362a4acc133025e04dc69c4943826204bc6ad4941809a13143818edd01d124ee49d8e17075a384a49dc397074238522f6c2310bda178622685e091b303047fd484d8182046a28ec51d090d1d9e11787670495212e0628259023520ce24b852d0a82148a405c0bb0235201e0568035080a023a3f5c11b1e7e031c29147e58496029423f43cd879a3d823e1c025017a02fc059859b8b36167c31147bf8a1e151a101c56f0c4507fe186830f1e5600fc10181ff043a1dd429b86290f1d1e5619383250c451e4629a84248e731ce4165478f861a19a23c6c449070d1e2e365874d0a251e2612b82808f0f11540594785803a3fea3c1c02301991e0618486688eff003475f477d8bde19a23bdc4390d6d1dd606780d7017a0a023b7c4fb091e1bd23b6c31506d91dae25e80ee8ecf171433445e588b217923b0c23d1d8d1d7e22a83848eb30944165475788920e1220fc41f04391d5618d835e8e93009c1b047479daa05ba3a2c6250cd11ce635786028bcb08f42f2472f863602ca393c5370cd11c9676a81728e43193c371420d889202ca104c20d0cca082238cc4790bf11c5e18d83608e1f0c6c1b1420786420c7c3114205840e0812385c26b05221c2637786e2891b0abc0774093807e024a157c64505510a9e1538615055d01a603780688917122c24644e189c2138a383c0731fed1c160588bee85e701d41794703887a3df2380c0451dcd1bce32b8eee8ddb01bc86746e180023a8236fc0451f411b761d98ee08dab195476846d38c4a3ad2030c04b00c1023e037808e822701c4089411780e2045a1b7c05106dd0f9e03a83e686db01441b6437380a20dca1b8c05106e10456038811482f7013c0bd40e9809a03a2072c04d01c90f9603a83e4811b01bc04643eb80ea0faa091c62502451b3602a8f7a8d971e2c3c146c98f161daa363c78b0de51ace3c586b28d8b1e2c3af46bf8f221afa004c78900111ae63c487448d6f1e3482046af8e0e1c02356c7070dd91aae38386de8d4f1c1c36346a58e0e1ada351c7590e711a863ac87268d3f1d64362469d8efe1dd234bc77f0ed91a563bf87248d071dfc38b46818efe1d82327c7950c9d19fe3ca876e8cfb1e543b3467b8e0a1d2233cc7050e5d19de3ab877c8ceb1dec3aa46538ef61d1a301c7870c0519463c286028c9f1e0430140098cf60022326c0571f9d192e31d8ca08c0f18f478145d580f63bf22c4c07b0ce9161e312865087e701f41f9409780ee025a2c1c6270b05060e02b818287eb01f41fa43f980fa0fe20c5c0570315061e02b8186830b015c0c2418980ae06220efc07b03bd075e03d81d683b301ec0ec41dd80f6077216cc65705b1149632a85248a4f195429345298caa14a2291c6550a450e1e02c838681e70154079409980ee0262078c05501e103be02a80ee8b03189c2c045858c4e162229ec6270b0914ae3138586897718a425d42818c560a02281c6250c9d0b7e32b82de85b7195c16d42d78cae0b5a243c0791d0d047603c811c823701e408d44678caa14aa1c4c05907110e2e02c838a870b01641c2446587b6026a015c07b0055117e0008fac88b718ec4a6444b8c563b62222c3231da510c602b8e8087f7000458243f780022c021f4c00115fd0f8e0008afa87c3000457c43dd80022bda1c6c00115e90cfe0008af0867b0004576431380022baa178c00115d10a3e0008ae685170004571424580022b82120c00115c9089e0008af2843300045814205840a19a20fac23d1f75076e0f781c78dd202563bf86dc812701dc04a8093038e17340e5c2e90415071e03b8095012617341028e8a8247140c31e864a82431734212411f802e00941c340ed80ee024a059c0590719026e183800680c700045718af105122ba202ec7050e4100ae32b8fec800f3d04003900101662d4482c809b169e014421d805d168e2d2c32e831100022b948008b4504423dc402b8fc300c6)) (q (ReplayFast.packedGroup 6 0x14c6a48cb90756333a6a4c05307260e7c6614d3b8036002c314862706c5337e0298059199a337c1cf8ce29a6f01640298d371a76153c6668ce3072a35226a6c03503ca01a26a4cd17198134ee69b8d3b1a9235341c88d609adb42c41894d6180a6345c6614d5d8146014c00d90f31ab711941f04d4d9a6e34ec6a48cd380a6337260fccd30806307a6a4c05307360e5468b8cbc9a7734dc02c8053199234ec1d38d17197134ee69b805300b2333a69bcd37072e0ebc1d480591a76153c7374d3b80b215447334d378aa234da69cc3b51ca934de69b839d1a2e156c72c4d3780b2394c68bc4b717a9345665f839519c133d61d78e6c99e333c41d983b51cd933c673283b71cd1327600b800b14d6033264dc6e90da206e2603c3951979300e2b285829803187430884e497a32f4463f45ad8dca09ca2d4c5ad0c2216a25ffc5cd1dc52fee5fd83b717fb0e847184bfb9c5e0e8c7214bf98036002c2e285c306c12d965b283e497ef028c00d8bf097eb056c2bd4bf18b8a0fd25f7c5c30b012fb62af857281bf14c453540dd81be03747a14beb8c7e0b0435a4be9873a0e6c6714be78b9619a25f2c63f057e2f1a5f1c4c31a752f866c981a31b912f6e31e8bda97bf06340c88c9a97bb093c0ac855f160218dc79d4bdb80b2015424784e497af178c2d64bd5802e002c0674bd3896a19a25e8c18d19392f3e372826c979b066462d4bcb85c619a25e4cfd30dd61a8c5a24acf849205ba3e9c1970322368a3cec5cb02ca2b3c140479b8f3a0ae415a879a8f3b1e7415d87d2978f015c02a825705592f162b285aa97871874310815097830b9416c4bbd862a0e4c1b64037806e3ac25ddced7070d2ee620b8bb7863a0fca5dac0bf0922033a5d8cefb0305045e288811681d304b405b80e8975f0c1418582d6975b12641958622975702f4008825b019905ee10f817a9753011c1b08365096e0f5a5d2c35b008a14aa5d1c4ff0aba2c6c7444ba188a60cac1fa4b9f8d3a1d3a5cdc67f0dc52e6607782b0960b0b845824b9787b616ea5cac05501de00740534b938a2a1d2c0934b9181121e7a5c0c65705c219a2572c48f15c31914311420d87aa08341ec48698a121bd242bc33709561cdc39d86810d5a15e42ff826e908b0cdc41fc5610ae520de248855310161492409c5650b011a8635087628ff7160c2c0804915c91f9e32284de8fc30d141aa80288f3f04ac3e384a8836f2cec143879f0fce204c5a182e90ff6218c0bc81b71686215c43182e900ee01ec4348563108a1d6c580857302a6056410887e10b9a0a0441b861506720cd4281883f0a1220b2422c86310d2158c31b81790cfa174c2cb41b780ee01ec2e587b3041e08443f0823f02a60ad40db8fca90270a1c402cb4310e91f9e3f3828716862cec43185b510ea1b4c41647e7850e2d0c3f3863b10e91f9e1438b4316761f3635a88748f9715842ba8ae10ec91ee63ad863702f219f42cb47b380ee01ec2e5816504211e7e1438b4310250a1e143879f102d1e9e7038d2d03ca383a3cfc287003a00343e58b3b16fe20143f887e70f0a027c04e85030c7620342f382fd1022174c3d380e10f3d1e9e6ae8d57050a3522143cb3b0f660a1c3f887a7108a140c3dc87cc908b007400687cb8a0e033a3dcc785013e027431d87cb0bce0bf42e982ef1aba38841448de28f4f2cec3f88785013a01ec3d387b903820bf41778b908f4f2cec3f88b7f0f0a027c04e80790f4e143c08682fd0a8e2e045c981c10a7621125c9c07b00f235fc6b782851b011e9e59d82ef172607043d3483d81c22e123d3cb7f00fa01e44278845169614b42938529107a14e42408b550f4d2e4e3f88785013a01ec17e8b919b8235341448dfe850f1ecc59d87d10f7a0a1c5c7cb6f10e90a1e41d8089050e070443742878f0a027403b807b1a2a33ac14382fd1a2d2e261738280970f055c2bd4b85970a33d41ff8cf0970b10042018d60970718ec35a4b819b0e34e41448d7a8fe302743f7c01f03051f0619c81571a011ece3ff8b3b0fe22dfc3d987ef0f812dfe2808b388fdf0434287809f00f601e43f785470a76360c0e087f68fe32cec03e80790fe214b429385290c2615442814b6f8a6a2dba328c651094b1a8c2524b5b8b8619a259dcb5b16752dbe2e28b6e96fb141425d4b7b8aea2de634086e896870ba403b807b04922d0a5bbc24f04d9042e320810a96e3055c6b64b6f80fa01dc23d842a96db055c5b5c5610ae92da62b08b67838216f25b1c3df0a252d8627e8b5f8c7a25325a5c07d00f214bc5a54b5d801a03325adc01d001a0b0c0664b598c721f225a2c48309de129a59dc817168a1ef408688510a5a205c5a287bd021a21443ff807d00f22cec2938529109214e4240849110821eb45aac63901c213bc2648f19094d2d4e2b081c107be17025a7c26d169b1ab439d4b4b892214a25a3c27d05892d1603d8079168a2d1c43781c1060a36025a3c2ef0ffd2d163e882e900ee01ec187820f0b8e21d25a1c5c7041d2d0634e86fc967f055c5804b3d813a092a535c62b14d52cee03e8079092e14a2384c02d00c23fe437642938e120a4a59cc63d0a052cde1198147030912be59a813f0c9a190c116816f049605ac2e185650b020c1c12b878f0c460aac2578eb8966b08b45984b338086025a0a6c14d029e188a598c13f0309) (q (ReplayFast.packedGroup 6 0x3f8e23d8b169fc302240954f4d9faa3d327dac5351f693da619c8f6b1c412d3e5a784aa9ebb3da43b14eb58c86195c03e8f77160a148475a814d1eba00a275ec6631d793b462b185d31da128d62c2858306b228d27edc24f04d53f665bc82729fab40142fc4fcfa02217e27e4c62717013f1632182ac9f7f125c3f34fb98b1239b27dbcb4f16893ed623d855c9f67038407fc73b0d4a03fa7d8c64106fa137a7d7c1bd16093eb620486a10af13eae37382709f53142c4a64fa38dce09ac7d0c2b30d693e7e22e823f0bed3e76275845a8cd719ac2dd4f999f12263a7cbcc030b5217dc70a83c89d7b11f475e4f958dd63e4e34f81249f1f041450b86ea9f1b114c2f84d3b804e004c69d4f898ac6174c2dd4f85811210227c0c5d11eff11f42f84f7d8c1619a27bdc15b011207ba7bcc6ad04e13dde170825f05ea0b6269dc32b063a34ea7bacb7904e13dae3b187650d5a1a8c7b582709ee7111c2ae4f718416083c7b6c04104393dae30084a89ed31a8c2554ed3888e3b4a7b3c49f023214927b2c44707e93d8e32085a49ebb195c12f8b0e9eaf0c8c22783f49eab0f3c01e83d69e9b114c2f3414f829e077a7a5c537081a111c25d849309224372511c6571445399673284e69e9314ec2894f458d8a2c8279ed0dd088e10ba79bc2e90e893cd63b986c5107d3cc605d80cc9e5b009400980d29e5312640144f278a6a1d1278fc6a30ec53c66195831d0b01053e0a781410b053c361a788129e070aac77ec0c102393bde22985e29ddf159431d85a49dd3174c53c4ee78a762d52550c5d315413b86014826719e3126c31146dd99e21b72595cb2b19553b6630286689da7114c2fa495f93c2257c7e54ed186d61652763c3371de93b0623b8ebd8a161572720c3591c2f059c2954d37828e08cc0ef4cf5846e178a64ec01b19392cb602d8b2c980f19646034941826a25023e1c4570f85175630f85d499bf117470b40338066337a3e9c19b0fa52bf61d18afc96fb34dc67a41178262045a41bc533106d2b963148ae496ab120c5aa47198b8a1c62383c2210e0d0bce21d82f28e07014438146ed8a662df236ac1491c81028e05486ec8143000436a401b8142015400d86550146437402b8f9f000d394e12c8e5297b713f45ed47b385d61eca20fc03f083d3aee02080969d5f3abc0ec4eb58022004c0ec80a507e93abe11b822b0bed3aae3318e869d43116411b80a69d2f115426689629d23093c15b8f0d024d3a1e282855c9d0304fc0c14e6d84be0aa2735c6630976184c2814e658fce28ba72ec4fb0975396625d86131299394e17182d6967f16cc59f4e51845a0622367c5b302ae06e4580875d0d9d393e011800f02e1175616c82df05ca1752720c297030d38ee09f81869c5f187c2d541ff8c420ab2049c1ff012505ee12c82e305b104f609e817a9c4f38e472385b91c0d388619c8b209c2f0e745ec4e158c8615942d24cf199e23ba26c0cee503e61bca36eccf119ba1b746704cf19b0233c2709caa306722a324c0c4d3130137fe01c8eb89bdb05040b74deb8a5a12442924de38c46081c6e4c56d0051370618d87569af70bf45f0c2e11dc916260a3858892772f840cb893a8f3b0bac3ce4d778a5a04725d6c013175a177e12b80cc853302e414c8ffa8bbb177405285de9abb010c0764d498a3e047269dc16b0a5534e61cb8e5a894312843114d178c3a16aa669c135098a0392211c4231dc52f665ec83a9075e39a2577c531085524ee0c88da484f3002c00c827902d509ee49d8aef04f601640298cd31972156c66483a7199d334e0298cd30ab62bf46614cd38ab60e541c88cd2980f07fc79581fd01252bf61cd8c06927724ec1d783a915fa09ec02c855b1cd1337e0f4808e92772bf4577805912762f6669c8e4e974f170c4094afd87460e741cb8aef1276396a577cd1704f524ee2ad827b84f6005c0058533019d09ee66f827b0a72157213dc38f15fa000469d893b072e0e8c1d08bd91cbe35ec13d8ea492772bf402c8057127637ac1db8dec92772bbc57e8d3b00020e3c02c8d5d12762e9c13d8d489abb065c57e4d3b9aee2bf602c80531aba01640298d3b19962bf41f4827b071e33841ca8cbf1a9335ec3344d3b84f60e3c0298d491a7635ec6e0839f043219a26e0c38f1a9234ec02c805307ba19a26c1c39f075632e26b7c305000d2fee185866895df2bbc02c8d6f04f62fea6b7c27b00b2014c6aecca519560e7c6564aef9aba0e3c02c8053061e35bc6bb8ca519562bbc1c98ca31af63a926bbc05917f535be02c8d6f1aee0e841ce8e3a9aef38bc1d98e2c99eb33d472883b71ca933d61d68cf49a6f0e5c1d183a11cbd337e1c78d3719be35dc1ce83970742360c6ba8e5d0a96395a6c1ccdf1aee0e841ce8d371b06370413d8e3a9b8334dc66f8d770742360c2a9827b1c81368e0ad82731b172de42bd4d83871e0e5c1d08bd91b0636025eccd3b17b1360e1d083a3072e00041c786691af6397a6c0c3a107460e7473b4d779a6e337c02c8cf11a6e337c2a98d769af7028c20d8bf908fd35de02c8e6b076e39ba66fcd3700b2014c66f8ee9199e01640298ee919c201640298ee90732337213dc017001609ec0664d758036002c25c853506bd35be02c8053194a32ac1cc8ca899bf34dc2a98cde9ac3333c1c98cc29a2b34546654d4980b2) (ReplayFast.packedGroup 6 0x43062d490c108894076860901c9a7734ec1fa510983820b2a883c5c30b053ce679c8fbd03ca0c4a823c14103b9050e30f8143208d441615c910385762672880cf77060a05ec16249838046260a87fc31d005143f630f8582a1f7092410950f9847a0bf287bc6270cd2185c2c150f5846a077a78bce7912a135b678b8d6ca1df43cc00350ed827e43ae07782aca08b189c570862721b24112874c61d0a51439e11c8184a1cb08f42f350e388aa0e1a570c25715c1123624682a6a1c33b4c58b4c958c8639ec31147d3992a31743e98d90a1bf05547e540c3855a030c3114e79934207044e94e6f9cde2fa473c50db87360ed465250d98c8a33c2868c5830c3e0a0273ec25b04ba00a273dc26121b132568688c949c9739f472586711cf543661318028a1af30fc2628ccea1ab08ec0c250d3948e174c52150d1834606346374e0f995a383c0cb8ddca19f191424d82630c4543363f386452197188415448b1916214ec4574c959b8a1f4c64a4195832a06cc0d7819d18d9432605e80bf0c45431e8638dc5033e3252863c199036231ba862c2f7014d42fe22a83d6a17b42fc85e84f309de299a1f6c3ed1d89430e554891b09de2b121f6c95d07da3b3a860c6410b4d42fe54c88ff09e2296a85ec8f509da241a85dcffb09c92bc65788528a1730cbc29f50b7931e056c4e750b586360e22859c5610b7542c62d88adca15f11f41eb50ad84f620ba77cc53b1df142ae0708d50a15311f484f50a786fa13fc1ea50a588fa428627f855ca13f13fc1e7509d8c86169a77cc4891df1424e19c9092a137264c0ad89d4a13318fc7d450978c6218cc50050958c763ea283ac56102b6093c83a4f159e2a1452849c33714a1424623680a6973f2e7c28b508f8ac616f2846c5891ca514fe29f826a9eeb056c7ba8b20a11719043118dc98ad63722844cae90051421e0248361004e05ba842c6e704e5420e12786330d950f3e1be83cea1031714217507f86723d74710507d89322c3a79acf3520cd41ee5a684a8a0f340f437147218e4209c279dcf3b1c4141de12782b71f6d19d678f8e208a7f2de4590406580ca19d429f479384be1e4c7364f4987be3d2283ac64f0eb62daa839c24f056e09b2837c24f0c721b2a836c63f20d70afc35a50698b8a1d12833c5610b7941960e3827297eb056c5fa906383de41863558764a0bf056c3e54995932a0ae4454505d82f21b3a2cbc1790b2d0f467ee83d0a0b716c4580505982b63f6a82bc20706c141567e183d2a0a73c7c2bd504f807e034a826c23b1761411e2c0804902d519462418650a08b1264749504388a22c5a820c4990c4540fe1ed832f084940f678085149fd3093c0aa8fe8a0771f842c050398b120a6c16b503786aa14f281ac13f0b5540ce22883f4a0630ccc77a4f638aca3d8a817c37d07ad40b62b2853c9ec70df47b1502b8b86300a814c5c30b09409e2428516961b189c2b28b0ca04b3bb426f5023945e3a72810c27b0fa9407e13282d6a03b0e142d4501b85b20b6c03d8264a03301e403d82da84cb09941338028a02f02941254f3d9e7a10b25adc62716b5405618e83f4a027189c32b82650ad2188a72cc5091cb140462e1874497330bd412f8b98a00705541354fb98b56169c7ccc45707093c362e48f0c9e9312247a44f8b9f160f4a755cb0505ea3ee24edc31d07f110260688f9901a2124429784090a0e157457c8f4b08fa4034801440981a218a4297900f09221494082840717023aac4a389910d9218a42978b810b862b5c1ed8a7f151e0cd404489db0811403e2e38a22a01b170c804c4471e333c641fa500796f22c022d6c6570b59101e06884070a66141c2ae84471e963f8c1fa8491063a2be2802c6630be1101e06884071f331b2475ac3f917ef009400980cc95d3190c2b686228f27162416b47799dca0b6411a81d88d9318a42e28537170116b612f8ae4880f034431483db092214bc5c085c70b86171420389cb124626bc4a88561011216b41978335097614144d545ad82ae3eb2203c0d1080e18a42978b810b8624fc2b085c7123e056c2e2893317ee3d9c1ed8eab1262401419a84f90af2222c49c87650d921ab44a28eb5124a093c15b826a880f0344297862917023d9c80385ad1d5618a42978b810b8e17144b985610b862fdc1ed900512da13ac19a87791d6a255c27c82b5114625fc0708b770dd21bac34086950d0a15cc20383b502011de619a8561131e3e642d88ae88b5b03442978f670c522e042488525200e0414755815b0ac218a42978b810b8a170c5fb85c707b640143bc8eb50b5a02247d6833513d63a4447a45ad8ac227bc12786331f561dcc2dd866d09f223e454382b701c216b43c947798ac2402404487791f5a3e2419a8a7aa013294454686c909f22a1a803c4910a5e14943148b810b8a170c5fb85c7020a3d9c1ed898d151602243bc8f8915aa3ad45058e9112211de63bc86a71fed1b2631885610ba63e241b585b10ee61b242ca50058a5e124425d9003863a3ffe02383609d5711f47554ff98c82188a7eccfd916413fde04481289bc7190c6f14d3b8b8634ea7fac5c30be128162e18b1707f2111c2298a051a753fce30a85aa9fe31a0459f44a5866e211425287629fdf171c2f84fed8c2a1ad27f5c2b7122919de33b87129fd30ad41354fe3888e3f8a7f2c01301d9)))) (q (q (ReplayFast.packedGroup 6 0x1ec6468077183a1c347c8813b22f23182042c58b00ee01e4381870d1ea202ac0428c0d059202dc08b40ab8e061c4476d84c500f601e462380b701d20bbc07a40858b161c0c7c184410266014404f809d00da01e411080851f0e02ac0568c4918a61fc47eb85a881bb162c03e807700da01ec03c8c191966313464380dd1862021465a40dd80fa32cc03b8c190c76008400690951be225341b1854f15fa32c4213808788062062042c12d016e0c6421d84c50a22250438183eb0e1a1c447a887151db6045c08983e501ca070c0e28085010e03728f0d1df2395331e6638874a3bf01ec03c91a2a3bb01ec03c82e505b5468e17082da99a3217443a85b7198f30d44184ac980f601e41718ac881eb01ec03c8c47185a324438180f5022d2f8603e80790a5a149a431cc1318b207a464147f39082217403e8021001a20ec1b2833907be32ea324c09d00f601e414d8d7a857f0afc324886f00f6322c03e8cc70b72334442e809f013a178c5b78c35107641ac41883351971192631d86b517d618ec04e807b003e01e40c185ab0c3e2f8459d42bf8c92468c2d98863013a003400f818518ea064c0bc8c5f0fe60afc0b851a38b662172835c021001a20ec1b283df1696214261ac021001a11f45b783d723460f4a431c6b5013e027400f863f0bce062c429ccd10b1e31d2324c8670c92214c2db8829215e218a324c853013a0074006801f0b6e06144148c75024606740c980ef10861e946528c5f186a0384324817120d61fd28edc09f013a116c2f34a358b9228d264dcc9b04dd1e36575878d085547662e485808e8b171c3a251d7804a127408d896ea3ab0b948ea81d3203d475601481192035474e1f785430a45385e2e5835b1c2d474610e8210a00b40142ae506183e241842bc46a18d4226d28e7c4ff239b15042ae51cb96860a1a350c339135d15ee20586a10af507360e691389597174c48c441188222b2a756cead2271472620e8960806302c401851c78c4e18a438751c58a8a2e8a8e1c8bb02b624428e0c45707ad46fe2ed8fbaa37b11f48c051bb87ae3d5475f43838706139a8dcc643056146de12882cf83820b3a2cbc6370b2d46d68aa8e510be546ce0ac82b5049e1f2a0a4c2390796060c0a48b88a363051c2d744cd899a111228dc23917610ca6194851b21b946be31482ad01862b94077474980221d228d6c2a1030546ae12d8280a353172c0b28c02a34f172c2c151a58a6e0d5c25d50d9a1b200a26e6c17904a60a425e8cdcd17a2319a6e6cdcd032e06446d64dcd9b32068c6e651a386ca14141b051a18cba19641058d6ca33f18a432a852f0cd146763318667041d466e877831d000d466629984f91e37011c25d4ef39de6120c78d519785de094c165519589122d8a8c9c0470199464622c917aa31f17242c2518d817602fc2924e5d891e39723c8c47b0f21462e03d82371f75462655f891509de2a8a865c6132195461e11c8182a30b08dc0ef4e6388920e2a3e9c1950fa5398619a85729be3141c4a645939bd237bc73085931ce937a67318de90b1a37c2731c5910b1e398a8c1c15502ae272a8c0cad90b662b728bfc5b715b145f642e87d102b61f8a3f7c7ef014d00be0178060a2f708f42f1517984fa1c028bbc02106c145d605b80e492b73b544ad41d7829a075a8b9c451176d45c6287811ca2df0d8401280cca2db3d04120516b85863aca8b4c4c309e9459e1dd8dc0a2cb0c6421d836ea2c700b40305161888e40528afc5c70b8a25b40448a50a2bb0224451515b801e456a166c2530599456e0128360a2b3172c2c04147828e08cc0c15157818203ba227c44f064602ca33bc045021d175e2c683730cee175a0e5c5c70395455611d81889ee7150c7b98522a2a70b848628e5320a20c428a8c17f02d5453e299847d1d0d453616186d2a29715ac1c085aaa29311441f951478c42185427150ff8c5643fa8a1c2e72285451624d84e4a2870af43c451318ac21a0434e91310ae9037e32a80dea04b3b3c81247518092347228ac7510a29450602a901b018200a289fc5930b1e38c289ecefb030d2ef62208bbca27710d42618bbca27310ec18c836c99ef03046a44301860219a2674ccf71816067c6744e1d851a387289bc1590a7d44d61a88beea267015c02a861f0c220ab2898d06702a606f4105512f8b8e09242f94ec18c5212b43114bc78c862f1a603c5351d81197e32f8c069c8317347204a418b922902019c0ab006537ee2968dfa86cf172c1b34aed8a5e2bb2214c0b901dd037602680dc884f10a4331842680630ea40188060a25b090c053512b808e3bc40675129821a1452893c2eb0cd14496023835ea247262c7858fd28f8f121425387c713153f3e7e785f0a243084c108824303bd447e03b807d0859447603c807d0a5134565be8d14a23703ac27290e309c5446607582aca1b339ec86c5117847617ca88ac56706961602889c4850951444632185aaa21f0fe4003510d808e034a885cb17000d410632290409beb36ec67081911be92d9e2e9856316cd43fe12b8b0e9e7307040f54dfb8a82035a6d3c04502d52e6e0e090df173616f26cfc33d1e720912678c64119e1367603c807b1dc934866818da703ca367268ec07d21fd34166828dfb1a42079c6d44d059a0a078c0f48d1c9a0b34140f28d9e9adb0cf40038d6d051d) (ReplayFast.packedGroup 6 0xe0cf81b10356363a000c003036606ac0cf8001102e2b243f180791eee477c3ff82ed049e18cc385400190de000c0d981ab0362067c000809d001a01ec00f8069030a060c06d86271c2a038c3e881c11e721b6c3738fcb0fc6450c15e84af1bf1038e04f809d1686178a06dc00300b63342047d0df038e3ce2034c2c70f7a000c071808f01b6041c0348b3a820f007403d8ecd1b19036e03e801d1d9a3652047c01d1d9a364a034c00301c601dc03c83a300d2342467c82c906063432034c319087616e40e281c10386012c036801d00f202a401681071afa35c46b5810900d2023c34c8f830d1e002489c916301b612f40778d32821301f403c83fd08022cbc6bc906b0afa44442f64107820e04247a140e3809601f403b806d00f601e46ea8d0b1ae6374c6df80a9005a041c084843b0632070c0e28f4281bb20240e0884e802b097c6ce4003802a2fac00a80dd0006219c437801f013a061400a800d00f601e47bb8b43102e1f440e08ebf031503765f5887480070054001809d00f2159470a911102ee037411f80e304961ecc2e58beb1eee300c3f1881702a61eb415d81b51f823f2a071c003002a385406e823f0efe189c006807b003e01e42e18ba720560cbc0a98b4302d62fac7bb82e704ae21bc3e8881703823ce418986db0cd22c3439a84b1090212a442040dd8efe189c03b807b01ba170c81580e3233a083c32e8ee281c7003403d801f02d641b4564886f102e1f440e08c83035e0af464240dd813e02742f1401581ba027c04e80150fde16a408b85e301c6472a06ec1130006037409d418b99161644635413b813a003403d801f00f2092c2e191e1036e0bfc5648ee502d643f206ec1130efe01ec03c81b723ba0b7418180dd0c2a1ad443341138efe04ec089809d00f601e46bd80dd0c2a219c09ec3050d6904ee089809d003e060c08bc09d00f601e407a8d7a822b218c08a8c0f03c6305208ac1e503ce316a089c1130005037604e809f0bce007c0c588530b220372089c07700f6477c14385cb05d2083a07ac6151c5d038e2d4807b00f20b7c2ea8ff280bb14b429440038efe017400180e317d6219a071c05d015616c45f58cc681572fac42e4085979a315a02ec003057e0074006801f010a03742c888670fea038c42f805d159225343d28ffb02e202ac07081931851017604e82fd00b9038e04e809f0bcd037604e809f0bce027400f818b00fa31dc03d80871902163442f40ab8b2201f4010800d00f6210c09184fd10520d8c1ca8c891976331410f843b063216e42eb40858c2a027400f818b00f601e46bd82df00ba1fdc42f88110b220bbc638405d8f0a027400f818b013e01ec2f3805d010a021c2c887f505de2032043cc6b0b723202042cc870b7232da02ec09d003e062c03e8cb3186e31dc6f4828d0fe9000e04e807b00f2000c02e86150c8635ea02ec05d010a000c04e801f235a19243e64085813e02745eb405d8156021c02e80d900060afc04e807b00f2021430e861f09d235ec5f5807d10a221bc42484c519aa0f7c5b7883a810b000c04e801f0b5646b42d580030c920212055c00300fa01e429685290c26187431085ab0c921f34042cc350d6a21742db883080bb000c2c582bf00fa01dc010800d00f201740428c0b186e021c2878b4b0a5a14a4309861d0b4a02ac6198363186a4642055c31908760e542018b6506dd021e04282bf013e008400685470156190404380dd09fe153c1b18afd106103765c780e2810f123c27c84e4810b000c010808509aa133c04380ab10a203745c780e30976154c5d440e39082217415f8021001a0d9441d83d5067220c41cf8cbe81bb14d429987f310dd021e03c8dfa810b027c03e801d00f203c42a382a30a5a43a4888405d800601f403d807900ba311c6468c2d19221444043405d80ba000c00e80851ff601f414e82a3194e067463b408580060214043c01d1ff601f403c8643053a0a8c888861d08ce1ad442840858b160afc00e8079010a1c4c79980871ff5021618c843b0b160074042408785060a8c09e8c450a2231f2042c76b06e501762c582bf00fa00840068079184e30f461b851108820c6402e83e50e363e0c1b9836f097e0e3c1ca8c3b1866020e25b836280bb30f403e8c3700f2309c288805d17c2214202ec63b00fa30dc03b8c0b004200341fe840318660d8465083648007162c15f805100fa01dc0368021001a01ec03c8cd117d61e1406e8087128602146138c0b185a30f461b85110442110418c80e31872000c17983e518820ff420191db18660f1c1b0400384421444164871f0e3a017436b86bb20e2045c08a808300061c1a071c051015a038a043cbeb0f0a03740558b4b01ea044c03d807d191a01dc609863b0042003484a894d06c6153c0438c88822702ac5a5863b00fa01dc010800d00f20b246068c51212a25341b1854f189e021e2138afd010d03d60558b4b0c7601f4010800d00f601e484a852d129a0d8c294854f0c422bf416f88008157027c58e8546810b18ec5f58b830f0a03742c58077003a01ec03c80851842315464882c9044202ac3868f9102763b3463240ab80fa335418c843b004200341b7838f072a03d466040858c76162c03e8021001a01ec03c8441098a02146288c8d05920884055837306e20c541c78cbb01eb37c41b140ab80fa)) (q (ReplayFast.packedGroup 6 0x14b461689c2972331b44d68741134e0ccc2ca892113a618946418b91129d320e2e38ee298db274c2638fb518d7141c0684c6588f614d45c9c5c50f223574215474193a6131c75e86d3061e044239fc62915f5165649086570caa3d047ef899f021a270a263c9d3163a14e44de8c6509d6141c28589b3116e269c24184c70b2a1cc47638ef513920cbc5d345958c621cf426480e117d6266a263c9bd18ca141c4d984830a16269c2a784eb0a72273431a836b098e1cfc3a087330d2e16547fa8ec7139116564e6850b134e153c5c985d10b2a31ac4e445958abe16c42ca4c6588b62e4c6368c65134d31ae6358ff498db11f42f88c6b88b23f3a632c45b139a26f41c7836b16160e3c45b84f100be3d846654b938b8e253c2e289ad17260264490808913a622dc2e3894f0b862724091816d1ec2269c62dc15700be303a5c9c551137a2e4c2a185c7129e17144d685c31392248463089b315da316c05d919298c30ce42418b9098b7198c248852917ee2fc25c9c547014a26f44e184890b8a26b42e3894f0cca14e43ee88b7124202640448b93020a04344cf8f1305ea0c144cd80f301c20ae46774c578caa1244022874690030ba44004c5588fe1572629cadd0ba62b7a628c64109c9313e1518a2e989b12347fd4c49869e2fba623c5370975020e023808283d307a42098cea963712445a586550c5213e42a08dfb1066466405d8b1b063a1384517884d1cca097c6f18aea962b260c58a4c45a0461572620c5651ff130f627280b9217530ee1288270987305642d9900704e530de15582ad04721c7261ac2c30d0f3fb45c446038d0e180a619c2e705860a0430a85029863141c7594c2d8a7644a214cc48f0976011c1b0802506420c7418d84e51e5e3fec14c800715c9309e12b904498433bec86a4c15865e3dd23bfc5d3211d0bce3bf85a6831f0bcc0c74c1388b243922f5c5eb0cd1303630f826304c21f845f74bff97ee15bc77f80110199180e2af86350c052c8e1a7918e8fcf0f543f380eb16452066228881897cf32f42008cba97c32e146af41e980fe104c69e81e91a952f663ca838497af004401180ce97a310bc29890dd084d111e22383f2968302fc79445bd8892139a165c5bd16820b2a040c08121ca0b5a2bbc2b50aed2f3612b90ff21112eee17485c7233d1f3651381650f992e3e01f821c862b1e541c442f3862a06741794b7995022d968588ad8831f0c54179819b031e319a597c6050c1e2ffa2bbc1590aee09ca58cc023001e05ba588ca270a7928b62e28e8a851b0a346fb8dbd03223392146c28d190206ac6cd4943867244da060cf77160a0bd40608b37056125062e382490bf115ce19c857290c7159481b4853808a450a2bbcb790aed213e2c186650f11210e75882188f9705643e5483586fa2f12414c62b05ce095c8a182bd06220aa402284ae90330c7486e48118b1246e20f3c4ff09cd078e0f38d231a0e078c68f480d8cca0c42404c62717cd200612483108fef171c2e6847e8d77015c35d47f584a2056c13847f3891e46923f8c6550a621fbe31591268f9b172c29547a58382465a3c2c24f1f6d1dfe30f8611055104de21b81370d6d1dae20b89da823b02ec08e41e78ed637f40f38dac8ed707a40f28da08d7704fc35d471f86360e1238ecefb03091a6622982310d311c6e2ce85a30c450b7e5e0858905bd1c4e21c82291f0d1c2e21984628e1308c47dd47078cf2118a381c3910ed91b5e0a681de87cf198c2fc40b388ae02ca18bc433062e0f9a039c07304423e1a35dc20716211a6602980a68c9300f475f432988a20ca22ebc40d22c117562e285f28a3300f4289c3bf1d61135651f8fd082eb05d427444d18502133e02280ce896306c40d18dba88cf134426586228827104c0f381e319d9104e67381e51a7d0fae73d8aae87ab1914271439f80920d921b9c0a90e11044e03b81130421041e008810686df00141b64315862a36c46ee819119590c5618a819f0326317218acd91035631ba179c2f31b3206cc62b42f3834e06a463f42c7832a431c7074143828605b215fc3cd00050a360c9819f18d103162428a2d0a250216062811a80072f44146800301090a365e881a50356064c63641c7873a0e4466141c5882614648b941c399b60e8c73340e39052038c41a41b5891e3fe209dc5c90275062e03e807700f601e40448d1919f60f7c086881082e714cc53540e388f2038a09ec35115ea1bb209dc53706ae447a08bc3511cb9044e006801f02e104260b5902a81c701f403b834f084d0006000809f0042038c58e8385212a02ca071c00101c621d440281170fa22dbc41d807b10de01dc03c87bd0112042440b81c119f6043408988508213027400f80791eee042430a861f020d045e43a8b6f107620143e8807b10de000403e8077001a007c3de8089022621441ef8d191632070440b8ac9022e14cc5c085c30bd645f40b98d20822f007400680d482272dbc41d87bd01120da404f807d00ee008403d8079169614b46fd911d0a4e21041c288490c4214e423e86310212205c0e08d1b1a320ffc77984ef0f5904261708d9c820f060c2d340e38002027c0108867001a007c00e8bbb10ea16cc23e885d0b863f3a06dc6150c3e1692034c3a317b100060008beb00d22cec5c181b680d302745f5807b00f2477c6bd86150279) (q (ReplayFast.packedGroup 6 0x4242438c00b1cf50996005826490d7002c51a47e180161f82432c00b20a121860058b1290b3002c58f4855801627623b0c00b0ec1211e0058f089073002c765482f80163a4a415c00b1d29029e00580a6904f002c7444029801600a2412c00b1d05208e0058e84903b18ac6c94815867223923fed15705551fe62e687ee8fd30a7407947df8fd6149a3eac5d121651f3e2e68f368f5718ac12b8bd88f5311ec4a047a19e3e2d1239cc1c10e711e6e2e88e8e8aef04347fb44b58b923ada240c5c51d6d09ee0058077209e00a47418279868e311a0ffc17f213906565f38c1a81a705942e590d080b3059410940578b92015629a8a6a80a7171439340178b8a29aa005c05300ae01640ca800b00b20acc36981ff002d006e68881b31821005e00b80590566015c02a87fd00330c1c153401784f6002e02c80d3002e09e414182b30f360b9c00d82b300ae014c0058019032a2b3c0c7401b8036404435a8d750c222fba13cc01703ff1e8402c401780b20acc00b87fd18622f5200bc27900aa01641598057054e0bd489981ff01a6120400d8017001618ac1738be5178e2b84516881510ca211c0678839096a36745ad87cf10b221ac2d883350ba6070479a40d3802e002c2bb88710ff225d45f2850701a51e8615c87aa8aef016415c87a88a1302240f8448180b220bc3d082b905761fa45f287d480b3358c5ea805904f71b4c1618279802e002c066405984f620ac13d850712ea1fa42998481104e016400d8279104a2f7481082c314d62fe47354279803640442e18eb315c60ba413c44818c7637c202cc27b00b21204415864b10c11206240827b00b220ac376832f0a662ba428489750bfa45343fc88550fbe16cc2bb405997b609ec02c881d0912208c2978c9d00b22fe42838aec80b3142402c4bdd8b662f726b1c871215a005c00580590a0a033a6a1c1911a85332e31385cb1d49016602c8053215d211e02c805500a620bc3d5884710ca13c41b58ccb01ee358a6cec5c70fdd366e2998e869b3314cc2ae4d95834631ea6c9c2e314591fd63b286ad0fe9363e24884869a7334e456a85b714f534e62da85b314ed071e0e38cdd1a7239a26c6cdc30336324a06dc61f0c2a186c31085ab209a036a6bec2350dad337e4a08d64838f337c0e38cce946f18443098509146d35ee7268e490b72382a6bcc6270cae404c7704d718c52432425989709adb15a409f8582814710040514d6b9a6e0822090c535024135968bf8a808957321c255437188860dc26afc2e505ad0c5e2dc8316980319142728c010c3218846a54d5d902619645864d4ba0824362679c23b0305127e32a8623093b127c24e802897c31964800820e970b2e145f08cf3080a359269ec47d07a134ce21089609a4712dc0684ce3a1ae338a690c07b1d410b4e26089c8810b0b4c04247278c521c9a68fc2e105ad346e2048a24996f32dc761403d807a0d9268cc9f511a213bc5004d0d9dba2722684c53519f711ec2154cf98c2a187c2d3442b885635742124ceb8b62157c7304cdb892a033266ad1a50c3a2902668d03d0d79331e0069176998303443e280cc996f438c60046618cc219748158565069643244b84cb59f2a3f4a659c367207514560868485087b145416643eb813a39ec1f5406580e2144421e806487d719147ac83ea9923154c648443f887e3e9a658c48f15f132462478e9d15f1323612887ca9917187c131903a844b082459b800281af20cc2a0855d08ee035a110c225044236fa06bc49701ae21342704b4d89562d3461d4c87969a09c2641c80b1bf51b5e30a860d0c36188436b4c6d8c3e185430d8621029a34dc8c285a698b7046c29440c184c603020e3c39b038d06d631481b487e30fc48eb4c058cae4682596c52d1ee518260cb8b2c862f0ffc18b43158c120c52597c535165d1c0e21a87028fe317343f8469980fa1a625f9cf4f1b3d2ef629691d28f2317143c84bb38152458a0e5c24903952e76320914a96af12fc5de4afb8b8e2bea512c52f14491f16247919881bb195411e87c5003607d40008bf300f22d5c2a98c050a22195c1838bb30cba01dc32c918b041e3ef406e8b9c975b19145d640c384c6030a616c2e9224130663188ef8965b08fc5964b918cae35b2570c62b15c12bee17490fa95d30d4472c4a2384c22ba24e9c4451b8210aa4e8c2e1203525c60228970939b0334068804715d9272609691748087010c18e841706c1270e11b89de83ff184c0ff49bd88e6170c2ec837b1f2d0c56308861f0c2e0c524d9c5350b9211dc1a78424847308e40c4460786363d7a14cc4fd0532181a434c8690c2632824d6c6371b99269e31d8eef178a300c11d8e808e5f0f6439783d6933f0414294499b8a3a13924a7c17f02a124861298b58916f11642f14837888a048226fc37d0c82123c26f44c7898e27423eec5cd14451d062af85968b2b311457c44c7916e131c63689ad0e82269c49085950b86171c4e4894f011205b404c8f6118b51f6e0ab8c0e8b2b274c31282e10cae2bec06844c793a618944cf8c6d135a1d044d384c70fb61f744908595136614cc2838c830aba116c4ba894f08ea02647b08837139a266c0448b171386029c3f5817900be0bbc60c810d047233e24d9c9d318da26b43a089a713660ccc27984ab0e623c045c88b1d13792e4649084831722) (ReplayFast.packedGroup 6 0x95c2684bd595922f5262bc62918ad406680c91408f9b1ecc3e64bf9a3ba2fe279ec0470ee902460098091008e3cf2856cec307ea202c770509f808e0d9247bc337066a23da82bc62b0196415a84ec64106fa123c27d90baa127188c10384b3224939ee5b78e7aa123422c3764c278c56123c3e280c9184d423e00384e99dda2064274501b804a0e0480d508d85de2482845c3431c993ec625d84931c993d8e27f8fb099e720d46798f62859f094c167508991b2408a7e8c00106a23f447c65079869e476429a85c90c2e29aa838c50520db2bb45798491165a3b0c1a183f489bf13ec26f40db8c56000406d486382d2218a06dc0db06ee28d2835c32f213d3ec624b85411f612bd62e48af4a09b3d8c41a823b2099414605d89cca09b11342f1504586a240a2217c34d085d034e17580d29893183406d4bd18b8611e4591834f18921c647f3856717a1410642385f6a07b187c12d825d20771f845f74b63890a2d8a81bc5570f1d3e2e2278f8a9b27112c12c8d92a06b009400980cea0473d5c27350218c820df427d901f891e30f280dc4992175401e310825d2175133e1408b19099d3a7623e8e9c9ff339a42fb4823a06a208a7fbc5fd0af10b2e17082ca906b190441a4e2d8a8216526b6c1051d2134ae2e382eb0cae1cfa664c067067d32c65fb8cb08e4f17343934cb98aca3eda57ec6291a5501a60348afd19720e9c66443a3a1b632a41d18e2c82d735b40b54ff599620e0461e4ff38b92037a7f6c047019d3f7e2f891670b513f5e2ac8a6a9fa305840b488250dd93f061a491d89ee72cdc7b94fbfa192033a7dec565178a0c6c7dc4fbb89363cca788c5c91e213ede1ab91d89f4f04148db4f9f8fc214f272cc8331eae39627cbc3510a0a1bb42498fdd04193d6670a8f5908e2178a7c9c4ff10662cb41fa4f918a763bca02cc5cb00b1320e29e85850c3a320a7c6c0010a7a3e1e2b385691c9932562e58c949eeb184430f86170c3a189c2148c369ee70614116820a9ebf08b41254f59a0aa14f27a8c1810bc53d3623e89409e8b13fc8174dc3817202ec6e14f439d2a001a059c0b30be13cce322911a9e53019c035858495eb0d5c57a91a49e273e342134f11800216141a4886a9e130004684d12f128207d44004cb788de17e25cbc567196d11be23780a6931326242e28b971a11207632b881c9e0726242e2847b1e9a34225cbc5d1172d3bfe29686689df3009c009816e9dc337ac2288ec29dbb10a41534ecb901a17ca74ec0011d3a366a764c257057a450c33b82a89d8712442978c5b98b602ec2944ebd8cee3a8621482ac9cd31764734481184be0bd44084e9d860e1d842fb48119eee2c1477e88109d2b356c5f9447388e6029a17dc2fb014d3a4e17482109b4336842684e8fa2ae05ea744c62b201e4232726c0cb1c993a1e299861d0ad63c6c1b08af89d0b097c73687fd05bd37361058dcd041d3a0e30e859d09d126262e2898899631f146584e7d8002171423d8e7b90723ed2735c7c509f232c61b08cb09cd3176c053472589221c92733c25f05ea3c0c7bb4e6181d6300272cc5411f7d35d66ba8fd29c9b032401442f38c8608bc11882f29c93455c1584df982fe4442392c6290caa01143924da181720ab2061c0c321d5321e2418c87094d352e5a08ff89907198c25d4bdd8176033a165cacf17b90a4e54089eb1262288412982ef0c6629dc16586ff14de2eec64188f512da299c0708d4b13560adc14990589a97288416589310dfe29bc5dd896d092214cc53f81c1232e1bf434e8df88dff0434305c6ff1f8d0b2e498825305de296c16589ab0c1625b46a582710dc61bdc3ac81c114fd182e16589ab1b423924537852d05d219542e386690c160b2c4d5825305de2ddc37186f71f8e1d6408281bd0a52072c1ed815304d629fa165ce4914de14b432a825305de18ac1738a6b145a36748af909314a225b453f81c10ac2465c16586fd0ba2025434a81ed1f3e102a724c2530c6604342428fc70df61b2c2b08a7e9c5f1bdc3ac4e238b8a43c22cac48f0a661652707c4f91961165627c85948dff3e4c37f4e0b8b8a037a6fec1bd03952bae27384e107022baa6fcc9dd01920f6c62d4de98a6a1fe26f1cbf72065373602081709b9305340ee4dc385be0ac26e0cefd056136b620189dc84d709ac374869d0fab1f548974da1856e23d26cfc5c70e7d267e1ed899e9b2704743794b9f973e2d4a6bccfd3091235d608690789ae31d6c33f90669a57123c6134d29a31a2732693c15502ae269260fcb85032a03dc6958c1d983a10041ff8d26983b388c2028d28832b065460f83ff080a3072695cd2b1c6a100c7124d6799c203dc6b34d639e8a1bea6a5c9ab02b625b2690c0ed084d002e0058d709a3b002c6904c018016300224fc00b093d1276005849c9967002c6a54c9d801635e24b8c00b12e11986005866093a3002c4e843eb80160faa64ac00b1965322e0058c8a83eb002c0fa4b1180162c42606c00b18191f3600587cc9683002c5a04c4780163722613c00b21151f9e00587e6979b002c5e6475180161d42384c00b0e11306e0058f1097f3002c8ea4be780163252513c00b144d2f9600591be97bb002c80f4bdb801644b25eac00b22a52f1e0058ec8963f002c7dd4b1380163472574c00b184d2b3e00590c4946b002c73e49d98016)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e765818de087e73d841f9468799c236ec6fa81a30c9a38621f9c3f30d0e45ac56f46a59ace390a343c50d05861a1c28682c309d60fcc17386a50d6a2e0c309860f0c2a1ecc267855b02d2435c89580cf017600942ab8551071214940348a6d125a295c3e38a1c8d4b0fcc53e816305ce1434161879d0d6a2e0c597835d019e00942ad838900d10f2e4668c1f13d90f261e483cb06210fce17386a505660fcc5868b890c3e1dd428690bd1676011c01c853d17b2246a07accf901ea0dfc2f14b0d87e61a9415982e70c56143485e8bfd01a605a486b8f6107d209dc0678025017e015c7788b0d071234545404b0d8aca2c3462483110796283c87c901c989312bc619c24b014a08c480e4bfd80ce0fcc48d86a505662cec85e850d17b335946b34b3b85ce03cc12b8b38964b15ac2d48ef706592c460348a80952f095c51ac6431d411e563ca8ed717b11eae12b862b0f561e5476b43f38d4a0acc1738f6117062fac35a8615050238ec1f982c68f67015c72c43f385ce0acc5f58eb30d6a183c30a8281008a033c05d8b83004a38ec30886130bba3d846c08b250aae1544535852504022c64125857f23b202941f985a38b4608940ce80868b4706cc0cd8d8d1bee16e46f741c797e60c02043c08718ed01a603481c6892b322466285b91975103e5f98310844b335c64985b919c903c63528a970a6603c42758225057a3d842078cab15f21864249827d14d6320c24a87570a9f2df46b044958aba0ca471a440f89d60af407985331ec20d6c8e4827d0192103c6b28f110f65103e1878003028e08240f183a3914613c44bf435b8aba1b7422a871e844b0894275853305ce3d841d1833f14d60d6c57c862109261254140882f0eae35945be8cac86b73d848b3835b1aca2ff465642258f5a13c442440f18d4a2a5c3158a35057a3d8461980f119560864411827d04ea103c6f48b8f044a31242248bd917b6168c0014225967608942268e511c7d103e0788823019214cc0658b1104ea3d84655821914d618ac2e7846d081e2cec624875717b2009c249859f0b4612ec146854f057e0c0c5938d7b0ce2355a59dc38b1891208e15e8ac916751fde30e8613104503c67b082bd2392032407887f706ae1ece3d98ca2896333842588e188fef14cc7b08d65043229ac20d85cf096e0c142a987f7089a392a71fcc53051930ce3528a970a6628d47b082bd186632ac10c81c714d609f413a8e0d205a071c2228e35861e197c21385cf041238960a380029c1b0af458583151b32191c7604cab9aca09f47c64c33986632aa6abce7f1c1a16e47394cab9ec212dc36e4ca9861e000a1c8c3e3071a0e441ee4ca392362524562899314262a4402f808901c2302a51ac533074628d43ab91670926156c25d4a359ec228d4624c55b1a2928d67b0833f0a6629ac1ad8d650ab6390a1adc2e70afe0d2c1ad8b890f12112c51a8c49036d0e8e7b083a3186632166548c85076a0e9c6514c85995a0ea47144c3386360e1422a84b71b312af655c853b158d2a8671f8e350b72381254bc50722d528c617383c9235619321d1c3a3195a38f41ce8e3093e7450c12b8ebc91d315ac2b68e4c8d4b1a9427590bd161230cc16180f30a0618ec2ee8045019e00941c48f6113e63ba46ab8e33195e130c07c88e893e727cc7128cae93e72a842e984ed15791a964f98a8113e6143448d8ac515522d1439d86a5152e0af45184a9792363d846554a319426038408049f397d627cc47989e914ca29647d98b4493e72fac4f98a97120a017c5188ab70b6e3d72518c2c305ce2f5c3ce90d712fa077451881c11ec232127aec3371eba211254bcbeb13e62a5c5a2873b0d4a414a54bc48305860b9c4678a97094a42ac48787690f3a1be486b88a10f4a238254bc5b5152d42ae3188ed1152f2e0c48949f3952e23f416180f313e603845c185dd1542355a829c05f02053cf65bc8e469c5707044bb4e25875a0e8471590b51c65283e05282fc922f245c5074b398502011475c459d8b3a0ab248bcadf0586245c2758eb2922f142c48b4ac19c66377c2c88e46954b0cdc8298ec6941f283c56f84eb22d5283e5528ade922f245c1618975167203cc50790ab158132a671e8ca9075e38923cec79d02ca3cf2552c2c31d660b0c5bf850717d6283c48b8aa5158229f424180e1094e40fe39d86a50203017c0804e5985860b9c35a8615165e133a69ec2c317052c6e23b8fb50b8a20e24c0caf9229e260469e4af39cb22bcc58d483f8eba1dc441f903f21650fb623d83ed1f692bc62488af1063a14a2893cb0f188e2f9a88ec5fd0951084603d80770421446e3b78b1b9636383a2cbc5630ba6165a089c5c700f6044a87fcdfb106615048444fe59fca109a87ec11d1dc92bc62488af11bd543ee29981168f9b0d443e650f1a086001a874c1591fb5436e51a8280a1b315940da4cab80be32aa86bc2e317ae0964225877902d22f72862c03f17b942c630a90069feb1854803837514693f06320848f09f23fd21cbc39719593e1e520813b1f0d1f3606480cb0f991ece3d985cb222a0d9c7264b978aca2e5a179c22d05e53a0e3088e8298db1834636486b9afa21aa0ffc56d03fd120623d848097c319745f04d7d8ace3f02168c2d11af942be32e8659042600ac1084bad804a2eb214cc63d05312f363158bcc89a3) (ReplayFast.packedGroup 6 0x18c14282750586383403440f180c60acc078891680c73d8403143ed9ace03f407d8c3e844b455c15341f58c2a18840fa818e80c70894031818e844b018c5c486210c3618548a181f585ce18ac518851b062103d65818c6e80c703d4112828703ea0a141738063096e1eac8438f2b07d9018e1738225079207d4142853301ea18ac0318af915da184c30c861d0926140c5ad8fb9071212046c98292890301a43be82c680c707d417380f5050a09dc06480cb044a0f2414380f30c56141c256848100c605bc77c8ded0526051432b8d930f66154432382cb144a17648604795925a23d2031c53316b6018c4f544818ab63cac299848106222fcc5ad8ef90b3f01a47cc85f68903156c3ca824713be0f242ad8507090214cc6ad85eb079732142d183ca844b07d4142853301ea0b9c0648f2b044a12dc1f6908716b60d2c10c8001105d0fb62e2919f07d9089614280c904ae07d429982e7044a2d6c5d3860f18ee43aa112c0f5050a089457c861313e511b65288c1f11e90e2e48c8c1f151d0896142850703ea0b9c07a8f2b0902032442985330c5619dc77c8ded152e2c141c48d39215a0fe42ad8069058e08642f580ef11d107d607a8285044a0e2c14387ab01ea0e2c142822500920b9c31583c902de12cc0a28c311aca086476a864703ea0b1a1c5c225050a14cc064838b0afe0d2c4178a6b000208621c5c28501ea089425b8b090a66421c33b8d65152e086485a85dd14d6106c36e8b24844b0a1407a80c91e560e2c57c84930b3e0a1c4178224850f2b24143422595f2124c309861d0a0614cc30c8a6b0b3e0b9c1e48fb9071203cc57680cb02de35946f68c7b0b9e007c7a5846d05960a4c2ee854716fa0894466459f95f2184c249861d0c322bb429982770192032c31580c3027e3b5c2a38c5500ae05ba1c5c55b050a30cc1738533095a141c07a8f2b04ee0f2463d81610b3e0e2a496c2b913d523a649688e88b3f03d40ec82850a6631ec25a80f305ce18ac2b285810cb2188c63f8c1d0b3e320477b8231047a0c42640c32d1c9a2cf41634c1da18223a42d18aa1183a294263fc62b01ea0a142998c7b0aca160432c8c8500d211142cd8c7d8b462b7a0ecc1d903ba02945ea43cb87960ae448c4c7b9aca086453585cf084e11145884c33850a0b9c256850701ea09dc2ad8c331aba31dc1c5cb110716029412582c698ef3c9459a83109867141c77c8d650cee2a5c1c485dd00d22c962128f3d1bee066c6724a4f920e14ec48648e9949e307c47848b7959206da3d5c16105a30d2c72641f582de043c0138c3281eb07d48a18b8904b603d40c3818e81eb07d45c4825b0c360b4422591431bd231b407a8b8f041103d630f86150486193407a8fb883eb0a140fa81650c5630c469c821918e608044068f25058d1e562228068884b3ba453e41f5850a07d403e8445084a2eec12485c710023b4c7f18c1b0be910960b182e702ba01f472680250c560c744128af90a0e23a40b28d65043231cc5e68201101a0f24860823d164907d650e8c7702c605740b2828505ce10943ca86590b9a2034663915b06c220945e6831b079212dc2d481f5047a22dc6cc479582ba0a14173862b18e60c447a9807712c20d1c726442598ee058c0ae8165050a18ac21286590b9a032413b87ab15f23a1c3098493104a1e5476b809d0bc616923d5c2850cb2141c2ad82e7019212b43d58c7987920b1a3d5c643179a1eac0348830884b31dc0ae828505ce18ac2998c7306222e0430c90f515f23dc42ad842498ef0594142862b049208045c18d65043231ce2998ee298c731ec63780fb1855163e2c78dd901f235122c7c0fd01ee351a2c6c58d0b1e1644719458d9ba616346ef4c49989231e41d68de498930ecc1d28c7297fb45540014b039ba60e746eb47e98fd23a3a1f9c06905250a167b0828507e630d428690bd07d22c0c12c844b175e0c3c20f858900052cee2e18ea515cd2c0e1f9828522862f5c61a8b3b17fa000c1f9828522860b9c5eb8c3516762ff41878b030b8643425fec1dd217a1434326818720560a4c711809917bf34143438bd98b6e263259dc1cb230a44ba20fc94115f6107c6ce4b03850a30d48a18bd703ba42f42868b0305252c3672f8e57076a32fa581cdf50b6e28f456b898d1222070402f8c8e94db091c18181d91a3d295e52b8bdf18c6065c6d44a579b9636546cb4955808e40d41b145ef808e0d8a168c1cb10020b445c4428580ce09f45368b0322d60fcc17385ef050a198c2e184cf04b2096c12b816f0526004c257c9550db90a162f78b3b14da2c0c8b590bd07d20fcc173862b1faa17e42f889df060e394c52b8169095e0a9c1428b0d0dba27aa586cf9916520c6c5d34a57899e096c12b816f0526004c7cc86dc8bdf29b4581916b217a0fa41f982e70c562c342e185c50bd217bc267835d1d96188430a825904ae146c1498cf914ad2c365368b0322d642f41f48fd696070fcc173850d05861ad42ab860f0c2a40442674a6d87e60b9c31589410b8e2874161850d217a0fa4752495592aa0e1252bce631a2928765a18d0893db11146ad492d8b46389a112c225195a30fc671828913f9233663f8c7d18ea320461580870b1a3e923cec79d18f51ece0228ed50c4625c42b3816e8f3b379c1d48df2850b1e741428e1d1aa10a1614482851ab1)) (q (ReplayFast.packedGroup 6 0x2cf408f81491dda356a0a4c60f0c323ae40ba406985ce052c031861b0502014c5bf8069010f059450e835a80d3018c32a860f0c32014c7958f431dda28bc0ba40638296014c17380632286214c034864504ae18ac6f48165010e134459c849b02ea0e8c61b4087a0ae383a034c2e7029601a4188805300c6191412b8853228618ac04382ad027e05248738565036a3efa0a4c0632286014c322814b04ae021c33b82ac810f0b9c02991430c8a095c429862b1672123c7078ae51daa15f40b7406980a6018c32282572286052c18380691052383c6f4816520ad01a6322825710a6450c173862b09a23efc59c801d055a2cd42b28e83074e15145ed406382960b9c315806300d22cec50e82e7029601a43158063145a07d41888149145e014c77c90871c1e133c31086150c3e09640ba82fd141e0e1c11e901c80d318ac1738063145a052c0298b7f0492091c04c82871462211c517854508ea1654034817316b6058429685570706139c753845722562c9c236808716560e2c55083b3074a1252043c37f0336021a0b9c475145e18ac5168b7f210e133c310861504b2212c0ba81d7052637ec7538457079501a60a5839480c7052c17381f507920b1c0fa806902ca058c6f4862b03e608046398a6b0296014c5bf82e70c560c1c75285571ca6018c149406985ce052c0348c7903e9047e1688e0e80d3405c0fa804504ee0a1c0a5805305ce28bc5ea806900ae07243f2811f0afe05cc895411f96fe383c588811f019d01a65bf84cf052613e46138c91032a01a20fac14b03ea2e221d4c2e71e56103c18382e70c360a043078aaf05523b2400380eb027e2cd43a88ba6874f095c26741c98c560722034c6dd096e01a21d1c2570c563efc59c859c872b2e240c7825b0c99065680b8ef9070d021e0ca808686ff31243ce435b9aca08620a5c30f02950d2e1c6839504310d1e487833711f90cb625b912a845b08b45d842758a8a211a043ca8d13de2a3c0bc8086829709f40a540638dba1d541d48063076e0eac1d88cbc83bb34545be8d830a9d07260b085651a95052e029862b0296072429a80570b923e1c7f98b810c32183c30b8bd70a560d6406780b909d2001c87a8c048393052c15e8053039213e45eb912b205a140a0e4c2750296208c16182bd00a628bc5cb91070a7a160c1d3912b0cb236641a58c2721c61b74540414b80a6077427c82c306b6359410c832d1bd20af4315827512aa0c142a88a2f0ab63cac2138003029607243208e8308ce16920eec2c306b6359410c832d1bd20af4029834717ae40d41828a2f1e56077454b84970a82138441941dd852607740f1837f0d0d0d1e13a805510460b0c15e80531c5a03242ca87c51c1e2bf408e8545068e106c1c386dd22020a4a196c32d05860d6c6b28219171e155c53583a30b9e35ac00143a384ea0af47128bae865b0b0c1ad8d65057a014c196835d145e0e8c14983a70753018c1d483ad074a33721d4ccc30766396a1d3c5530b7a11fa1d1c305057a43fc54b435b9c46208c15e835b0ab617dc7fc8bfc86b70d6c1ae82c3057a0e8c32b838d07d208641d5829287470d6c5eb82c3057a014c20f8b8f21fe289414981dd17be0dfc0f183b702290dfe4bb84f311450d6e15e805305ce18ac71685951c1e20641968d6f14590cb60298e0f057a3f04196414b828e061c0a58d1f08ce0fca196c7490a050a1621486a481e315947ba4063961a018c1d383a919c1018e66c83af1ced014e7b0806304fa014a04bc30f1c45014e1968285096e03c4142832d00c6208c15e80531282277c1878ff9125a140a029c053050a0cb4173806304ea03c4315853310460b0c15e91c922ce11d42eb8afb0fb624b439f8b5b061e39342f48207012e0a4c3238acf06fd025e57d8003028e15ec1db81150745014e031828505ce09d406580f10c5614cc15e832d10460b0c1f48053125a1cfc5ad8d9d012e393418d848106b63abc5d7829289030fa45ad830f090212c40a38d0517b225b2240c3e90bd21df42d48d3909610cb6031827d01e2018c41182c3057a0a14466832d09d614cc57c82750c26186430e849314d636742408293122e1624654448189d612bc2f487570b4a34e42a7432d850a018c41180f1119a0b0c15e862b160609d43d984ad065a0a4c32b900f0ab61204323913d00060c0c536814d1a3d1206411830f1ff10dfe74485a8865b0b9c078862b11d20dfc1968b8f15f50dfe3d9855b0caa0a143d984ad00c609d407888230c5601a4240859f0b360dfc820432d81e2018c3d9832d0ab6167e187859e865b018c07882850f662c243ed87ab019218ac3ed80cb095a09d44118c47065a166c2ad8b25861e17da584c4451fc601a23d9c063050a2c0c13a80f1057a208c46682c307d212ec6ce86130c3a124c3d98293122e16247dc8d391be9245e17389168f671ecc68a4b038a660a1254bc11d02f5289612c82e713e704743bc49179b1e3b92466c9171199277e32a87db063a276c7678fb48fb72e4418180068af70cbc0298b3307461f6c488888b11f2055c0448c0f076615ea3edc05f09e22a1c49c8ab901121f6a496c2e700a61d2425c8b5a922f170c2b4852a91d328b43c8847b088a0e42466c5c30a56159c72640f181e2018c1618a808f671d5c25747ab8ab6120228dc1871951140e0c380028903) (q (ReplayFast.packedGroup 6 0x12d262ac3510dd9314607b8beb0ff91fce27c87f2989f2c2c2278389064a148a4d9cf0d08ee26cc2e4834f1f163ada619c479069e2c8c82a837917a12d063218ba720563ef4024915082eb05d47374a37857626ba402c9510576228a3fec9cb057624421d1c315216a160216cc25f0ffa0b620d0c46f2101058e1a4835910e103de0d0857101ee007c006863f228620140b740f7874603dc0d08257056628dc175878902c605745a08b2b18653126175878902c605745a0825718672ce440c805296570bac5954a37874603dc0d082570ae20acc51b82e7099d28de3218257184e123c3e284f9146e19747ee87891df2043c81282a91e563a521d1c0f70342095c31f85710566450c429805305ce3f7451a818102fe1d5433b81491652209c1d1865522da2524569810d14910e8e81a86431bd20e8c1cf83d280d318ac12b862310a601a207bc1a1056603dc60fc64504ae450c02982e718ee0ab41548b3905f214cc60ed1c5014d301601c818e81ef068415987e30566068412b82e708523f74029863f0ae2133c7a69181123617746298ce501ee35a23f1d14305ce31dc76e805305f2209c3c9cfdd092b141424a4755943a19da2e0c7e305761eb2276c66d20cd06be785812a83530bd43aa86431ccd068631f82b317fa13b40d08f090b6e06a40d7895113562f542638e791342158479c86db0db21b1433f8b210b820cbc1ed88150f221a820d0cbfd0566287406882b30f2618fc27689230a6625445fe84c71cf215845b6875b0eca19fc35585c103420f6c04489af1803171467d44ed97fa18fc15984ed1e120aec0ac85b3035e228c48a86431d5624644718f390db61b9c61d47f588fa1fd2276cbfd0566287431f82b30576228c5ea84ed11c50d6e1ad872697fb18fc5fc4b2985d2097c5948b0505ea190c59b822497f3275415d891a97e70aec47a44a5894a131a31fc63f1f412fa65eb8bdf97be439c7504bdf88520aaa5ecc15702b22232276c4ed12312f5675586450ef92f3613191189787083c10981410db91f7e2a183ef0fbd07a608a80f703d12a8628389748e5f2a843974b7d8c3a188406146758cea2bc231ac6350b62211457f8ed08feb20e48a744ed82b61fd2252c48309da12924e9c44513a610b25b7cbc309752cee0a691d096670dac6db4b2b8f120574022814900a5167e32a859e8933126401447e7968230043f38c4f21e12ca617a8e84964f43d469b82a896370bd473646f599b61bd209ac3c71c8504c60988d35026a361a098c12d0262354a588c60f1db10fc66f484ce81af0fc429880d696130d34584432988ee0d346cd86ed06523cac213499f933e2772586c1531bf92c261748e8d0dd92c0e0e880a695fb11ec5b785350b8a17d421583ef108d205628288148feb1fd45b5491789f2150448b4af3971e4482578c339095107ce47b81f2954314143228e0f0f8a0d0c0668023003a02e41ca83eb0a8a029a54bc4f9196129b678d916f097509de13b816c8e8316cc3a04a3789f22bca518cb6f1635289e2978af0944b0ad487440db84ae036a502c2572161277e83c805293b300947dd47518ada1d4209ec5c3027909e62498278930328dc65049558caa3bb404d46618cc22e9a4a7c4971f2509ee01f827a80cb04c4032492d84ce370a130c2611915245e2978d2891d30b14406484b9ca60c0c42548cd8ba244c2425c209218a0b72414c1d317f20c0c10448238112341a40cc37d09fe314240acaed13011fbe23e852d239d1f9623e852d23991f6e0758c368f67097c72482d88eab2c147bb8b370ea91eae502809a8f3b3c6c79847938cae097c17082f50f261df43088ae48efb097c17082f5160a162411247559dfa0a9a3a8c261129d1c5e2478f1b0e2d1cbe3e2848f09f21c5e5fb8f3301991b7617a90f4834306840f746a584922bec01b80028d0f41ec5bb42cb97ee42b214ec6450c46139414e800683ab07541654637a09a3d120f6cb2706060b5a0d0c1a103d917a629685248b7b2a0c04489768b532ae45638ad7232a2a2a101c2070405167e24e8bcc8b3b18ac3a343b590aa0ed22cdc5c30221160e48683df11f115ee49d8c75031a32622a7ca8b158e0f7c56b44e99ae22daa271c25905c643f2101ced50405138677c839e89630f7c7d640598492171c175816500b234cc2c244af8492171c08880528943061c71d91aa892b0ebc6cd448185d60a040ae8e4c88db11b45008635141911b631b8639157d119e0868d7e888f25fc0448a8687e705841f9441f8aa620e21f9ca2720750f2e23b8446876b276476243afa17e1cba031c0631521070e0e18ad687572f5c4f943a992ee2a0c0448934874f15e4590855f15b50e9619786ec872b00a45a080b909c50e1e10384a0870700fc0674225844a0b621b1c02100fa447c215847906c50dfe2998af91e361c5a17eca7f14a20f7c53741e786ea079a168c61506fa401a11ec4b712a907d65948e630be107ce473881511d9075e8c6903318b507260658148838728f40e0898c836b16c44894195954e38ac515417583860ed45f48ccc82e71f440e088168297155c3f74149904a424208fc6551dfd021e053882706f60f5a034c8251f7d018e19c8aa880a73d840a5805305ce2dfc031861b0502021c03482e70296018c30d8281008a19540298b7f07523cac207835b02c2) (ReplayFast.packedGroup 6 0xd615f89670f5600d4530815502d628547e586e30dde0d240df89e486930bbc4d6416b857e259c0aa8a6502d6297c2e180350c4e09a4530865705c22e045338beb13ca46d40bc873f0a6a259c4948a4b0132022458a8cfc857f299c532816b14be170c01a8a6117d627948da894102f23ca417885591e6d05ae0ac87ab02d6285401a8a6104cb157c7e581eb8dd21a042d9857482d700d4530855f14c6174c0ac85b30aea13a43ad81bd0cfa165c58289e4806b2994531803502d6297c533863b00a6116c1248df1134613ac7118a5302b241fc525403582d6297c01a85d112ce014c4d1815b037e27941278a670c761eac82c86e90d3a2994531853f21660cbc1ed87911be2292c4a18a5282d705ac0dfcbeb14cd05ae53280350bb62e9c0df8367030605ac7de41bf93ca40ac0a98a63174e170c4b381bf142a1e9437e80951e7208fc5738a6722ce269a0dfc03520562e9c02485d90aca189c410865703d60d240df41eba0562e9c02481eb06be014c79141eb8cae40ac5d38049006a170c2ec85650c4e208488a81bf84ca0e143fb862302d718ec533403594ce2fac0298a65006a2e9c2e1902b009244bc0b58fde806b014c5328a6708b6297c53389e50c66268c0ac8a630ac2093c3d5881f103644bc4b3816d20b2417c37486e30a7e025437b864f0f4a285432b82e112520afc0f581f1037e00d4044848b149629742989068857f08fc0d885f30bee171404c82bf079a051c08a47ab80d20ad44f247899d0202944b1408f82aa023a3bec00d1d611c8e8b98e990ab918fe49289571fc227ba2e0c5c3201a17c45d0845317de2edc573919b0b86189c296878e8b470bbc471459d80a60b122bdc57b0362067c6e3457b992e066463844c594f6174c53f449f80920d446f640b381660f4a239c1c11e722914833440b867238840a98941225e072c57d845d0ba206f403f90670e46102a112c627044910be23b842e8883228c0e088e286df0df43208c3c83b31aa47a384c508820dbc669418d83b211cc24f818d0af6130c615449f98be130c61444739276068c0cb8be283b307642618d3f1a8630ba207c89911260f7c44f43f1828e3944104438b95f209fe3098df0844b172474541d98af636920d6cbf7071105ce0258051194905861318f0e8213470c45140f78c262df2055cdd30882376a034c069015600040068ebf043103c60b9886e81db003400f8b43021102ae03480ab003a0acc0768beb0b82095c17380f121b21342078c06917d6170402982e7001a3afc000809f013a00741598b9509a214141f687ac81db02ac0348021003a003415980ed00a60b9c75f84d10a0a14cc1a88117041903b60348beb0b8102ae07b80ab00d30acc076862b00d203c40d6865d0f1201140ec816100a61954786837d106a13fc3f341d9856603b412b8069035a197430c80f100a607645958b3910310766029837d0c8a19743c48617008a043c2d541ad81e201a407682b3035a1594574884e835b03c4034864501da450c429805306fa06b42ce86771a2d06b607680f100d2095c61382b3189106a6429816103d22ba20afd181043103c603480ed0566307a034c0ed00a6450c0af8257056628d40c080690eaa26f4053406982be0acc0768257146a05fc8a18fc300a60b9c42986430c5606a48d480f11e1a127c0348ebb0c32357420789db013506a607b82b302be2e0c56c415f82be1df407683f104fe06b41598c771dba0be4239830715cd057e2d1863f02be1df415980ed035a0e2c1f88ebb04fe058412b822518ee3b742ee81d905f2209c59c8fdd07a6113c0d442258b460acc07681ad071618fc1f8827f02c218ac2bf82250bba411c08f8c771fba276c63e422584ae0bd41e782248b47168c0d680ed0566095c5f4860f00ad168e0d685c901da0fc413f81610566168a3bec05301d9168e12b853716222f7a1f8d14301d90e2e17581650f1106b607682e700a6214c8a182570566426463b8edd1f8610a417c82f5055a209c307815f099e2f5c81a83f106ca28741e985dd21ea113c7b682b30353168c1c5415f85661f8c076414f82be06b437640ed81da053c84c82b3143a2fe20a7c0f705661eac5bf87fd01da172c3be82e90c4e047c0d480d10b96300c0b3814f034e03323d5c0f705662bdc3fe877d0c8603b42e585650b023ef459480d1029f06042e585650b020ba4313811f18e632e40a789db054e001a3bec0ed18a2172c31382b31e522bdc50e80d118e61cbe62985dd07f5159e1aa8345038e1f821f5ca3711f10f3e59b90e705ad07a6313861d0c2e159c0f442a785d20c1c7b841e98c8a21c43ed8028838f03ac0d383eb0309057e2e5856902be14aa0d6c61d1c2e20920d3c645179903b60d38c5101da06b427f81c708fa41320e3c83502fe0df431383cf1eaa39843f041ad81da069c62880d10aca189c3e28e0f091e1fcc48b8bf71ec203345f389db1306001c1838b9081db069c3218c5105662ff48158b41174e260c60690ed0fc10106076800f008221aa0d3c2b3034e1cbc06841a781a214cc628862717fa170c09e8f6118b602640d681c7034d06b62e186270f1e19543d541a798a22fac5fe85c3027a3d8462d809905661df440280f108522e9415380cd166e3ff4011811503d2061416581a7035a293c05285471b55316e23d83571e56)))) (q (q (ReplayFast.packedGroup 6 0x49e4a28041141a035c4e7891501822b344c78a8d01123a440868a430cae0b8456e85c30e7e0342060c0d7139e263c0208a0d15b60304521891520e61b8c37b87a4818314b432a82e10181035e020805305ce04f455f84ff024e2b5406b8657044a05ec29688330a823d9c2ae8ffb03ce3d920bdcacd00a604f455f812715aa43ec551898f128a0b9c06b8657044a2a34044817b020a04a435e8f01204e2b6a0bdc053027a2afc0938ad505ce035c12c84ff10ce05ec772820f2202218441583791cc9083e17b854510b1035e029813d157e010450689451486035c37f8acc81af13fc6fd8541092e035c42681e71f2504f64c78041141a04f4521825305de245415c8b590de21be43d28ada827b010425e864705ce014c4338259027a2e2402286f3017604740678bb50392404c62b413d8082283448a80e1056612f456e813d1546462407f8b44827b014c09e812715a9077e12987a505de1bec3638b5882830cbc7078e1281832d6c56e408b931e07044e7824f092242dc7d586fb0ee6267c1674041928a0104546808b0dd61a7c0a08fe1131d022e0a0898f0182290c04589cf04a201a4801414195ba0304521808b139e251403489151fa61bac34f8125020a04345668bbb15462f246fd8abe81172b74020808b057a03042e3880102820a9a045d143057a0b9c029886715ba31dc0938ad5183e166c1838edc8083083c33386650182290c56d808b131e07044a28041139e077c034815521be2e6c4af86e90ac2041408680950d3a2b5456681ef0b7e01fc1ed842d12de0d645da420f8182290c56d808b131e251402089cf03be01a40e081551736257c2b0810d15aa2b3432a82248117251402089cf0116173456e82e90182290c03482490396083c0a9807f035e3f2a0efcadb0ba2314c0ef898f08f63fba0efc0c1148601a40e081551f961b8c3368e2e8083077c56d80c114860b9c15e914302a60bfc6298801008231dc76e86451d910bfe8a182bd05ce18ac0ef808b15b60304521806905fe263c0e08e09171a28b42ee42ff900205942ee8247a302391a0efcadd05f2022c56d89450182290c03488670b8a11bc0ef898f0382091c2fa830305fe2e2c5c687670a622b3479f8466848f439422985350855077e43382f908de2502045c0c1148601a40de8141139e022c1768a3f0eb1022e56e80c10282273c0de8945148601a40ef8fd30dc61bdc4f0810d159a2cbc0458afc83bf2b742e281df048e08dc7e641df8182050469b81df0dae004477582b0828334dc12b82bd2286050459390f50c8a3b72060c06905ea3ddc58280c10c0a191420889cf15ba2b6c1708657145a2a3408282e10cae251409286c10d7a1b9c780826d04e618041c8851702322b32208c2bd166e3b72060c0c1160a3ddc1708657166e2c6c15e89cf07220af44e78f77020a01a44a283e79f2a09ca1c8c15502b2263c56a8d771011049e4a28053131e0f9c5468391024d0f9e7818adc824f055c02983fd01122b740938aa31c26318455f879f0fca1214566412787fa205456d832f0ac215e47d6876307be1a7c5668127020a289a1c8c50509fe2a8c6308abe8083263c0e085c30c56219c02982e7128a0104546808903de1b6408f8f7f0cfe1e6c56640418b8611e41a78bd100823c4a189c069118a014c189438d9e1a3c621afc35f00a60cf21afc55d0cc617e419e855d0cce36647a6830f2376115c423801d09a20a1a1a5c3e70ab90cf66cc80d0831b063452b4313856a0ae44574311856a27020ccc0110f05039e015918302b22542015d1831319008600980210cae3ac401580e70332001c6ad8a0f183619642f941998026009401383db033109168c3864d0621039e01580131d62009401380e71ab611940cccb130696117a073c0131d62039c19e82f103320862073c02b00263ac432a8025004e4004326918703060c4c19e80e7044e001c052823b1ede0f6c7768b13130e2c5c1fd845f07220e3412083fd00a2110c208812f1a9a0912015c29500263ac4307802b067e1ad43ca402b8996004c7588657004e1764178802b09da0d7a015c0131d62009c26585d905e2195430b860f0dca0c0c0158d5b08ca089c1898eed08be0b242d585910492203c0e0896a8dcb132c0098eb103320cf22ecc6590c9a445c0c144ed8c2e183c0bb8199173a16ac4f6833c8997004c421435f93ae05e450d42bf80a601a44ca82bb856a0aec03488be852b2a0402989a917d627a4127829511e60d7c83986e30dde2d6415f448b8ac209c4371864f09060afa1e6c4890a761e2a14ac3cd17d627a41778a1f05da468c082892f052a29d402989a91f2a28921e6c29514ea2fac4f4805313522894374869d037a13b453e429591e60a5402989a8852b0a541afc069056e27a214ac35f14b20a545bf80350f0a2fac4f4435f98620a561608295057f2c7401a429593d223cc07082bf14f218cc02989a9049e0acc1af817905290d7e47989e900a626a437886e520e50afe4f4805313520acc31d82bf205a2c7401a8fbd02ee23cc319824f01c20a545e786f0857f2c7402982bf0b963c8c2b2863b1f723a04052823b070a3bba15fc1530c7625342b280531352204c4d3832f00920c6c15f87891f710afe4a684eb105a2d842658a59193a2d3450f4035806a014c4d141bf8b3a20020b5c2c51001) (ReplayFast.packedGroup 6 0x2e46a280bb1ae604b4038804d003a0c6c0168dd900962dcc5ba8061071e0efc1dd8c6f1bae02a45d9868b0d520b4c4e48ddb097a11543e180a71bbe08543bd40618172351405d8d73025a02d40168dd90096083c0728edb0d223d84637817b176500b65b98b7501ea0b3c01680611ba2011c25b831b1fda1c3c89280bd0a6a17244e9878d0aca33c2030c201005a03d47ee8c6f069610dc2198ddb099a3752016cfdd18de0b3c685802d015203d4025838f07820ef40308dd71ba21a4c110867908d50b3e1008b8f0a6a3cac07a845d059e141427c84b7106d0b3e5c785351e562dd43fc80d081eb3f746378dd306b2156c6eb80f5086a02c41a58dd1096e0db41fe8463059e1cb21b6c34b1ba202c40258961224a342c18e8bb31baa1a4c200870686b3374c100838f1fba31bc21a80b1059e1cb4234434b8096088401890490e090c867908c6e83cb0ff420b81e4863f3c846eb43178aa6376a164cc6f00960b2217fc4011a1500167a386a906da001407242fb897a0732167cc6f00961a3c164cbb31a160b1c118cfe7031d08ae686870284430ff42028b8f1a15086e6b28ddc842f3ae46a2420f897a13041c284551bb5073626184291a8904ce7ee8c6e82430e840e68bb280973f74637822b0b1e02e4025842900a63302025cfdd18de08ac2c78a2f017204846eb8471041e012c03c82fb0235012e1108dc51fba31bc115858f0242375c238820f10c236fc10b85531bb610a425e8a2f0266342c054804b16e62dd46b98dfb00ca37545d683ca841f04846eb85531bb611dc1108dc51fba31bc115858f085212f451780b90266342c054804b1b9e313486590cd0436083a110c1211bae11dc2388865060e04846eb85531bb63f74637822b0b1e10a425e8a2f017204cc68580a90096373c62690cb219a0884107c20f0bd23a9c6b980651ba908ae09082018ab6375a09bc0d1019a02fc25d41338242375c7ad8c6f0ab6163c5c78477007e014c775412182662e3c79585cd026e11745b98b750242106477141219e5604845c7413782662dcc5ba8b8f1e56108421141338462351411581371ba2342c1008dd90b1e31bc7b08ddd071e0efc09983071b9d04ce6e984c300020adc02680ad00de04cc1648ddb178e377c2c687131f060dc2164cdd3015a0b2434c8dd508023ab2164c6711bbd08065b981371ba208ac25b804716ea0c342ab878f019e1dd42bf8201163108c62148231145d092e2898c6e846304dc6e8804704562dd46ee800104620c7c1908ae11dd508c60238307011508ae6ee81371ba2192486342299ec231ba09bcd0b080a0cbc22e8fdd059e04dc18382c8826f0adc6378405026e0784403869b0cf21c1209bc3071b9e0adc637804b080a02b403787050e561ca438a82290496085411582310d6e04dc6df8ddf026604bc6ed83171a8a35cc67b8dd484530c3415b80ad00de11745b98b75108e0bfc6ef82290d6e04dc099812f1bb635146b985431df90bfe5e385eb0aae0d7a164cdcf00f201ec03e91df1ae636fc21382c910050b3e7ee8c6f0c12371215bc439086e377c5e38dda855f00046ee420f8b1e236412f880a83cf12f489c41e58e1637520bdc3b71bb905ae6a48d7280670dcc01981e103ca36444e18dbe829711bc57741418b4e16ac22b8cf481bf3afc19f40d78c76190428640c181020ba4112408b90e20aba040c6171c823d0432a86570b9635f48d38fb70b02054c0b2832f069e02047f3876b083a00dc57383e304320a541cd83b107ba0fa474b86e1153628e45a689c481033ac432a86170c1e08647a183db1dda103486e845f07c6114c1cd85f10b4a10941fd4059a21619a2020cadd10ce022c02c8a4300822504897844d159d01060458add010201040b54081811602042e38adc81030164521808b15ba0964315865705d2092475285f5010211640a5834a80b3022c17480c10b962b7406b89cf02ca016487b40d7811603042e5862705d205ec4a28041141a0ad489140c195ba037c0608aa315b62b5406b86fb0f2e05044e7862b0082283417786330116171c17491971f8e16e4339851102f7047c566414195aa2b6c0608aa301ae1dcc0208a0d04a605040ac808b04920104506825302f61c64709417b808228347f5853e82832b540458a7b066e287489782b30ba214fc586906681bf03045518ad515b6022c56e80d70ee61f5206bc08b0b8e15840208a0d04a61b1406b89cf0c661b2c2428acd01be102c54640d78dce01045128a0c81832b7456d808b0492171c5dd8acd01822a3487083df0c5231cc00383e104463d3a060c7a90117010450680d7139e093c0608ad5216e2b6c2b0808b02f609c454686e90d3a262456e408b95b6035c0608ad5216e263c0208a0d139e093c2998141065229ec0f88abf03ce2b340458a430d922de462985dd0c8e1c946de41f1982a383a0f3c5610c72122483790750ee626245b2414181822b5456d856101ae42dc0208a0d139e093c4c78945151a02240f38acd07be3eb40a08abf08da122439041e7931e2514546808901822b5406b90b7008228344e7824f1c5a2afc04c8fab0db6191c7bd81f10e4a08fc48a80f301c2104a0bdc3fd1546384c1388f6b0dd604f62bc86a32239049e34f812a81830304566862701ae273c4a28041141a245415b81270a6a17245c091231485)) (q (ReplayFast.packedGroup 6 0x1a449240bf856630c436980b980a6034205bc06911760ad446840b38a42121a055c2e103a20bdc16d40a98b6e22a42858e7d1171022e23d84c71166174c2e2808b0ed2165c4528beb1175022e3ae883f108a14dc456406d9c4601b432b860f114e3ea435a82ef1ec20c0c113406d9c46189429a85c50f1d01967e185c317de415419380b28097226c0aa88b2803300640558fdd058e01940d3804b181a0c1c626404b803202ac7ee82c700ca012c008802706ce022c80b822f2145012e03280ab034e20d4025806d02ce07a464a406d80d202ac41a80651fba0cfc02581a91b4d00660558fdd00320b1a032c0ab00d200141418fdd097a01e403d806d00ee01f40008d2d195a381c71c8d890152087c03280bf1aaa391c09680b7087d01961c78fdd015620d403480b9000a01ec0008e07043e32b403b8d2d015201e46c4807d1c72013c25e80bf005e136c0328e44817f027c04e80ab106a179a05cc07d000238e403b8d2d013e01ec42f82c71c4e3aa42f680e3080238f2055c04b1fba12f41c7813f0156162c1be8cf3050601a40b980b900f201ec03b807d000234b46568e071c7238c46c480a922ca10ec3888f831db603a46aa82a31c3e01ce09780728173189c0558565009604fc6798fdd00d20cfc86787e1214d02ae0258e3b1662027409f85671e4a2cd4055880d0b0102ae0258e3b1662027409f804503d1012e591804b20520d5481583450b863f7423e8b071efe47047e7404b80963f7431b40038006308405a404b8246314c7ee804b0bba02d2025c1230156012c7ee90171d52237c14640b5816a02e467281a31b7902e60d881a518d102d670d8c9f035636ba055c1231fba172c1b382e9234e15947b9806198a61774146404b80f601dc01985cb1d2500ce000807700f62cf40f187d08063284c15c891a805f44fc560402d85d22022002c0051ba200c46a280b9005a375c110802f1bfe31bc01983831a1500be7078428805b00bc6e984490062351405c800516e62dd4025802d070a3b7c70784d71bfe37740008060805b00b4002802f1ba60c9457c80130062085a025c02f1ba600146e8802d08ee11f45c78eb31a16012c1918dd508062a42025c02f1ba6377400083c30062351405c8b7316ea012c310861500c325c40c7404b805e374c6ee8001006235142248429214628bc26e82f9055100c60168dd90096018405d8d7301563f740188dd705921a2c35482d3062d00c67ee8c6f00c202ec6b9802f1ba600146e8804b16e62dd41a5803108721a2c6ef86a90f8612f44e440ab800a374401680ab1bb101860028dd1005a376403080ab871e0eb41144061800a37440168b7316ea01846ed85530a9a375c1108fdd18de00cc1a58d0b08723cac5c78ddf1bd2081468e904f16de09ea030c0611ae600b46ec804b09820b4c3588edb0cf61a4427a84a30266012c5ba8bb31a163cac0558b8e80c30014016811d10162bb4026c0d1019e0114225402f800a37440168dd900960e4c01784a30a6612ec05f804d1a8a130c8b487431e8e1aa40ec91391392376c0b58dd4809b00bc2998005005a12ec05f8e0f01dd00be5ba804d005e342c79580611a8a02e4055cde9209d0186026802d1bb200146e8839306d2130c030803508ee0f42030c02d1bb2130c06c804d005e342c79585cd06d200146e8804b16e62dd4273854105d204747518d730456375a026cb8f1a1600be0178dd706d201846a2804d0aa602aa030c02f1bae00b46ec80051ba20e4c0258dff18de2ecc3458f4716ae0c5a026c02d1bb200146e883930096130c3b687110ca613da017c02d1bb200146e88393086a0884056834b08c631bc39686cd1f0644ec6a24005805a37640258047005e34cc25c852d1a1601346e980b500c2375474c81c51bae376c05580ad097e047475c81311a8a001482540b5809a374c0168dd907320e841908dd6809b00bc29a84b90cce198c023831b009a0d9488690d11bba000405a4061826610ec0178d331a1600b46ec804b1766048434984bf0cf2376c072854b1bad00be0168dd9009600bc6e980611bae472468580d51baa03d463782fb024103d6030831e81ab01842eb8dd6816b20bc06a4061805e374c0168dd900960e64030872d0d1e02d46ea80f51a162ecc09940f5882e2e3a030c02f1ba6018481a802d1bb20e6421a845d1fba31bc058846307fa0f5c89240e5816203d417f8462816b00b46ec83991f060bec89c40619ba600b46ec8399086a018418e82791baa258468580ad0802118c39680b51f06079a030c061016b374c0168dd90732012c0e680350da6241a030c4b30946374c0168dd9073210d402584bd09ea1d0c35c8f470e5a44e46ea8e650a8211448a48bb907fa342c0568462805f011c125804d005a00bc6eb916707762dfc7f684b300c211ec8d2821a80c301341dd8fed09663a6c8b386410892011c5ba860708fe2d6c1578660805f00bc685803307fa10047ab8dd48067012c0168dd907662ecc34986790d1a3e6c0548463087210cc6ef8dd500fa00cc15b8dc4805f00b46ec804b2392375c28c8c6f01620ecc07a872d0d1e00bc6c88fe7058d013618d802d1bb2012c05a80b9017635146b9812d009a342c030820f01ca1ac433c80f500d631ba07ad1c91bae2e3c0168dd901620ecc0f24061877e377411890c6809b) (q (ReplayFast.packedGroup 6 0x22cc45d85070152116c04588b4828b22a41fe80590a6622cc09b88b5117618bc2af8ceb0b620a643ad88af0cfa0dac550859902f222920a1c123117504de45d845b026e141c4564137916622ec22d863b0a023ea445788a90b6e1292099c8b31176048c4548ceb0eb619f42d8850112ea22942cb84c6826314d43ee412f8e822bfc5f6412d86a214cc2828121808a04da04dc0690136131a089cabb155a0f7c54240fd91d623c41ef88e481f72d6401a40ed8b062462071c193182103766838d110322308a04dc2b5142101f633382d705b6099c6bb405980fa170c02c855b0bf2155c31383070f1e1704003407d80fa170c02c855b0be23f542fc855701c6189c3c78fe701f6068203ec5c300b2156c2fc85570c4e01f202cc5c30c4e01642a9854d107217e403ec07d01361e3a02cc5c301fa15643138fb52012016432e830101d901662e186271d4a016406e809b0be503f61af85f081db0c2c2e186670aba11f423a80e30c4e019c1868053170217cc07691cb014e08ec16340ed943a170c4c18143091a04fc86a80ed17c903ee183800708a6466a071c5c301c62b8c2ad85f90c4e441c30b903681c703ec18780fb0b860c1c186805921a2038c87b40fb81f6166c02985c30c4e0c14185811f00b2038c5ad8617000e14ac4ed84171da6257202cc6270b86047c23d84750ab2016207dc59b00a602dc7b0902b0082170c31380fb0bea11ec23a85530ab22e0419f802d060234ec3f587d3166e03f486984c50d12017c56540fd9c2236cc0d18cae81f7166c7b080fb04761f4a07dd02b0b36014c7b087d303320612077c8f922ba222a071c5570a9a0cf206dc6271881035606a80db0b8a195429880e31f9205b2017c02f0009036e29880d508f62e4c06d847b0b8a40ac1f78fce81b714c42e280db0caa038c20480d5083e171429880ee80972f6402540f581ce36c2077c00d16960d8a074c1571415038e3158bca81b714c460080d58b8a14c432a82e501aa2d6c3f881130492036c10581d11a3a11bc2fa40db81b6171429882e50caa19a45ad87f10226035407181d103f2052a071c2490c1a0b9408985c51abe1d847e640db81aa0b942e285310caa147c1f7866905ca18345e088611dc9035606a85310caa0b942e28f7d0a4503563f88408817f01a400588d0802f01a4159800b002e234458e86d31d6630c435a863b118a22fc27588c30c26184431688cb06d602fc7798ef50a7214ec39b88cf118e1a0c34b80d5119216c42af83b90336166206ac52d0a46170c5f787fb081a2ef47e740bf865e0cdc19988c923b2230200bc00b0566005c4458b1d0da630c435a863b10fe21e443e8885017e220c31a8886817f002c00b888b05661ad405f80d50c763c0c44440bf8016005c159888b0da621e435a863b110a2c7443f836b0c5a18443098c3110fa3acc275887b20620ccc39b8ef30d02222429c853b19d6220405f8882802f005c06d82b31862034206dc017056600c636980528037112c17186f30176013200bc01b001601a415988f90a6a02dc02982e713be038c19484cf0c36005c018401b8036036c00582b301c7287448d40db80360acc50e801b01aa0acc35a862d1d6613ac31d8c310da62c7400583fd057e24141ae80db1226243c1a3890b06d606d42968c4f1ca9036e47e8913068e0dac7c840d585661ad4308860f0c763acc3698b1d0016034c8d385cb00ce3cdc1d1852d0aaa152415f8175056a22c200dc3fd00160acc00d88a3163a1b4c7598c310d6a18ec44b889109d6225430986110c5a2274818836b06661cdc77986810a7214ec4508ceb1132226c05fc52d0b861fec291401b811203541fe800b00d20ad406d88bb0f5a00c417380530036096c81e80e9013202fc13b8d06817f06740d98cfd1f86304200dc2e700d20acc5c48ebb1f860f2405f8ce90512006a06dc00b05662c743698c310d6a18ec189805307fa22d445688a906d60ccc2da80991a6242d469740d580160acc0a982b502ae035435a8611186a22cc88388b881ab002c15988bb0f5a014c5c489110c3e096c12e8f9e816f02dc005c00b163a0354034910481ab002c58e805309fe0b9c315806905660ae43ff80d51712188430d861504b60b4489e81c901e90356005805309fe01a417382b31f860f2405f80ef07d902fe0348a2e801702fc06a80690572002c4fa80db01c60b9c1598bd7206a03a407a8fc3008a0b1c0678bdd060e13ac03489d113c6155c2a887c7231a282207acc050ee903a603482b30489036e1598069017e036c50e803081b702fc03482b91402002c4fa8b450e761a9c071805301b628c401840db80d218fa005c0e3056601a4079805305ce002c28280cb1fba03a414280db17120f24077c19d0366318a074c0530a0a03ec07e8c3f0002021c0ce81c902fa30aa072c0cb0392009c0ae90da81c70ae405f80692205002e15c80bf00d2440c00580fb01c603940298505017e0acc7ee8285237a1252072c0530a0a0acc7e88fdd0509038e05f8053057201a40208a0113ea2d1439b873b0d021a9c0718f4d0061038e4ab8b3f0c7e26cc505400b817e0ae4034864705ce014c15980f3116e002c68c84a108da28044fa8483168a1cc439e84c90a7214ec504852d231a033c0228c048017141406581c91fba009c145820d21b6051400540d58572) (ReplayFast.packedGroup 6 0x60a0a1c1bb12ea3acc02184bd0a6a03cc161862502863d840dc8bfb08360e2c0684143837625d47598043097a14d407982c30c4a15741858f6103723a7c2a380d115da04dc0a141bb8a6a010c25e84450376157422a875f0e3e3f920ddc043097a116c73141b59d660b0c0da816c83730fa414584c307b906d675982c315ea03420d8c3f707d2130414541ad8ae617f4578404388b63acc16180430e023f7475989750586066428d412185860482021ceb30586010c090c98101a1044e46c899b09cd01ae21886d50472347a021cb5f1d660acc1618043009625d44628b770dd21a5c08980350b6a165c48140439ec201ac759803500be25d408982c3132e05e418282b317ee0e24021894b0d9e26e402c89be80873acc16180d10a662fdc4ba82e90242010c3e78fff03b9010e30c800705e212ec021830f17c104864048121004101ae75982c301a200d402f81130b6a3acc1598975035a01ac4a98155037209cc02c86e91fe227e2035c5331d660b0c159897513fa06c413986e90d022dac4fc812100d506c6299897502a605644fc8cd500d701ac01641ad92ea3acc299803500be044c2da82b302f2093c839830519361ba40a981590da206ec11f830b035a06c430c86590c2e008400384bb0426290402141b1901206d455b41ad849e00d42da805f02f2326c0aa81b100b225f2089c0351d660b0c1598975120227ec02f81cb0a663d8401a8eb3058625d44fd81cd0566240402f81cb035a3acc16189bb12ea27ec542814b156a240402f8bf703ba011c06681d505d2172c404919f02260fe41f041d5950a26ec49b809912f6260c0aa8089181d073675982b3058625d44fd80351202017c0e581ad1ec2077429b82c313760acc1978357156a45e42db81591b460a3c3e7897a839726ec48090730dd61a1401a8a9509e6040a09ec159067209bc37486eb0d0204f20d8c159036106e60aa82730dd21b440dc817913fd07160138123206906d61748744836718648cd8af8836305544bc418580b22b7a026c0bb009a202a0b5c069140104861ab812119a9048e299908b1f6103f6471818511b623840d888dd01fa142c23e9099024606744a083af117a005c447805b20b903f60c288db036223742d980fd00a6012c0b5815911aa2c04552876511ae1ab45bf8a25058222f20d8c18511b634f484a804b02d603f458e815911aa16dc55288d682d705ac46d818580b223820b5c8e30096141c550845b117a23742af8a2502b207aa062c16b030a227c2b080fd0b8a224c19a80c50ae209a40b68bd90b6e15d43b186a303623d5c0d98897053220cc1ae840f1b6906ce44980fd097a40c444a850706fe116c1928388836305ac0c2889f0ac203f42db826917b215d43b186a30ae205b42e28893163a225c81888950a0e116c599889c830b03f40b58b1d112e061444e81f50b620dac2b8826902b205b46db418582d6005c13480fd0c76116c6f884eb112a2f6442b40c58a6a14cc29688f71126225444c91130e6e1a04675889d08b62c74275840f112e14ec062416b82d614cc2b881850a0e09a40d441858a0e171c23d8e7a82d709a406840fd91e223cc07e85d1225e0614448816b01fa23d42b881570ba623bc31d8b830566014c5f5804b117e093c29f8fa30df61e944698657036105ae07e85d111ea1894332865d0cce174c4778b830f0217ca07ec16b0b8e01640bb88f500a60ba4025815901fa234c32b8beb0e7e22fc473824f0c66122a07ec8f50c4a05ac17485c7023e01640bb80530096056415d825104d614fc1ed80fd065e1e420b5c05902ee158447a889102d6014c02582bb1736234c32b82e117d622fc127817b0a7e23bc31d81b18c4a28b46f881f280d7141c29986190caa2be4391806b171e3d0a0d4c27f14d902b600b8172811b02b404641a59c760fc20a7c351029d06863148c72833b0d7c802419b8ada37e20c9c02503ad027604e81d483230c240f6418f84ae3fd20b4c16907e500c6161803082cf095c15482ab027e059c80c40218caa0084887418580b205de0bb806913ce014c15a89a482ef06144b48053134a29dc5f589e71fd205dc50c865705c229dc3128a75030a25a43758a2d149a1a7c7f0892a830b05dc50c865714ea171c53b8625030a31cc52a418582ee286453b805314ea171c32b8a730c4a26940c289e705ca2ddc37486eb0d3a1a8c793811f149a29a41ef8f89123a3e74538418597d629da0bbc17700a626920bbca7702ee2fac4f3417784d229d4177818f0dc63f2c0a981770de21be43ac81bd039606120bbc18f0dc63f2c0a982ef0c66094453a829102ee05543528968831f0bbc377818f006a2484476418f963a29da0c2cd2712d105f61628a1c82f716cc59f8aff0b2d05d617a880117a905ce128815b1f961ba4371869d0dee2da4336910882d723b40ab889082cf096417186570c560f3c15182a520fa0b620a5c3350b6e05646c58a24828b1bbc3ad4143892214bc2948415144d04de28390508267111c49c40e9869e12d2054c273187601a44f1408b81d2255a036c27304e201a412788d0809722e402588bb00da2fac452404b811622b44558059116604dc45a8133115e02a44548f4d009605b4446809910ee16cc41140a99d8e3c7c675408b811622ac0a288bb0286192c23e8792811722ec43488a900b2))))) (q (q (q (ReplayFast.packedGroup 6 0x241c5278f050ea61abc7e388d122863f0c8b68a2c80cb11e46198b231e1a0d3c0324093923620740508911015e228c0ab809311fe23e419c891b04b20b8c3d6805308fa026407784cf057a234408589190ac2418411f8ff882170104035817919fa138468740af895e246a049c0930143016448d4093810634ac48d40839222228c0ab8919111603bc48d8053102a0cbc5908081824e1d8a03ac9af124602244a84071852e40e2037c15503b5019e03380210a16014c283807100de01d43eb87a30f6a2fac74887ec80eb008428580530a0213ac03a87af004213ac280850b00a601d43cc802109d61404285805300ea020439d86ad20e62fac3d84081804214045a287b680eb01d436086e70e6a02042538601002e09b2040c04b168a1f6203ac07100de04a2033c06710b60164439406790da01d43bb87bb00e201bc50b406185c6450c42982bd160a0bd4208864502cd0126092874b1e09011601490210a6600747078353019a02ec05e8029009201841a8832f008a1dbc174862917fe289c864806721fa403c0de8c53010219fc8338ade81031b8c48d89d520e6284a033c1990102054c57985c700cd02061d387650d5a2c442e38a4918762752033cc530bba0b1405b824680c3012400e802902fa1dbc7078351009200741a98343008a13ec014848f0c5214cc4a78c45019a2ffc86484d90082276c2ee855307ae02bc2a78592809313ec010401d8052012400e8ac9213a06da024c04902ba123c84840498052408445b8e0f068639343b78b8f05d2007c024802920420324707835306860d4427d876f091e0184414906c80c32eac19789db00ce0efc5af81a515f60182033c1a52176184431e8151008206f457d91810bba314c56f85931e6a153a024c4fb0196063c140404589f600a432b876f0caa196c72e89db000e2d7c507860f091e3c1c1b7901f21ca0efc897815e8053123c0908081005201143b784fb1c1e0d0c033865507f2001c04986451e4a01248bc82ac8093012432280690105024e024864500d2042c041c0eb1d7e061a033c0290c52048404080451c1e191424784fb0406137c7e18553205d0116314848f0c8a04840408029008a050c03382031c1d019e69c80670431011604186290c8a00a42478ed5010201140298170810700a4041848f1c1e195430b864500d2019c19f85ab05360a7c84740838702383c04180010efa0862041c0290242020c13e8480810700a40228182805300a4041808102422b948a18bfe8053450c01484fb091e196c25d8f1b0305020e01484fb0ede01a4247810b09be03ac041865520861b3408b4083805213ec247810b01d6450c3b781210c8a0ba43148083224e273477e8f1b1eee198c0b04083805213ec247810b01d6450c5ae402981020484322848f0c5200a432c8ae501063bec049856f040e383a041c083012700a42e68081091e048432c8629161e39aa041c0290286171c7b0806080530204090864505d2123c314802901060044009803f1d26448485785ad0ade024c38d86dd0561024e041801105d200fc85780290c8a123c3148bd309c9020e0148eb11c1e0ba410880810242191424784b709ca0f5418d853908aa438c1b0808312aa43bc050820b046a0ed2041c48f0c52020c893402985d20844090864500d2123c31480eb1c1e12dc0238eb1030e081c014814d01263a4a0c3c655022e0c74812416182c22bca08bc33f1e5e001a048c53701210206299802d09f2196c08b86171c2e020432a812100d2123c31484bb13b6001c0c3829d12aa2e3c7a741879d620cfa0c1c083019905860088b3a828713f4322894c82431f1413185de8107126c0758263001e007401186450106050c8a2810b02420efc0c180d10c5243ec05382f9036605820c1d14300d218ac13e833f186d050e27f8083801e007401180690106060c11e84b7065a050c068827d1991060e04189d90c8a009400e800f00460e54075914508aa471c0c3818301a21b7472789830afe0d5c1534187893603ac13180250c8a43bc55780db12b5060e13e8067030d020e0758025001e007401186451d62060c2f7915b010603248a2839508aa062432b86590cba255487790f321ea37345c84189801e3ac431480eb0c8a451406485370e2e061c24d82630e360c1415841878936098c03481a7067e1c6a0c1c627001e3ac407582630c8a014c0688d2306ae45145cb8f572126469c4aa8b9082c73f0c19f41438c4e058c2be8cb2826f0d541a288710c4e0df42b2819b1a9504861bc914509321392071c641203502be0578186808714743ce40219d66038c1618021026e0472010ceb301c614cc0908f61008612f44ba80f302860b0c010855d03620c3c18581a91ec212f4079845b00b2332c731847f014a067a010ceb301c614cc0908f61008612f44ba80f302860b0c182830f061600840c1845b10122c2c6f1818d03121b5416f80a51d86151a0cfc189031b06344c18ecc8307038c299812102863acc16181a881c706d475940dd81ba038c607819f19f9038e0d580e2816b0a3472880b482433acc0908182836b0b0c06841839d660c3c4ba909505863f740cc87010a05050e0a18b2f1299050e02184bd0286425460384772376113c3c38013068234820a1c1b512ea3acc02184bd01e60b0c0dd8143014a3d84187818d0332) (ReplayFast.packedGroup 6 0x56407640c78042141c050803309d627c447d801701c241cc375868502010206018893d018e2b1c02980fb047e04844c28ad301021c64544408195a611f442880810b6617dc7348040810302240938a9d06720202093c08915a62054197808181022e1a090c4af15a503ee02980fb1e9a2b4a07dc93d018e2b1c029898502ae2b4c568856101f62a242e2881d14763e0423940fb811241841978339102a2a7207ac05915a5031e02c803115a5030e0368052816318a431580d0814718c417787c8806b1e8459f4033806600840298c6b00670a5406180351eee028c77e80c3006a2c140de8a7f05ea014c4d5825f106201640198177237205642628d3909d100d6058805902ee05644f5824f006a171c31980c30cae028c53781a114b6121453f856101ea193c528875b08f6337c5b5403580b205dc4b689eb0c66028c53780531356093c0ad8a7f0ac2031c52882fd079a00d407a81f114b503d62b084851e75031e02c817712da29fc2b080531356056c4f5824f0c66030c0518a6f0d92296c24287208187030c02c81771442014c4d5825100d2031c4b680a3049229fc71182fd02b209aa063ca2100a626ac15f805901ea05da061c0590525028e05880591262030c03480a312da05dc0638a2101eb05cc53f40c7818601a4051896d02ee056c06a8b0514a206f4044906503dd030e051896d02ee056c4f5829301aa29440448bf31fb61ba437180950dde3dec0de8065049e3a4408291a31bf60bb407d40a3814602c602989aa814709a45dd80d0811b0b9458182d680f702b451e407782da03d2039c5691b4d01460288eaa80cf3ddc5c080c71aed014612f82f505c20142000c2bd0001014681c87b280771f140c18e0e806708cc2c48941163e44ba004c067001100665478973038228a2000c0330032000401d818100a20dec0534051830215945f78f58807715940198bef0b02190c5e285a706f645ec2f182f3101900ce034864300663f0c19f8345003200041aa8871026e159431390c90d76030a019c019000215943138643220e40b4601865921921f840bf81410ea100662b286270c8601a45df803b033600648838b83205a469c019807a803300ec00c80691c6201cc786838f0b163f0c6568051089a02341a883c7026a40542c38e3922ca402c34980a300ee21244208d2d09de2eca051c03b00e60144226808d0aca066c3138643024e1f82046c56517de0482028c565007644447e180691c62066c03983d700a20f4a01dc0730b420dec2b2803b077a0f145f7808c807700ec1df80730b420dec02c808d858e0bcc2f1403b8b0e01a40398f0d1eae38e40468e3d0b420df41bb8bbf0aca189c321902d1c520f641ff803b107621c4061408d8b423c342b283c107860eec2c3902d22b238a475d8d2d08060b1c41d870880e701a478685650c86169c70a81ff1eae01cc1e083bb0b0e40b48ac8bef1ebe3aec2c487a71c4e2642039ce3d0aca169c7868f57011a0ef41df8072811b38e4786856522b238a42c483ff1c4e2e0c54740738aca2efc313858707b201cc03dd0c90fc101ce03d8e2710dd01460348fc3195a0f1c2bf8e3d00a238e4229838c80a302c421a801900a20e3c2c5806922ca0c643868f830e2a3e6c046825f04c231b415080791c0e387c0398d88811b0d440348bbf0aca189c32181270fc20e1c03b850f1a5a0f9405180890119049e0348bbf2191048e3e281828243190c8888f510b49045e71483971c61042e19c81590213005c09e85ff0c0215e478f8af081fb437470583f481e3174c09740ef8b8a32da076c01710ad02be4e38ab314762a74056cbc900c9028628580208127141c010409186460cac2d7408380d2282415a89c6803b0c440b5400d85d6003400e853901ca14cc282812301923b341878b090aba2e3c1048471039e029a00ec10d003a0bac7ee82411b3e0124562400d80da01e404f8b4b1592205c3de8851021a003400e88490a8e14ec78287530d5e3f1c05f87ff057a361a006c85d0002003400f80790fa205bc5b8406d8f9a01b45a58ac902761f443de8851107603c40c5406d86a2032462a8493095a20bc64140658142019403680911d6a024c07780ed0106042404c8d02812701b404880ed121a222c0418093015a171c48d40ad8a6618a40d08b811e8203f4086824116a2088c1fc80271859024e05688ff00ca01b447c8919009605647b4409180ca012c48d80591222056448d8059122214b4032804b00da23e448c8f6911fe12441658d1b1bc601742a8804280db019404880fd0cae0b840858919012203f432b82e1044a24442b080650096042403686e90d3a262448d40918122228c04980ad81422442049c91900ca02b4025409180ca03442e682e911162c24393919f1e822434086824101223ac2041c15300ca012c04180930eca1ab40364083815e03f432b808305d20194085c72701a102be041815300ca012c61d86e90d02024c3d4891a81270284488891902a62c8404188f9066a23d47a6891a810702840b680658126019447c80a1122202bc451808302ae23fc0778919114611048318e2080cb246c02980651c162434445810b0ede04844688117228504863b788ff090a024c07e810d0b4610f429c84ff1f69045e1738257057a19143aa8da08217382c486809301fa222c08682e70c56)) (q (ReplayFast.packedGroup 6 0x43e0218a471322028c26381850056056c06f80210a5a026c7e586eb0d461ba4340886f154e2b7c0638a8f0fbe211c71140df8146131c4c881850056056c0218a4701363f2c375869f1316251a04dc09b014706144a3801700a6010c52389910056055c0518041167e1d6c3b286ef0d560d24508914310a60af40878b19019e3cac7e18005007e2a3c0448509032e305a051c01710de028c8a18853057a095c321810f1632311c06780df235d028e0218a471422094c0328947002e014c08e8ac301461bc437c87331f8e2d140868aa720e2008208ec1411422251c523902109fe3d8c553802115be145423e85390339010e0c2804305c2195c4378adf025e0274547802b154e0ce44c88947011202640ab8259003640d413e909f1a010276029809d102a138c08e849f2202112a021c18515be251c0b6802b098e26440aa801705c2195c0978a8f0112052c01981670a0a453c29980990086440467f416782162a9a0a5c14b066a16dc5088faf17e90586248802080ab195c12f8054804b00940b48ef882a3450c33b8edc827f14d408040f799e604fc41a40238046003c01281c681eb005c13940dd857a120206ac257057a190c0b1805481733d8c0104061a286214c03040af8a46008203dc2bd05ce366c268405da2860af412b867716321232024cdeb004100be1998032805700bc05c8a3d127e00ac54f804900420434242801709aa19bc6ba4049927e02e451e802f04d2012455c8dfb016e041465a4049802e00bc0158a9f017201ea015cad9009200845dd802b131901260178269016e02e451e9123127d00ae0f0802f04d202dc05c8a3d127e3f4c3748095005601245458089038607ba024c02f04d20542017c049005e00844e5801700a602e451e8065127e043427f805d0c16282a02ec2e700a6191412b82bd2286214c79f8d851f862d2462580af01f22ce469a4049805e02e451e8ab9157a24fc010810d009100be4e5801705ce014c05c8a3d10ba035455c802f14160bbc03289210de2047c37c8733059a2d140828a9f0a0a3b8456c8ec3038a2fc2017c655002e0b9c05c82bd228603740208c771dba202c07b805d0bd2113c609802e81bb214c8a182bd04ae195405c885d0a5a28d409f8677093a167c0a6819281ab272c02987ef15b102e605c80f500ca03544e5893f131a195c1708ad9025e2a2c04480dd02c2282c0d7907282c30b840ba8f7704be0bd432290391b81037603280d5139602e455e80f515ae0b8432b8ad9025e16a42a7874d0e9e1b9c34e8f89008220448398a0a81ab03d456c881d0172096417183ab131a24fc5458089013202e427180cb1bda3f742c480dc817302e406a8ad8813b124404e40d58922217406a809d80a642440658505004e2cb404e80a681ab14b4093849101aa263449f8a8b0112019400589cb1a3600ac6f182731f1e14a205cc93f153e03d44c68ad901aa2a2c0448065017224fc3f78ab9168a1cec353812a82bf2d142778fb282a3272c03280b7007e00cc7b0805f02a200ac0b6827318ba1bac16286850332057c010911b157213c4081415f8a1e057c12f82e113e5057e287893f147a3cfc0868c4282a300fc7b085330b9a04040d082e9023e24fc51e916d021a008207ac2e50cae2b6409385c70a9a03d42ab835f1fdd05362e68535022d050650882ef148d02c60ad827280cf02c403340038162000a07bc0b101ed04f6058871c823f02c408f413b816208b209bc0b11b9104d60588746826302c43ee412f816228b2093c0b1201d04860588a22822f02c4771410181622e0207dc0b1176103d60588ea480ab02c4311403f807e1734194403f8a6e10bc01f834d0dda186428280550de9031612b885322860af40878fc4815f02c4022848f0e8d02860198c851c1e1d5c08b4083865e0cd440a803280c30af403082f50c86059a025c33700650086010804a810302c4098402197d60082025c04b15a6016456385c70102271c0418a3b04a22144010806901422b443e585b70fea00ca050cad300b22b1c04089c702b20084034808314763f4c374868104a202bc07a4083804202044e3893d15a63ddc082806900b22b1c0ac83e6809702044e3802100d22614025804101062c1456881bd0efe0554842877281072b4c51d808300b22b1a041c04b0082261404089c7004201a40ad826480972b4c4c28081138e0084034881114760164563817315a100860108ad30142012c01080c5158e008454e8a09049e02bc041898502b609c4374868101eb2dac56840838042282404082e90b8e09240418b770dd21bac34086a3035a2a242ea88cd15a102be05780ed8b6e00ca057c0b1153a02047a6898502b609c437486eb0d021a8c0638a890b8a39f429a808309fe2e0405740c786723fdc57840c58142012c0108a09158e031456380b1144a1b8c37b82490b8e0ba4299900f1476465c0de8e231ee103160108a09049e02044c2815b01063f6c3748681018a00cc40a90b915a103162db8b6d15a1028601080f4809702044e380218102008427580a10066141c28080c51332012c4d889b7168a038400b903e818b00842808507014200cc27580c513ee2a4c558824f002e01645a783371555031601080a109d6031c07688c71216093c02c8c871212056c06240ed818e0084050803309d641dc50380591406) (q (ReplayFast.packedGroup 6 0xee27d8029091e0dba014c1430052383c061812280531914014848f0076032c064914300d204d47668162817702c44d740b5a36e010a052c00b00c901260b0804902fa2be40bc9014813f0b74038c0bb22e1017601c85cb00ba0ba40528211029e01c401c80c10b960ba45eb8af280fb05ac04f407180e200e42e582e9014a08440808acf014e074403e40a580ba00e40b2812d01a1027e0b98116812b2fe40cf4071807201c402e809f029e05940684071814a00e42e58c530bba469c30e86170c2204f42c28649051901760208187007203042e58c530bba302408b81a102e601c408f80d302ca0af402e4071808609a479681811cea0f7c54840398056460401c80170082025462985dd00e2391a04ac0171872047a038c2bd04fa01767ee80b480b7042c554403998a6005c01c91810056010402d855f1326284c3dc8b3e80b7450c02e82bd16320be472385e10bca01ea01cc02b0082157c8c080170071011e00b82c500ed000e7ee828704ea014c1ba837d09a6136422a80fd022217dc63283d90cb217441cf80028037011c00d82e100ca002c0308bd5160a01c402181bd123e248c0aa827300b61ba44a48933012a1a7402c81ef005636b47ec4047803601940058047058a037c0b680e7145e3504032892501a2038449c81770b29037e00d80fe808f006c029804708fa2522023c0df008d03fe02c894881bf014c01f80fe808f014c06f8173008d03fe1438173034e040206fc01b00ca249449c893501c2002c5a284ef01fd006e00d804280d705cc0bb8ba280370b84032800b003601845ea8f7700e2041402d80df024a0164035412580560474079810381da2daa06fcf77020a0184032800b01be0164015811d01e62c84197881501a103ce3b187650d3e1ab4094827300e9037e032800b00d701ac4ea8155132501ae4ea82730dd6066450b405b9eee0464170816b025e0894015811d00b635948c089d508ee190c7ec906b1731016e2b08039932606944ea401b85c205ac032800b007204bc112801b058a034401f8188803700e40b9805308ee006c023c1772141006e01c8053007e0b840b5812f00ca006c29c8aa9158a2d54509401b8072014c01f8259003611dc170816b044a00ac09781730aba0c3c1829101175e13ac08281bd028e019400581250d821b0c36286b30d3a040c833899300b619b42bd8b6c807305cc08080650016037c01c8075035a014c14381a70752011c0af8132808f05cc0bb816f09fe02bc84480208073037c0b9810105c2019401c899d0ffe014c12c81a713ea2f5c3bc810502521b0439a8b451402284c0bb90a48073037c032800b01e600e416281b111b203442ca812a807305cc0298a2f007205bc27f9023015d00e604c817302020a1c0d3825905c22f5c3bc8bdd0072011c00d81910dbe28bc032806b005606cc0708ced19ce068c605406b8072014c02c806a81e705cc08082e100ca14e40bb80f302d2014c14382590132069c81a801b17ae40cc36f81910ef22f740238039036a173c035c86318a617740358d25184a065c68941b580b211f401581b316aa03845c28a8283672a1c4bf87c11531069e029806d013a173a0b4c06500160b14095c9c101c2026467740df80ca002c13482c5034e2ddc375869f01be05dc079812b04d2002c0cc813300b203840b681691a81037e032800b034e09a40b980df04d201946b681b0834f069c50940df835a066406f8407020a05fa0c9c98b032604aa0d3c059005627bc0458f69034e3f620d8c04901a106b64ab808913dd06ae55486eb0d4624720d4c0371425069e04189f4834b056c5bd80b0833f25245248d791589066e48f89651af225fa0ccc99301122a420c9c965011228a20c7cd630f490626073816d1aca36c20c2c175015d05a60158159023e039a06bc037230100ce00b80331e4232b42ad8e43031238c42a991670b2a014c0b44033802e38f47b08cad030a00cc7218e3109f242d425b850d01ae1ad207cce37194e03e42148d4e831b26bc02c802b01061a820c5c38f08c100ce1ce803283130e84019405f80be00ca0c3c5b5006506161d9803283070dac01941818a1e0fe2010c525004105fe293802082fb14a401041798a8600820bbc5410041046608c802082eb14bc01041738a5a00820b7c497004105ae32a802080f701ec02940dd84ae0372078c5b301e105a60238182825b01b40964167802e3232047c017011d052e00b834880c30b840304141802e437a036c98100d9039617580e4823f00dc4ea40558aca190c02a411d82a6450c073410f935e0fac5bb40ef84a2093c4f140a39ed6444c2bc873b0bfe3de204dc3db07be3b0c01040378b8e0ba45a18249128244bc7118f7108ea08dc05340079e9a026c034805305d209242e38d9f000e00dc5e1409b85d2026c6cf4007800e3b4c5fb90ee81373d3402980b7037e09247a78037806e0c1419f404395be010c7a68053098e028c523809b0042251c05b91228147028c26380430cae053454780ef02ce061401540ef8cae010c1748d9f15bd037e7ca90728147014c0218f4d15bd026e56f804305d2171c08f40438086026c56f40438086028c06f80210596043a04dc0a3098e26440c2802b02b6010c523809b1f961ba434080df0042043c838803320b60104248886f15fa2ef42ed884701dd) (ReplayFast.packedGroup 6 0x41fc4f7812f1fba00ca01ac0590056019415e8037008200f44ab8035140100f601b804100b200ac01e80d312fd00f602c802b00ca0af4159803709063b9c00d80430042094c301908c807700dc02982bd09fe11f402c819d000646ea011c4ff08fa01648548a3101c600f47a2402193c605ec4b24001800200ec01189d51552252405285c9027e292406089930a6a3f4c37186f7015a2b14025816f02ee010c7d3802080971bdc08680b48077000401189d50a6a2aa4015803b009629240988993016e430c00d81ab0161012e56289d517f202b201dc02313aa2aa429a803b1492094401c802b00ae05ac05c8177029a012c037909b09d612aa02bc949155214d401d8a4900462754242810d00ae02dc33784d480af25244ea8bf91ae9008e29a8aa900a611dc011803900ae01cc01d80b909fe29242ae8949131614e40868cd080af008c032804315522b1424180570b9a02044a4807d14922d14086853b1e29015e56280390122264c03280171552077c5248ee7003500ce30c8617051e0cfc06a8b468047014c02b80671e1a3d6c39740019552022c00080711589000603180d100ba00bc52480010082264c54880231426052c37886bf0ee225242bb803281170004020806301a2017439886ef011600bc524814b1426008e15e88530046033a045c7311e021cdc34e80010082018c0688a91158a0214019c05d1326006c5248b670085000603180d100ba005c029808b0e6200cc37780b9158a019400d8a49211a0002045caa900a601cc2b288750952129c1978813205a19648618ae901ed00ce0688063155201741348a910e621cec78086a700662d8c021405da352017203bc4830c62193a031caa9152200ac03180770116275484d8108811701dc01c802b15222aa40298073002e2bc439886ef011602e456280650036292484680919426023621480c4811700ac03b899302ae018c5488aa90072014c0398af10e6e1a042bc85fb0e761a9c398873d04d200cc0458ac500ca430c60c84c914260364062408b932600bc5248577129100ce4c9853b158a25240198577149101de01c802b15222aa408589d500a601cc57887370e621a747808077008615841ef866b16c502167a4804280ef00ac01c805300e62bc4398887501722b1431880430cea15840a9864f2286011c5098253149101ce241848501722b12000c001142501c65a2806480df05bc01080af109a2baa033c47701d1016e037814080ab202c035401580be0192007c055001e2fac1728015008e015432182f51eee24b48b8405597d6013601b805c801f2c140fd81d300c2003c0b8806700a9003e58281fb1eee003c8b8807c808f0b94023824305ee07445828e5311d2082a023c65702e600b40238071008600ac2b08037029a047c0268f77160a0bd408c81bd011a05e402d8161030a033478d850507b635944ee87730d8a05642ba405b8056016c548404d808e01c4039817300fa23a4026807702fa02bc16a817910aa082203bc07d07b601dc32f820880ef195c0b9802d016e010c015811f037a27743b981a90dce2dda026c04700e200dc32b8173005a00e4172814d0c2618740268ef701663d5c8d88ee4809b0584023807d00e201cc474817300ee1d840bf8305009901de03e88e9006e195c0b9802d00720534053861d0c2605cc0bc817f05aa0824083821c80e701f40fb83071a3d01c601b865702e600b401c814d0c42185430f825f00e22f6c09d8179015e3bdc7ab85ae80e3097c30a8621006e195c0b9802d007201f40a680fb11d20214035817d1dee0242035c17d20660082023c0470b9601f2023c2e504b20a0402382590196014c0a481d3175d011e8a18a2f206a011c172825910960a02023c043005601940298037037a2aa4040806b104e01f4023909f03fa019401b877313ba284c548883d1589011e39a8b45158900ee01781270cae00b401c864100762b2402984ff06fa018408980ab183900ee01480d0805f00bc01d85c5027d00ee0178059005600ec01982690052006c02389ef1506043c12784850c661b8c022864e808f01640158029008e042c4bb4047805600a40ad8047049e27d419c80a2808f00ac0ad8029008e09c449a85bd035d011e19c82711ed61bac35180c6808b1584021402f8076284c31980291552006c24282e10066093c134865700862fe45bb86870dc60cbc32785630ac201040158225152200bc07b902c8077097c3228f77160a0bd42c482b1003603ac8b84033806600a400d82e304b22f5c03887788067195c0148951124626d417089d5025e006c4d7818d22261cdc34a8f8507be010a014cb61006600ac01d80ed00e601dc019803b16c200a417480451fba0d6a014c07316c200cc014804680ef2d8401d80290b3a2d8403980b700662d8401b807680e700ec0294045806600ec54b403396c2019401d805316c200a4247800b1c1e1f140668f610b3a02f419f80db0082061c019403b808a030c01d806d226a01cc822403b807602740228b610052022c0208e0f065e00ac0788042813b2d8407e802b0082157c01f8045018600a4707914f02ee0cbc2bc875b0ec619fc34f8287013a064c021891f12662d4c49340fd96c202dc5b080410052011401580e701be2d84707832f1fb2010a06fc02b133a2544069c17b0085030e5b090fb0072)))) (q (q (ReplayFast.packedGroup 5 0x39c020802b000a16cc0348001000e01042af80030aea1d94356800b0eca1ab4000803f0086001c001800d02ea0584035810504e603cc491400d83020f7c6dc400b800200fc05d8972800b019469c805f1ec2319a001c0010052014c032803f00da00ac0019143057a01840a98005011a3be4020855f001a05447e1800903023a74021800b000200fc01485750ec6141434f80f90326026c499400d8002014c0368029000600140468038800b00dc00182bd00020194005805300da0014249800d01ae17746298e46801b450c2b580d4800b000c000806100a600fc06e800900f2205c00687bc80070014026800300a60004002806d00560104008832f008600642e98021038216cc79a401981e2255a008c0050002014c0368815007100260ba816100a9001600080530006001401b88751fba072400080530a0a00fc008801f02ba0874072830f0412073c043400580a61414299806d007e00a4064828701320724013800514d6173c8a7847d102a3f7408d8ba900920dec3df4005807e05ac0c08fdd1e85000e000853300a600fc5648101034e000456481c904b205740e9809f008d00060688023000200dc002805309fe11f402c82e7099e097412b8a0500063fec8a340058002008c019805900560b9c01b8025000a0194267861b049a04bc004833900860a0c84b8561007a13bc328400980162a1c4b9802f1451001605f80010046009402c802b05ce00dc0028a0100ca133c5a2824d0e62011403b400580460b9c0009143000a058c0974005800200dc02c91431df2214c6f68f1d0086008c33b8005009e04e4029847d163201ec0a882ed023a00940158365001225fc5198a8703820ce470040098086000402c802b090619d4241800100b200ac021856100a611f4011803706ca40cc4b980191452380470186311c0a0cec198843303161cb400482550e710096029847d00b20b9c01b88411532005c01a89f517aa450c42980251bda2c6403d81951c0a2e340978a8306ca40cc70083ff1c0500d600b803712ee010c0198a2b03be0192019c05905ce00dc12c84ce8047014c000803705660af4032803312ee27d402c802b02ae008c54c80e1005e28ac3f4881d01320ea45a38ce6805f077c021402380b200ac4fa803712ee00bc0118a2b00822cfc0a2814a8067000401d8065056600dc0218033012e00d400d804b150e25cc0ef8a2880970164015833902be00f64bf8a3302ae063a01ac06500a6010c019809700b200ac23e8035007a17445924035867200d201ec02b0ac2444c39b869d0b760f7c01acee7150d00ce01a804300b200ac15e82b305ce00dc4ab81571a32) (ReplayFast.packedGroup 4 0x254400086c912e6010c07380a5002500360008003001a016401580150d92010c2b080e7014a00440c68075096226ba00ac00d00060164015800b0912000402180e7002a2684491853b021a3c145cf874d135e1b1401f8102802b01640158561000200a40088069212e03bc390401180b200ac2b080011fb20694197881501d900360008005001a00a4321805100d2002c24480111292292429d8d74801b0294006801180062752006c00d000200fc0058029142614ec0cf865705c20894021802b1aca46ca006ca91000627544a4808902aa06bc07a400b800200a4005897f001a0004014800313820164015815b002228cc3648a87003a010c009c0831fb1004600080290006270402c802b02b630ec375869f131624e2006c00100522b12005c001005200dc5624007800200a45628a130912420a002c04d000e01640024007800a00040148f97000a010400180010052061c00385dd18a636f40058315216a14f2005c041030e00040148e71030627040aa897e800f01040c38003000200a47918389000e060c56240079ec200546674005807200ac02085b3000a000c000800701ce0104015855f0aea1d9435680f501bd00160008007000605b40738065000a004c0058d391d62017c633400b800200141a18814800b0004003800302da)) (q (ReplayFast.packedGroup 3 0x2c04781c118aa08fc02d805f00fe369c7b0811480130004009803f102a0d0c004401380b2039c0b6802b00ca3f7402180ed00be2dac62c87651e2e1ab405440118002001c001801700ca010c00682c5002201640b680e717ee3f740048c5d007e017a008c0010052264c5628a4903be284a006c001000e05840b58533000600dc08f802d00860294005c02b000229240b381591aca0e947ec400780060004014800b001a00dc08f80070a760252003c001001a010c001811f006e002c29986570102003c016802b0ac22a44003874d01090036005800d0a76264c0018951000200a400880170335004602c802b0006) (q (ReplayFast.packedGroup 2 0xb84000800702d614cc0018009006e1c9c016800f014a002c6b2800d17ee0b147b080a0801b331c3a48959008d002e003816b0002001417080090e4e058429980030a0a3c6c024811901990026002800700350016000800702c205ac0028003001a010c032801700220a0c3218121026e00244c989d51492) (ReplayFast.packedGroup 0 0xc06880930001000e0188001800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34401 : (runProg 6 (evenMask 217) (s34401,get4 s34401 0) p34401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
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
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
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
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h63 h64 h74 h76 h80 h84 h96 h112 h116 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u16 := (R u80 Z758 80)
  have u79 := (R u112 (R u96 (R u80 Z794 80) 96) 112)
  have u78 := (R u112 (R u96 (R u80 Z800 80) 96) 112)
  have u72 := (R u112 (R u96 (R u80 Z804 80) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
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
  have good : Claims4 f s34401 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4376,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1115,(R Z5479 u60 60),Z1115,Z1115⟩,⟨Z1928,(R Z6696 u116 116),Z1928,Z1928⟩,⟨(R u57 Z2947 57),Z7644,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z259,(R (R Z4743 u76 76) u78 78),Z259,Z259⟩,⟨Z1336,(R (R Z5705 u56 56) u60 60),Z1336,Z1336⟩,⟨Z2083,Z6817,Z2083,Z2083⟩,Z3326⟩,⟨⟨(R Z570 u10 10),(R Z4871 u76 76),(R Z570 u10 10),(R Z570 u10 10)⟩,⟨(R u96 (R u80 Z1635 80) 96),Z6020,(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨(R u112 Z2274 112),Z6951,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3596⟩,⟨⟨Z961,Z5286,Z961,Z961⟩,⟨Z1805,Z6436,Z1805,Z1805⟩,⟨(R Z2607 u116 116),Z7334,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4480,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1143 7),(R Z5530 u60 60),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1968,Z6728,Z1968,Z1968⟩,⟨(R u121 Z2963 121),Z7740,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4781 u56 56) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1378,(R Z5780 u56 56),Z1378,Z1378⟩,⟨Z2131,Z6839,Z2131,Z2131⟩,Z3385⟩,⟨⟨(R Z650 u78 78),(R (R Z4948 u78 78) u117 117),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1695 65),Z6092,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2339,Z6988,Z2339,Z2339⟩,Z3670⟩,⟨⟨(R u20 Z981 20),(R Z5338 u60 60),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1827,Z6496,Z1827,Z1827⟩,⟨Z2658,(R Z7510 u116 116),Z2658,Z2658⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4584 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5578 u56 56),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u7 Z1995 7),Z6763,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3058 121),Z7763,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4802 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1427 96),(R (R Z5811 u56 56) u117 117),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2196,Z6860,Z2196,Z2196⟩,Z3454⟩,⟨⟨(R u65 Z843 65),(R (R Z5047 u78 78) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1739,Z6240,Z1739,Z1739⟩,⟨(R u112 Z2428 112),Z7205,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3721⟩,⟨⟨Z1032,(R Z5388 u60 60),Z1032,Z1032⟩,⟨Z1849,Z6568,Z1849,Z1849⟩,⟨(R (R Z2744 u54 54) u61 61),Z7569,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4196⟩⟩,⟨⟨⟨Z163,(R Z4698 u56 56),Z163,Z163⟩,⟨(R u121 Z1276 121),Z5675,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2051 u48 48) u56 56),Z6800,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u126 Z3206 126),(R Z7821 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z503,(R (R Z4823 u56 56) u76 76),Z503,Z503⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5956,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2237,(R Z6879 u116 116),Z2237,Z2237⟩,Z3550⟩,⟨⟨Z899,(R Z5231 u117 117),Z899,Z899⟩,⟨Z1761,Z6364,Z1761,Z1761⟩,⟨(R u57 Z2512 57),Z7267,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3780⟩,⟨⟨Z1076,(R Z5427 u117 117),Z1076,Z1076⟩,⟨Z1885,Z6632,Z1885,Z1885⟩,⟨(R Z2874 u117 117),Z7601,(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4304 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4392,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1123,(R Z5486 u60 60),Z1123,Z1123⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6712 u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2951 121),Z7651,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z267,(R (R (R Z4748 u56 56) u76 76) u78 78),Z267,Z267⟩,⟨Z1349,(R Z5730 u60 60),Z1349,Z1349⟩,⟨(R u57 Z2095 57),Z6821,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3341⟩,⟨⟨Z605,(R Z4877 u76 76),Z605,Z605⟩,⟨(R u96 Z1643 96),Z6040,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2282,Z6960,Z2282,Z2282⟩,Z3632⟩,⟨⟨(R Z968 u84 84),(R Z5299 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1815,Z6452,Z1815,Z1815⟩,⟨(R Z2612 u116 116),(R Z7360 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4496,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1149 7),(R Z5540 u60 60),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1973,Z6750,Z1973,Z1973⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7746 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4787 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1389,(R (R Z5786 u56 56) u60 60),Z1389,Z1389⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),Z6843,(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,Z3422⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R Z4993 u78 78),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R u65 Z1703 65),Z6180,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2346,Z6995,Z2346,Z2346⟩,Z3689⟩,⟨⟨(R u20 Z985 20),(R Z5360 u56 56),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1831,Z6508,Z1831,Z1831⟩,⟨(R Z2662 u116 116),Z7518,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z4038 u56 56) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4616 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1223 96),(R (R Z5584 u56 56) u60 60),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u71 Z2010 71),Z6768,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3107,(R Z7785 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u74 Z476 74),(R Z4807 u76 76),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1461,(R Z5828 u117 117),Z1461,Z1461⟩,⟨Z2212,Z6864,Z2212,Z2212⟩,Z3501⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5054 u56 56) u60 60) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1744,Z6256,Z1744,Z1744⟩,⟨(R u112 Z2481 112),Z7226,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3732⟩,⟨⟨Z1046,(R Z5404 u117 117),Z1046,Z1046⟩,⟨Z1857,Z6584,Z1857,Z1857⟩,⟨(R u126 Z2815 126),Z7581,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4232⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4712 u56 56) u117 117),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1288,Z5681,Z1288,Z1288⟩,⟨(R (R Z2055 u48 48) u56 56),Z6805,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7825 u116 116),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z519,(R Z4840 u76 76),Z519,Z519⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5980,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2241,Z6904,Z2241,Z2241⟩,Z3568⟩,⟨⟨Z910,Z5252,Z910,Z910⟩,⟨Z1765,Z6384,Z1765,Z1765⟩,⟨(R u121 Z2542 121),(R Z7292 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3786⟩,⟨⟨Z1088,(R Z5451 u56 56),Z1088,Z1088⟩,⟨Z1895,(R Z6648 u116 116),Z1895,Z1895⟩,⟨Z2907,Z7612,Z2907,Z2907⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4408 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1127,(R (R Z5504 u60 60) u117 117),Z1127,Z1127⟩,⟨Z1954,Z6718,Z1954,Z1954⟩,⟨(R u121 Z2955 121),Z7696,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z292,(R Z4772 u76 76),Z292,Z292⟩,⟨Z1363,(R (R Z5750 u56 56) u60 60),Z1363,Z1363⟩,⟨(R u121 Z2115 121),Z6826,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3355⟩,⟨⟨Z620,(R (R Z4892 u60 60) u76 76),Z620,Z620⟩,⟨(R (R u96 Z1654 96) u128 128),Z6060,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2310,(R Z6969 u116 116),Z2310,Z2310⟩,Z3647⟩,⟨⟨(R u20 Z973 20),(R (R Z5308 u60 60) u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1819,Z6464,Z1819,Z1819⟩,⟨Z2623,Z7491,Z2623,Z2623⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4508 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1165 71),(R Z5556 u56 56),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1977,Z6755,Z1977,Z1977⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7752 u116 116),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4791 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1393,(R Z5793 u56 56),Z1393,Z1393⟩,⟨(R u74 Z2169 74),Z6848,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3430⟩,⟨⟨(R u7 Z720 7),(R (R Z5000 u60 60) u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1720,Z6196,Z1720,Z1720⟩,⟨(R u126 Z2382 126),(R Z7020 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3707⟩,⟨⟨(R u20 Z989 20),Z5374,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1835,Z6524,Z1835,Z1835⟩,⟨Z2669,(R Z7529 u116 116),Z2669,Z2669⟩,(R Z4063 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4644 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5661 u60 60),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2018 71),Z6773,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3121 u116 116),Z7799,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R (R (R u74 Z489 74) u76 76) u78 78),(R (R Z4811 u60 60) u76 76),(R (R (R u74 Z489 74) u76 76) u78 78),(R (R (R u74 Z489 74) u76 76) u78 78)⟩,⟨Z1484,(R (R Z5833 u60 60) u117 117),Z1484,Z1484⟩,⟨Z2223,Z6868,Z2223,Z2223⟩,Z3512⟩,⟨⟨Z859,(R Z5206 u60 60),Z859,Z859⟩,⟨Z1752,Z6272,Z1752,Z1752⟩,⟨(R u112 (R u80 Z2487 80) 112),Z7253,(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,Z3739⟩,⟨⟨Z1051,(R (R Z5412 u56 56) u117 117),Z1051,Z1051⟩,⟨Z1866,Z6600,Z1866,Z1866⟩,⟨Z2825,Z7589,Z2825,Z2825⟩,(R Z4248 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4722 u56 56) u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),Z5693,(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,⟨(R u112 Z2061 112),Z6809,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u63 Z3231 63),(R Z7832 u116 116),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4845 u76 76) u117 117),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u63 Z1568 63),Z5992,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2251,Z6909,Z2251,Z2251⟩,Z3574⟩,⟨⟨(R Z914 u84 84),Z5262,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1790,Z6408,Z1790,Z1790⟩,⟨Z2560,Z7321,Z2560,Z2560⟩,Z3803⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z5465,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1902,Z6664,Z1902,Z1902⟩,⟨(R (R Z2925 u116 116) u128 128),Z7622,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4472,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1135 7),Z5526,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1959,Z6722,Z1959,Z1959⟩,⟨(R u121 Z2959 121),(R Z7728 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4776 u76 76),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1370,(R Z5759 u60 60),Z1370,Z1370⟩,⟨(R u121 Z2123 121),Z6832,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3375⟩,⟨⟨Z644,(R (R (R Z4899 u60 60) u76 76) u117 117),Z644,Z644⟩,⟨(R u1 Z1672 1),Z6078,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2323,Z6976,Z2323,Z2323⟩,Z3663⟩,⟨⟨(R u20 Z977 20),Z5319,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1823,Z6480,Z1823,Z1823⟩,⟨Z2637,(R Z7499 u116 116),Z2637,Z2637⟩,(R (R Z3975 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4546 u60 60),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u71 Z1172 71),(R Z5563 u56 56),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1987 7),Z6759,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3034 57),(R Z7757 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4796 u56 56) u76 76),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u20 Z1402 20),(R Z5805 u60 60),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u74 Z2180 74),Z6856,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3443⟩,⟨⟨Z811,(R (R Z5027 u60 60) u78 78),Z811,Z811⟩,⟨Z1729,Z6216,Z1729,Z1729⟩,⟨Z2401,Z7185,Z2401,Z2401⟩,Z3713⟩,⟨⟨(R u20 Z994 20),Z5384,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1842,Z6544,Z1842,Z1842⟩,⟨Z2735,(R Z7555 u116 116),Z2735,Z2735⟩,(R (R Z4108 u78 78) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4686 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1268 121),(R Z5669 u56 56),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2023 71),Z6794,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3197 126),Z7809,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z493,(R Z4818 u76 76),Z493,Z493⟩,⟨Z1496,(R (R Z5860 u56 56) u60 60),Z1496,Z1496⟩,⟨Z2232,Z6874,Z2232,Z2232⟩,Z3527⟩,⟨⟨(R u20 Z879 20),Z5223,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1757,Z6292,Z1757,Z1757⟩,⟨(R u112 (R u80 Z2495 80) 112),Z7261,(R u112 (R u80 Z2495 80) 112),(R u112 (R u80 Z2495 80) 112)⟩,Z3763⟩,⟨⟨(R Z1072 u117 117),Z5420,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1870 u116 116),Z6614,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2857,Z7593,Z2857,Z2857⟩,Z4279⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4739 u76 76) u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1325,(R Z5699 u56 56),Z1325,Z1325⟩,⟨Z2068,Z6813,Z2068,Z2068⟩,⟨Z3319,(R Z7846 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z555,(R (R Z4857 u60 60) u76 76),Z555,Z555⟩,⟨(R u96 Z1584 96),Z6008,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u112 Z2269 112),Z6919,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3591⟩,⟨⟨(R u20 Z926 20),Z5279,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1796,Z6420,Z1796,Z1796⟩,⟨(R (R Z2585 u54 54) u58 58),Z7327,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3809⟩,⟨⟨Z1108,Z5475,Z1108,Z1108⟩,⟨(R Z1922 u117 117),Z6680,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2930 u116 116) u128 128),Z7633,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩,(R Z4358 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4380,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1118,Z5482,Z1118,Z1118⟩,⟨Z1931,Z6700,Z1931,Z1931⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7646,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z261,(R (R Z4745 u76 76) u78 78),Z261,Z261⟩,⟨Z1341,(R Z5715 u60 60),Z1341,Z1341⟩,⟨(R u57 Z2086 57),Z6818,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3328⟩,⟨⟨(R (R Z572 u10 10) u16 16),(R (R Z4872 u76 76) u117 117),(R (R Z572 u10 10) u16 16),(R (R Z572 u10 10) u16 16)⟩,⟨(R u96 Z1637 96),(R Z6024 u116 116),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2276,Z6953,Z2276,Z2276⟩,Z3610⟩,⟨⟨(R Z964 u84 84),Z5287,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1808,Z6440,Z1808,Z1808⟩,⟨(R Z2608 u116 116),Z7340,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4482,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1145 7),Z5534,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1969,(R Z6729 u116 116),Z1969,Z1969⟩,⟨(R u121 Z2964 121),Z7742,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4782 u60 60) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1384,(R Z5781 u60 60),Z1384,Z1384⟩,⟨Z2136,Z6840,Z2136,Z2136⟩,Z3386⟩,⟨⟨(R Z651 u79 79),(R (R Z4950 u60 60) u78 78),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1698 65),(R Z6096 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2342,(R Z6990 u116 116),Z2342,Z2342⟩,Z3671⟩,⟨⟨(R u20 Z982 20),Z5354,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1828,Z6500,Z1828,Z1828⟩,⟨Z2659,Z7512,Z2659,Z2659⟩,(R Z4011 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4604,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1210 96),(R Z5579 u60 60),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u7 Z1996 7),Z6765,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3059 121),(R Z7764 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4803 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1433 96),(R (R Z5812 u60 60) u117 117),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2198,(R Z6861 u116 116),Z2198,Z2198⟩,Z3455⟩,⟨⟨(R u65 Z845 65),(R (R Z5048 u56 56) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1740,Z6244,Z1740,Z1740⟩,⟨(R u112 Z2429 112),Z7216,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3725⟩,⟨⟨Z1038,(R Z5393 u117 117),Z1038,Z1038⟩,⟨Z1851,Z6572,Z1851,Z1851⟩,⟨(R u126 Z2809 126),(R Z7576 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4197⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4700 u56 56),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u121 Z1277 121),(R Z5676 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2052 u48 48),Z6802,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u126 Z3207 126),Z7822,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z514,(R (R Z4824 u60 60) u76 76),Z514,Z514⟩,⟨(R u126 Z1533 126),Z5964,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2238,(R Z6881 u116 116),Z2238,Z2238⟩,Z3563⟩,⟨⟨Z907,(R Z5232 u56 56),Z907,Z907⟩,⟨Z1762,Z6368,Z1762,Z1762⟩,⟨(R u57 Z2518 57),Z7274,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3782⟩,⟨⟨Z1077,(R Z5429 u60 60),Z1077,Z1077⟩,⟨Z1888,Z6636,Z1888,Z1888⟩,⟨(R (R Z2875 u117 117) u127 127),Z7604,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R Z4308 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4402,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1124,(R Z5497 u60 60),Z1124,Z1124⟩,⟨(R (R Z1950 u46 46) u54 54),Z6714,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2952 121),(R Z7658 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z268,(R (R (R Z4749 u60 60) u76 76) u78 78),Z268,Z268⟩,⟨Z1352,(R Z5741 u60 60),Z1352,Z1352⟩,⟨(R u57 Z2100 57),Z6822,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3351⟩,⟨⟨Z606,(R (R Z4880 u56 56) u76 76),Z606,Z606⟩,⟨(R u96 (R u80 Z1644 80) 96),Z6048,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u112 Z2285 112),Z6961,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3642⟩,⟨⟨Z969,(R Z5300 u56 56),Z969,Z969⟩,⟨Z1816,Z6454,Z1816,Z1816⟩,⟨Z2613,Z7367,Z2613,Z2613⟩,Z3861⟩⟩,⟨⟨⟨Z35,(R Z4502 u56 56),Z35,Z35⟩,⟨(R u71 Z1158 71),(R Z5549 u60 60),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1974,Z6751,Z1974,Z1974⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7747,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4788 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1390,Z5790,Z1390,Z1390⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),Z6844,(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,Z3425⟩,⟨⟨(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46),(R Z4996 u78 78),(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z6184,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2347,Z6996,Z2347,Z2347⟩,Z3690⟩,⟨⟨(R u20 Z986 20),(R Z5361 u60 60),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1832,Z6512,Z1832,Z1832⟩,⟨(R Z2663 u116 116),Z7519,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R Z4042 u60 60) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4630,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1231 u72 72) u84 84),Z5654,(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R u71 Z2012 71),Z6769,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7792 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u74 Z486 74),(R Z4808 u76 76),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5829 u56 56),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2217,Z6865,Z2217,Z2217⟩,Z3503⟩,⟨⟨(R u65 Z853 65),Z5199,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1746,Z6260,Z1746,Z1746⟩,⟨(R u112 Z2482 112),Z7227,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3733⟩,⟨⟨Z1047,(R Z5406 u60 60),Z1047,Z1047⟩,⟨Z1859,Z6588,Z1859,Z1859⟩,⟨(R u126 Z2816 126),Z7584,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4236⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4714 u60 60) u117 117),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5682,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2056 u48 48) u56 56),Z6806,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u64 (R u63 Z3219 63) 64),Z7827,(R u64 (R u63 Z3219 63) 64),(R u64 (R u63 Z3219 63) 64)⟩⟩,⟨⟨Z535,(R Z4841 u76 76),Z535,Z535⟩,⟨(R u126 Z1544 126),Z5984,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2242,Z6905,Z2242,Z2242⟩,Z3569⟩,⟨⟨(R Z911 u84 84),Z5253,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1773,Z6392,Z1773,Z1773⟩,⟨(R u121 Z2547 121),Z7307,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3787⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5452 u60 60),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1897,Z6652,Z1897,Z1897⟩,⟨Z2908,Z7614,Z2908,Z2908⟩,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4412 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1128,(R (R Z5506 u56 56) u60 60),Z1128,Z1128⟩,⟨Z1955,Z6719,Z1955,Z1955⟩,⟨(R u121 Z2956 121),Z7705,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4773 u76 76),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1364,Z5753,Z1364,Z1364⟩,⟨(R u121 Z2117 121),(R Z6827 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3359⟩,⟨⟨Z621,(R (R Z4895 u56 56) u76 76),Z621,Z621⟩,⟨Z1659,Z6064,Z1659,Z1659⟩,⟨(R (R Z2316 u46 46) u61 61),Z6970,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3649⟩,⟨⟨(R u20 Z974 20),(R (R Z5310 u56 56) u60 60),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1820,Z6468,Z1820,Z1820⟩,⟨Z2632,Z7494,Z2632,Z2632⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4524,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1167 71),(R Z5557 u60 60),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1981 7),Z6756,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7753,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4793 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1394,(R Z5794 u60 60),Z1394,Z1394⟩,⟨(R u74 Z2171 74),Z6850,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3434⟩,⟨⟨(R u7 Z722 7),(R (R Z5010 u60 60) u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1723,Z6200,Z1723,Z1723⟩,⟨(R u126 (R u112 Z2386 112) 126),Z7175,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3708⟩,⟨⟨(R u20 Z990 20),(R Z5378 u117 117),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1836,(R Z6528 u116 116),Z1836,Z1836⟩,⟨(R u20 Z2670 20),Z7530,(R u20 Z2670 20),(R u20 Z2670 20)⟩,(R Z4064 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4676,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1248 57),Z5663,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2019 71),Z6774,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7800,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R (R u74 Z490 74) u76 76),(R Z4814 u76 76),(R (R u74 Z490 74) u76 76),(R (R u74 Z490 74) u76 76)⟩,⟨Z1485,(R (R Z5835 u56 56) u60 60),Z1485,Z1485⟩,⟨Z2226,Z6869,Z2226,Z2226⟩,Z3519⟩,⟨⟨Z864,Z5213,Z864,Z864⟩,⟨Z1753,Z6276,Z1753,Z1753⟩,⟨(R u112 (R u80 Z2489 80) 112),Z7254,(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩,Z3741⟩,⟨⟨Z1054,(R (R Z5413 u60 60) u117 117),Z1054,Z1054⟩,⟨(R Z1867 u116 116),Z6604,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u63 Z2836 63),Z7590,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4254⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4723 u56 56) u60 60),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1314 u10 10) u30 30) u58 58),(R Z5694 u117 117),(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R (R Z1314 u10 10) u30 30) u58 58)⟩,⟨Z2062,Z6810,Z2062,Z2062⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7840 u116 116),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z4846 u56 56) u76 76),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R Z1574 u32 32),Z5996,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2257,Z6911,Z2257,Z2257⟩,Z3575⟩,⟨⟨Z915,(R Z5266 u60 60),Z915,Z915⟩,⟨Z1791,Z6410,Z1791,Z1791⟩,⟨(R (R Z2581 u54 54) u58 58),Z7322,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3805⟩,⟨⟨Z1103,(R Z5470 u56 56),Z1103,Z1103⟩,⟨Z1919,(R Z6668 u116 116),Z1919,Z1919⟩,⟨(R (R Z2926 u116 116) u128 128),Z7623,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4477,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1137 7),Z5527,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1962,Z6723,Z1962,Z1962⟩,⟨(R u121 Z2960 121),(R Z7732 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4778 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1372,(R Z5765 u56 56),Z1372,Z1372⟩,⟨(R u121 Z2125 121),Z6835,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3380⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z4901 u56 56) u60 60) u76 76),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u65 Z1689 65),Z6080,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2332,Z6977,Z2332,Z2332⟩,Z3665⟩,⟨⟨(R u20 Z978 20),(R Z5323 u117 117),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1824,Z6484,Z1824,Z1824⟩,⟨Z2651,Z7500,Z2651,Z2651⟩,(R Z3986 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4548 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1174 71),(R Z5564 u60 60),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1990 7),Z6760,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),Z7759,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4797 u60 60) u76 76),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u20 Z1408 20),(R Z5807 u117 117),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2183,Z6857,Z2183,Z2183⟩,Z3446⟩,⟨⟨(R u1 Z817 1),(R (R Z5032 u78 78) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1732,Z6224,Z1732,Z1732⟩,⟨(R u63 Z2413 63),Z7202,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3715⟩,⟨⟨(R u20 Z995 20),Z5385,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1845,Z6548,Z1845,Z1845⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7562 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4115 u60 60) u78 78)⟩⟩,⟨⟨⟨Z141,(R Z4687 u60 60),Z141,Z141⟩,⟨(R u121 Z1270 121),(R Z5670 u60 60),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2024,Z6795,Z2024,Z2024⟩,⟨(R u126 Z3198 126),(R Z7810 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z494,(R Z4820 u76 76),Z494,Z494⟩,⟨Z1497,(R (R Z5864 u60 60) u117 117),Z1497,Z1497⟩,⟨Z2233,Z6875,Z2233,Z2233⟩,Z3530⟩,⟨⟨Z882,Z5224,Z882,Z882⟩,⟨Z1758,Z6352,Z1758,Z1758⟩,⟨(R u112 (R u80 Z2498 80) 112),Z7262,(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩,Z3775⟩,⟨⟨(R Z1073 u117 117),Z5422,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1871,Z6616,Z1871,Z1871⟩,⟨Z2858,Z7594,Z2858,Z2858⟩,(R Z4298 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4740 u76 76) u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u74 Z1326 74),(R Z5700 u60 60),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R u112 Z2070 112),Z6814,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3321,(R Z7849 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z556,(R Z4860 u76 76),Z556,Z556⟩,⟨Z1590,Z6012,Z1590,Z1590⟩,⟨Z2270,Z6920,Z2270,Z2270⟩,Z3593⟩,⟨⟨Z943,Z5280,Z943,Z943⟩,⟨Z1797,Z6424,Z1797,Z1797⟩,⟨(R (R Z2586 u54 54) u58 58),Z7329,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3823⟩,⟨⟨Z1109,Z5476,Z1109,Z1109⟩,⟨(R Z1923 u117 117),(R Z6684 u116 116),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2939 57),Z7639,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4360 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4388,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1119,(R Z5484 u117 117),Z1119,Z1119⟩,⟨Z1937,(R Z6704 u116 116),Z1937,Z1937⟩,⟨(R u121 Z2949 121),Z7647,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z262,(R (R Z4746 u76 76) u78 78),Z262,Z262⟩,⟨Z1346,Z5720,Z1346,Z1346⟩,⟨(R u57 Z2089 57),Z6819,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3337⟩,⟨⟨Z599,(R (R Z4873 u56 56) u76 76),Z599,Z599⟩,⟨(R u96 (R u80 Z1638 80) 96),Z6028,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u112 Z2279 112),Z6955,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3613⟩,⟨⟨(R Z966 u84 84),(R Z5290 u60 60),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1813,(R Z6444 u116 116),Z1813,Z1813⟩,⟨(R Z2610 u116 116),Z7358,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4490,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1146 7),Z5537,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1971,Z6730,Z1971,Z1971⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7743,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4784 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1387,(R (R Z5783 u56 56) u117 117),Z1387,Z1387⟩,⟨(R (R Z2157 u46 46) u58 58),Z6841,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3388⟩,⟨⟨(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),(R (R Z4964 u60 60) u78 78),(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1700 65),Z6100,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2344,Z6991,Z2344,Z2344⟩,Z3675⟩,⟨⟨(R u20 Z983 20),Z5357,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1829,Z6504,Z1829,Z1829⟩,⟨(R Z2660 u116 116),Z7515,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4032 u76 76)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4608 u117 117),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1212,(R (R Z5581 u56 56) u117 117),Z1212,Z1212⟩,⟨(R u7 Z1997 7),Z6766,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3060 121),(R Z7766 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4804 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5814 u56 56) u60 60),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2207,Z6862,Z2207,Z2207⟩,Z3456⟩,⟨⟨(R u65 Z847 65),(R (R Z5049 u60 60) u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1741,Z6248,Z1741,Z1741⟩,⟨(R u112 Z2432 112),Z7217,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3727⟩,⟨⟨Z1041,(R Z5394 u56 56),Z1041,Z1041⟩,⟨Z1853,Z6576,Z1853,Z1853⟩,⟨(R u126 Z2812 126),Z7578,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4200⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4702 u60 60),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u121 Z1279 121),(R Z5677 u56 56),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2053 u56 56),Z6803,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3208 126),Z7823,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z515,(R Z4838 u76 76),Z515,Z515⟩,⟨(R u126 Z1535 126),Z5968,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2239,(R Z6883 u116 116),Z2239,Z2239⟩,Z3564⟩,⟨⟨Z908,(R Z5233 u60 60),Z908,Z908⟩,⟨Z1763,Z6376,Z1763,Z1763⟩,⟨(R u121 Z2535 121),Z7278,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3783⟩,⟨⟨Z1079,Z5445,Z1079,Z1079⟩,⟨Z1893,Z6640,Z1893,Z1893⟩,⟨(R Z2876 u127 127),Z7607,(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4313⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4404,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1125,(R Z5501 u60 60),Z1125,Z1125⟩,⟨Z1951,Z6715,Z1951,Z1951⟩,⟨(R u121 Z2953 121),(R Z7685 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z269,(R Z4768 u76 76),Z269,Z269⟩,⟨Z1358,(R Z5745 u60 60),Z1358,Z1358⟩,⟨(R u57 Z2102 57),Z6823,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3352⟩,⟨⟨Z609,(R (R Z4881 u60 60) u76 76),Z609,Z609⟩,⟨(R u96 (R u80 Z1646 80) 96),Z6052,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R Z2292 u76 76),Z6962,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3644⟩,⟨⟨(R u20 Z971 20),(R Z5301 u60 60),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1817,Z6456,Z1817,Z1817⟩,⟨Z2619,Z7489,Z2619,Z2619⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4504 u56 56),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1161 71),Z5551,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1975,Z6752,Z1975,Z1975⟩,⟨Z3018,Z7749,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z338 7),(R Z4789 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1391,Z5791,Z1391,Z1391⟩,⟨(R u74 Z2166 74),(R Z6846 u116 116),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3427⟩,⟨⟨(R u7 Z716 7),(R (R Z4998 u78 78) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1706,Z6188,Z1706,Z1706⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z6999 u116 116),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3691⟩,⟨⟨(R u20 Z987 20),(R Z5369 u117 117),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1833,Z6516,Z1833,Z1833⟩,⟨(R Z2664 u116 116),(R Z7520 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R Z4044 u60 60) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4632,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1235,Z5657,Z1235,Z1235⟩,⟨(R u71 Z2013 71),Z6770,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7796 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R (R u74 Z487 74) u76 76) u78 78),(R (R Z4809 u76 76) u117 117),(R (R (R u74 Z487 74) u76 76) u78 78),(R (R (R u74 Z487 74) u76 76) u78 78)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5830 u60 60),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2220,Z6866,Z2220,Z2220⟩,Z3505⟩,⟨⟨(R u65 Z854 65),Z5202,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1749,Z6264,Z1749,Z1749⟩,⟨(R u112 (R u80 Z2484 80) 112),Z7229,(R u112 (R u80 Z2484 80) 112),(R u112 (R u80 Z2484 80) 112)⟩,Z3737⟩,⟨⟨Z1049,(R Z5408 u117 117),Z1049,Z1049⟩,⟨Z1862,Z6592,Z1862,Z1862⟩,⟨(R u126 Z2818 126),(R Z7586 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨Z194,(R (R Z4715 u60 60) u117 117),Z194,Z194⟩,⟨(R (R (R Z1311 u10 10) u30 30) u58 58),(R Z5683 u117 117),(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R (R Z1311 u10 10) u30 30) u58 58)⟩,⟨(R u112 Z2058 112),Z6807,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u64 (R u63 Z3220 63) 64),(R Z7828 u116 116),(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4843 u76 76),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1553,Z5988,Z1553,Z1553⟩,⟨Z2244,Z6906,Z2244,Z2244⟩,Z3570⟩,⟨⟨(R Z912 u84 84),(R Z5256 u60 60),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1787,Z6400,Z1787,Z1787⟩,⟨(R u121 Z2548 121),(R Z7318 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3789⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5460 u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1898,Z6656,Z1898,Z1898⟩,⟨Z2914,(R Z7616 u116 116),Z2914,Z2914⟩,Z4331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4414 u60 60),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1129,Z5523,Z1129,Z1129⟩,⟨Z1956,Z6720,Z1956,Z1956⟩,⟨(R u121 Z2957 121),Z7708,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4774 u76 76),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1365,Z5756,Z1365,Z1365⟩,⟨(R u121 Z2119 121),Z6829,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3372⟩,⟨⟨Z623,(R (R Z4896 u60 60) u76 76),Z623,Z623⟩,⟨(R u1 Z1663 1),Z6068,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6972,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3651⟩,⟨⟨(R u20 Z975 20),Z5315,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1821,Z6472,Z1821,Z1821⟩,⟨Z2634,Z7495,Z2634,Z2634⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4536,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1169 71),Z5561,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1984 7),Z6757,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3032 57),Z7754,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z387,(R Z4794 u76 76),Z387,Z387⟩,⟨(R u20 Z1396 20),Z5802,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u74 Z2175 74),Z6853,(R u74 Z2175 74),(R u74 Z2175 74)⟩,Z3437⟩,⟨⟨(R u7 Z723 7),(R (R Z5019 u60 60) u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1724,Z6208,Z1724,Z1724⟩,⟨(R u126 (R u112 Z2388 112) 126),Z7178,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3710⟩,⟨⟨(R u20 Z991 20),(R Z5380 u60 60),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1837,Z6532,Z1837,Z1837⟩,⟨(R u20 Z2676 20),Z7540,(R u20 Z2676 20),(R u20 Z2676 20)⟩,(R Z4083 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4682 u56 56),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 Z1254 57),Z5666,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u71 Z2021 71),Z6776,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7801 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R u74 Z491 74) u78 78),(R Z4816 u76 76),(R (R u74 Z491 74) u78 78),(R (R u74 Z491 74) u78 78)⟩,⟨Z1487,(R Z5855 u60 60),Z1487,Z1487⟩,⟨Z2228,Z6871,Z2228,Z2228⟩,Z3522⟩,⟨⟨(R u20 Z875 20),Z5216,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1754,Z6284,Z1754,Z1754⟩,⟨(R u112 Z2491 112),(R Z7255 u116 116),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3754⟩,⟨⟨Z1060,(R (R Z5415 u56 56) u60 60),Z1060,Z1060⟩,⟨(R Z1868 u116 116),Z6608,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u63 Z2839 63),Z7591,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4266⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4724 u56 56) u60 60),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u74 Z1317 74),(R Z5695 u56 56),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u112 Z2064 112),Z6811,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3317,(R Z7842 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4847 u60 60) u76 76),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u96 Z1580 96),Z6000,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2264 u48 48),Z6912,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3579⟩,⟨⟨(R Z916 u84 84),Z5271,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1793,Z6412,Z1793,Z1793⟩,⟨(R (R Z2582 u54 54) u58 58),Z7324,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3806⟩,⟨⟨Z1105,(R Z5471 u60 60),Z1105,Z1105⟩,⟨(R Z1920 u117 117),Z6672,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2928 u128 128),(R Z7628 u116 116),(R Z2928 u128 128),(R Z2928 u128 128)⟩,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4478,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1139 7),(R Z5528 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1963,Z6725,Z1963,Z1963⟩,⟨(R u121 Z2961 121),Z7737,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4779 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1373,(R Z5766 u60 60),Z1373,Z1373⟩,⟨(R u121 Z2126 121),(R Z6837 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3382⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4931 u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u65 Z1692 65),Z6084,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2334,Z6978,Z2334,Z2334⟩,Z3666⟩,⟨⟨(R u20 Z979 20),(R Z5325 u60 60),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1825,(R Z6488 u116 116),Z1825,Z1825⟩,⟨Z2655,Z7506,Z2655,Z2655⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4576 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1175 71),(R Z5575 u60 60),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1992 7),Z6761,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3047 121),(R Z7761 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4799 u76 76),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u96 Z1421 96),(R Z5808 u56 56),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2189,Z6858,Z2189,Z2189⟩,Z3451⟩,⟨⟨(R u1 Z823 1),(R (R Z5034 u60 60) u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1734,(R Z6228 u116 116),Z1734,Z1734⟩,⟨(R u63 Z2415 63),Z7203,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3716⟩,⟨⟨Z1023,(R Z5386 u117 117),Z1023,Z1023⟩,⟨Z1846,Z6560,Z1846,Z1846⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7566 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4116 u60 60) u78 78)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4688 u60 60),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u121 Z1271 121),Z5672,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2030,Z6796,Z2030,Z2030⟩,⟨(R u126 Z3199 126),Z7812,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z496,(R Z4821 u76 76),Z496,Z496⟩,⟨Z1498,(R (R Z5866 u56 56) u60 60),Z1498,Z1498⟩,⟨Z2235,(R Z6876 u116 116),Z2235,Z2235⟩,Z3531⟩,⟨⟨Z895,Z5227,Z895,Z895⟩,⟨Z1759,Z6356,Z1759,Z1759⟩,⟨(R (R u112 Z2501 112) u128 128),Z7264,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,Z3776⟩,⟨⟨(R Z1074 u117 117),Z5423,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1876,Z6620,Z1876,Z1876⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7595 u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4300 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4741 u76 76) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u74 Z1328 74),(R (R Z5702 u56 56) u117 117),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R u112 Z2073 112),Z6815,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3322,(R Z7851 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z566,(R (R Z4865 u56 56) u76 76),Z566,Z566⟩,⟨(R (R Z1605 u79 79) u127 127),Z6014,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2271,Z6946,Z2271,Z2271⟩,Z3594⟩,⟨⟨Z956,(R Z5282 u56 56),Z956,Z956⟩,⟨Z1799,Z6428,Z1799,Z1799⟩,⟨Z2596,Z7331,Z2596,Z2596⟩,Z3824⟩,⟨⟨Z1112,(R Z5477 u117 117),Z1112,Z1112⟩,⟨Z1924,Z6688,Z1924,Z1924⟩,⟨(R u57 Z2945 57),(R Z7641 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4362 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4390,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1121,(R Z5485 u56 56),Z1121,Z1121⟩,⟨(R (R Z1945 u46 46) u54 54),Z6708,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2950 121),(R Z7650 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z265,(R (R (R Z4747 u76 76) u78 78) u117 117),Z265,Z265⟩,⟨Z1347,(R Z5723 u60 60),Z1347,Z1347⟩,⟨(R u57 Z2093 57),Z6820,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3339⟩,⟨⟨Z602,(R (R Z4874 u60 60) u76 76),Z602,Z602⟩,⟨(R u96 (R u80 Z1640 80) 96),Z6036,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u112 Z2280 112),(R Z6957 u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3620⟩,⟨⟨(R Z967 u84 84),Z5298,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1814,Z6448,Z1814,Z1814⟩,⟨Z2611,Z7359,Z2611,Z2611⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4494,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1148 7),(R Z5538 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1972,Z6748,Z1972,Z1972⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7744,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),(R Z4785 u76 76),(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨Z1388,(R (R Z5784 u60 60) u117 117),Z1388,Z1388⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),Z6842,(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,Z3390⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z4977 u60 60) u78 78),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1701 65),Z6172,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2345,Z6993,Z2345,Z2345⟩,Z3677⟩,⟨⟨(R u20 Z984 20),(R Z5359 u117 117),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1830,Z6506,Z1830,Z1830⟩,⟨(R Z2661 u116 116),Z7516,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4614 u60 60),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u96 Z1217 96),(R (R Z5582 u60 60) u117 117),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u71 Z2007 71),Z6767,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3069 u127 127),(R Z7768 u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4805 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,(R Z5826 u60 60),Z1447,Z1447⟩,⟨Z2210,Z6863,Z2210,Z2210⟩,Z3458⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5052 u60 60) u78 78) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1743,Z6252,Z1743,Z1743⟩,⟨(R (R Z2453 u79 79) u127 127),Z7223,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3729⟩,⟨⟨Z1044,(R Z5395 u60 60),Z1044,Z1044⟩,⟨Z1855,Z6580,Z1855,Z1855⟩,⟨(R u126 Z2813 126),Z7579,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4230⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4704 u60 60),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u121 Z1280 121),(R Z5678 u60 60),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z6804 u116 116),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u126 Z3209 126),Z7824,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z518,(R Z4839 u76 76),Z518,Z518⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5976,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2240,Z6903,Z2240,Z2240⟩,Z3566⟩,⟨⟨Z909,Z5249,Z909,Z909⟩,⟨Z1764,Z6380,Z1764,Z1764⟩,⟨(R u121 Z2541 121),(R Z7288 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3784⟩,⟨⟨Z1082,Z5448,Z1082,Z1082⟩,⟨Z1894,Z6644,Z1894,Z1894⟩,⟨(R (R Z2877 u117 117) u127 127),Z7608,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4406 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1126,(R (R Z5503 u56 56) u117 117),Z1126,Z1126⟩,⟨Z1953,Z6717,Z1953,Z1953⟩,⟨(R u121 Z2954 121),(R Z7695 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z270,(R Z4770 u76 76),Z270,Z270⟩,⟨Z1359,(R (R Z5748 u60 60) u117 117),Z1359,Z1359⟩,⟨(R u121 Z2112 121),Z6825,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3353⟩,⟨⟨Z615,(R (R Z4891 u56 56) u76 76),Z615,Z615⟩,⟨(R u96 (R u80 Z1649 80) 96),Z6056,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨Z2295,Z6963,Z2295,Z2295⟩,Z3645⟩,⟨⟨(R u20 Z972 20),(R Z5305 u60 60),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1818,Z6460,Z1818,Z1818⟩,⟨Z2620,Z7490,Z2620,Z2620⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4506 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1163 71),(R Z5555 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1976,Z6753,Z1976,Z1976⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7750,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4790 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1392,(R Z5792 u117 117),Z1392,Z1392⟩,⟨Z2167,Z6847,Z2167,Z2167⟩,Z3428⟩,⟨⟨(R u7 Z719 7),(R (R Z4999 u56 56) u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,Z6192,Z1712,Z1712⟩,⟨(R u126 Z2380 126),(R Z7014 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3696⟩,⟨⟨(R u20 Z988 20),(R Z5371 u60 60),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1834,Z6520,Z1834,Z1834⟩,⟨Z2665,Z7521,Z2665,Z2665⟩,(R Z4059 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4636 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1239 57),(R Z5659 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2016 71),Z6771,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3120 u128 128),Z7798,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R (R u74 Z488 74) u76 76) u78 78),(R (R Z4810 u56 56) u76 76),(R (R (R u74 Z488 74) u76 76) u78 78),(R (R (R u74 Z488 74) u76 76) u78 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5832 u56 56) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2222,(R Z6867 u116 116),Z2222,Z2222⟩,Z3509⟩,⟨⟨(R u65 Z856 65),(R Z5204 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1750,Z6268,Z1750,Z1750⟩,⟨(R u112 Z2485 112),Z7251,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3738⟩,⟨⟨Z1050,(R Z5410 u60 60),Z1050,Z1050⟩,⟨(R Z1865 u116 116),(R Z6596 u116 116),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R Z2821 u117 117),Z7588,(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4246 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4716 u60 60) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1312 u10 10) u58 58),(R Z5685 u60 60),(R (R Z1312 u10 10) u58 58),(R (R Z1312 u10 10) u58 58)⟩,⟨Z2059,Z6808,Z2059,Z2059⟩,⟨(R u64 (R u63 Z3221 63) 64),(R Z7830 u116 116),(R u64 (R u63 Z3221 63) 64),(R u64 (R u63 Z3221 63) 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4844 u76 76),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u63 Z1566 63),Z5990,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2246,Z6907,Z2246,Z2246⟩,Z3572⟩,⟨⟨(R Z913 u84 84),Z5260,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1788,Z6404,Z1788,Z1788⟩,⟨(R Z2556 u117 117),Z7320,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3801⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5462 u60 60),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1899,Z6660,Z1899,Z1899⟩,⟨Z2920,(R Z7621 u116 116),Z2920,Z2920⟩,Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4416 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1132 7),Z5524,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1957,Z6721,Z1957,Z1957⟩,⟨(R u121 Z2958 121),Z7714,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4775 u76 76),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1369,(R Z5758 u56 56),Z1369,Z1369⟩,⟨(R u121 Z2121 121),Z6830,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3373⟩,⟨⟨Z625,(R (R (R Z4898 u56 56) u76 76) u117 117),Z625,Z625⟩,⟨(R u1 Z1666 1),Z6076,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6973,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3656⟩,⟨⟨(R u20 Z976 20),Z5318,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1822,Z6476,Z1822,Z1822⟩,⟨Z2635,Z7497,Z2635,Z2635⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4544 u56 56),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1171 71),(R Z5562 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1986 7),Z6758,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3033 57),Z7755,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4795 u76 76) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1397,(R Z5804 u56 56),Z1397,Z1397⟩,⟨(R u74 Z2177 74),Z6855,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3439⟩,⟨⟨(R u7 Z725 7),(R Z5024 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,Z6212,Z1726,Z1726⟩,⟨(R u126 Z2391 126),Z7179,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3712⟩,⟨⟨(R u20 Z992 20),Z5382,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1838,Z6536,Z1838,Z1838⟩,⟨(R u20 Z2682 20),(R Z7550 u116 116),(R u20 Z2682 20),(R u20 Z2682 20)⟩,(R Z4087 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4684 u56 56),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1265 121),(R Z5668 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2022 71),Z6793,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7808,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R (R u74 Z492 74) u76 76) u78 78),(R Z4817 u76 76),(R (R (R u74 Z492 74) u76 76) u78 78),(R (R (R u74 Z492 74) u76 76) u78 78)⟩,⟨Z1495,(R (R Z5858 u60 60) u117 117),Z1495,Z1495⟩,⟨Z2230,(R Z6872 u116 116),Z2230,Z2230⟩,Z3524⟩,⟨⟨(R u20 Z877 20),(R Z5220 u60 60),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1755,(R Z6288 u116 116),Z1755,Z1755⟩,⟨(R u112 (R u80 Z2493 80) 112),Z7256,(R u112 (R u80 Z2493 80) 112),(R u112 (R u80 Z2493 80) 112)⟩,Z3756⟩,⟨⟨Z1070,Z5419,Z1070,Z1070⟩,⟨(R Z1869 u116 116),Z6612,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2848 u56 56),Z7592,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4275⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4735 u76 76) u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u74 Z1322 74),(R Z5696 u60 60),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u112 Z2067 112),Z6812,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3318,(R Z7844 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z554,(R Z4849 u76 76),Z554,Z554⟩,⟨(R u96 Z1581 96),Z6004,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2267 u48 48) u60 60),(R Z6915 u116 116),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,Z3589⟩,⟨⟨Z917,(R Z5275 u60 60),Z917,Z917⟩,⟨Z1794,Z6416,Z1794,Z1794⟩,⟨(R Z2584 u58 58),Z7326,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3808⟩,⟨⟨Z1106,Z5473,Z1106,Z1106⟩,⟨(R Z1921 u117 117),Z6676,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7632 u116 116),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩,(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4479,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1141 7),(R Z5529 u56 56),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1965,Z6726,Z1965,Z1965⟩,⟨(R u121 Z2962 121),(R Z7739 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4780 u76 76) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1375,(R Z5777 u60 60),Z1375,Z1375⟩,⟨(R u121 Z2128 121),Z6838,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3384⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4935 u60 60) u78 78),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u65 Z1694 65),Z6088,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2336,(R Z6980 u116 116),Z2336,Z2336⟩,Z3668⟩,⟨⟨(R u20 Z980 20),(R Z5336 u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1826,Z6492,Z1826,Z1826⟩,⟨Z2656,Z7508,Z2656,Z2656⟩,(R Z3996 u76 76)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4580 u56 56),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1182,(R Z5577 u117 117),Z1182,Z1182⟩,⟨(R u7 Z1993 7),(R Z6762 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),Z7762,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4801 u76 76),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1424,(R Z5809 u60 60),Z1424,Z1424⟩,⟨Z2194,Z6859,Z2194,Z2194⟩,Z3452⟩,⟨⟨(R u65 Z840 65),(R (R Z5045 u60 60) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1735,Z6232,Z1735,Z1735⟩,⟨(R Z2423 u48 48),Z7204,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3718⟩,⟨⟨Z1030,(R Z5387 u56 56),Z1030,Z1030⟩,⟨Z1848,(R Z6564 u116 116),Z1848,Z1848⟩,⟨(R (R Z2743 u54 54) u61 61),Z7568,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4190⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4696 u117 117),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u121 Z1274 121),Z5674,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2031,Z6799,Z2031,Z2031⟩,⟨(R u126 Z3204 126),(R Z7813 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z499,(R (R Z4822 u76 76) u117 117),Z499,Z499⟩,⟨Z1499,(R (R (R Z5869 u56 56) u60 60) u117 117),Z1499,Z1499⟩,⟨Z2236,Z6878,Z2236,Z2236⟩,Z3534⟩,⟨⟨Z897,Z5229,Z897,Z897⟩,⟨Z1760,Z6360,Z1760,Z1760⟩,⟨(R u57 Z2509 57),Z7266,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3778⟩,⟨⟨(R Z1075 u117 117),Z5426,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1879,Z6628,Z1879,Z1879⟩,⟨(R (R Z2873 u117 117) u127 127),Z7596,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4302 u56 56)⟩⟩,⟨⟨⟨Z247,(R (R Z4742 u76 76) u78 78),Z247,Z247⟩,⟨(R u74 Z1331 74),(R (R Z5703 u60 60) u117 117),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R Z2079 u72 72),(R Z6816 u116 116),(R Z2079 u72 72),(R Z2079 u72 72)⟩,⟨Z3323,(R Z7852 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R (R Z569 u10 10) u16 16),(R (R Z4866 u60 60) u76 76),(R (R Z569 u10 10) u16 16),(R (R Z569 u10 10) u16 16)⟩,⟨(R u96 Z1634 96),Z6016,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u112 Z2273 112),Z6949,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3595⟩,⟨⟨Z958,(R Z5283 u60 60),Z958,Z958⟩,⟨Z1803,Z6432,Z1803,Z1803⟩,⟨Z2605,Z7333,Z2605,Z2605⟩,Z3830⟩,⟨⟨Z1114,(R Z5478 u56 56),Z1114,Z1114⟩,⟨Z1925,Z6692,Z1925,Z1925⟩,⟨(R u57 Z2946 57),Z7643,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4364 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34401 ok34401)
